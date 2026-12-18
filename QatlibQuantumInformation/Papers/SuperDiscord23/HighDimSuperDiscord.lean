module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QatlibQuantumInformation.Papers.SuperDiscord23.AlgebraicCounterexamples

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# High-dimensional super quantum discord: proofs, errata, and repairs

Formalization and source-level verification of Jianming Zhou, Xiaoli Hu, and Naihuan Jing,
*On super quantum discord for high-dimensional bipartite state*, arXiv:2312.13664v2.

Main contents:
1. **Embedded `su(d)` generators and rotated weak measurements (`c001`, `e007`, `s003`)**:
   For arbitrary dimension `D = d + 2 ≥ 2`, defines the embedded Pauli generators
   `embSigma1`, `embSigma2`, `embSigma3`, the complete weak-measurement family
   `embWeakOp` (repairing Eq. (1.1)'s missing `j = 2`), and the block-unitary `SU(2)`
   embedding `su2Embed = U_{SU(2)} ⊕ I_d` (repairing p. 4's non-unitary `t I + i ∑ y_i σ_i`).
   Proves Eq. (1.2)(i)–(iii) (completeness `∑ P_i(x)² = I`, commutativity, strong limits),
   all three `SU(2)` conjugation identities Eq. (2.5), and axis-aligned Bloch witnesses.
   Also confirms erratum `e007` on Eq. (1.1), Eq. (2.2)'s non-traceless `w₁`, and p. 4's
   non-unitary `V₀` on `D = 3`.
2. **Repaired Theorems 2.1 & 2.2 and erratum `e003` (`c002`, `c003`, `s004`, `s005`)**:
   Defines `paperH θ = (1 + θ) log₂(1 + θ) + (1 - θ) log₂(1 - θ)`, proves exact post-measurement
   probabilities `p_i = 1/D`, conditional entropies `S_bit(ρ₀) = S_bit(ρ₁) = log₂ D - (1/D) paperH θ`,
   and the exact classical correlation `(2 / D²) paperH θ` — confirming **erratum `e003`**:
   Theorems 2.1 (2.10), 2.2 (2.15), and 3.1 (3.4) print `I(ρ) - (2 / D) H(...)`, which becomes
   strictly negative (`4/9 - (2/3) H(tanh x) → -8/9 < 0`) on the valid `D = 3` state
   `(1/9)(I ⊗ I + σ₃ ⊗ σ₃)`. Delivers repaired Theorems 2.1 and 2.2, plus witnesses for
   Eq. (2.12)'s trace `1/D ≠ 1` and p. 7's false necessity `|c₁| + |c₂| + |c₃| ≤ 1`.
3. **Three-term state spectrum, repaired Example 1, and erratum `e004` (`c004`, `s006`)**:
   Proves exact diagonalization (4 non-trivial eigenvalues plus `D² - 4` eigenvalues `1/D²`),
   exact mutual information Eq. (2.19), exact Eq. (2.20), confirms erratum `e004` (Eq. (2.22)'s
   printed `(1 - 3c) log₂(1 - 3c)` has negative log argument for `c ∈ (1/3, 1]`), and proves
   the repaired Example 1 formula with `(1 + 3c) log₂(1 + 3c)` and its `D → ∞` vanishing limit.
4. **Pure/classical refutations (`e005`) and `D(c₁, c₂, c₃, x)` (`c005`, `s007`)**:
   Confirms erratum `e005` on Eqs. (2.23) and (2.25) (at `x = 0`, `I_bit(qcState) = 0`, so
   `SD = 2 ≠ 1 = E` on `|Φ⁺⟩` and `SD = 1 ≠ 0` on `(1/2)(|00⟩⟨00| + |11⟩⟨11|)`) and on p. 11's
   constant `c = 0` endpoint of `D(c₁, c₂, c₃, x)`. Proves Eq. (2.26) and strict increase in
   `x > 0` whenever `c > 0`, plus the strong-measurement pure-state relation.
5. **Channel dynamics (`c006`, `s008`), Werner difference `T(c, γ)`, and erratum `e006` (`c007`, `s009`)**:
   Proves Kraus completeness and exact channel action of Eq. (3.1)–(3.2) (`c₁` fixed, `c₂, c₃`
   scaled by `2γ - 1`), `γ = 0` local-unitary invariance, and repaired Theorem 3.1 / Eq. (3.7).
   Confirms **erratum `e006`**: Eq. (3.10)'s printed denominator `1 - c + 2(2γ - 1)c` is wrong
   (`-2 < 0` at `c = 1, γ = 0`), true `T(c, γ)` is symmetric `T(c, 1 - γ) = T(c, γ)` and
   strictly decreasing on `[1/2, 1]` for every `0 < c ≤ 1`, AND **Example 3** (`c₁ = 0.2,
   c₂ = 0.35, c₃ = 0.1, γ = 0.9, d = 2`) actually has `SD(ρ) - SD(ε(ρ)) > 0` for every `x ∈ ℝ`
   (refuting the printed `-0.0180` and `SD(ρ) ≤ SD(ε(ρ))`). Proves the exact repaired derivative,
   exact monotonicity split on `[0, 1/2]` vs `[1/2, 1]`, and `0 ≤ T(c, γ)` for all `c, γ ∈ [0, 1]`.
-/

namespace QatlibQuantumInformation.Papers.SuperDiscord23

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

/-! ## Section 1: Embedded `su(d)` generators and rotated weak measurements (`c001`, `e007`, `s003`) -/

/-- Embedded Pauli `σ₁ = u₀₁ = |0⟩⟨1| + |1⟩⟨0|` on `Fin (d + 2)`. -/
def embSigma1 (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.single 0 1 1 + Matrix.single 1 0 1

/-- Embedded Pauli `σ₂ = v₀₁ = -i |0⟩⟨1| + i |1⟩⟨0|` on `Fin (d + 2)`. -/
def embSigma2 (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.single 0 1 (-Complex.I) + Matrix.single 1 0 Complex.I

/-- Embedded Pauli `σ₃ = w₁ = |0⟩⟨0| - |1⟩⟨1|` on `Fin (d + 2)` (repaired Eq. (2.2)). -/
def embSigma3 (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.single 0 0 1 + Matrix.single 1 1 (-1)

/-- Projector `P₀₁ = |0⟩⟨0| + |1⟩⟨1|` onto the active two-dimensional subspace. -/
def embProj01 (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.single 0 0 1 + Matrix.single 1 1 1

/-- Orthogonal complement projector `I - P₀₁ = ∑_{j ≥ 2} |j⟩⟨j|`. -/
def embProjComp (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  1 - embProj01 d

/-- Basis projector `Π_i = |i⟩⟨i|` on `Fin (d + 2)`. -/
def compProj (d : ℕ) (i : Fin (d + 2)) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.single i i 1

private lemma fin_zero_ne_one (d : ℕ) : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma single_mul_single_eq {n : ℕ} (a b c e : Fin n) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c e y =
      if b = c then Matrix.single a e (x * y) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hi : a = i <;> by_cases hj : e = j <;> simp [hi, hj]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hbk : b = k
    · subst hbk; simp [Ne.symm hbc]
    · simp [hbk]

private lemma single_conjTranspose {n : ℕ} (a b : Fin n) (x : ℂ) :
    (Matrix.single a b x)ᴴ = Matrix.single b a (star x) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : b = i <;> by_cases h2 : a = j <;> simp [h1, h2]

private lemma embSigma_hermitian (d : ℕ) :
    (embSigma1 d)ᴴ = embSigma1 d ∧
      (embSigma2 d)ᴴ = embSigma2 d ∧
      (embSigma3 d)ᴴ = embSigma3 d := by
  refine ⟨?_, ?_, ?_⟩
  · unfold embSigma1
    rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose, star_one]
    exact add_comm _ _
  · unfold embSigma2
    rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose]
    simp [add_comm]
  · unfold embSigma3
    rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose]
    simp

/-- Embedded Pauli algebraic relations on `Fin (d + 2)`: squares equal `P₀₁`,
anticommutativity/product identities, and Eq. (2.4) projector sandwiches. -/
theorem embSigma_algebra (d : ℕ) :
    embSigma1 d * embSigma1 d = embProj01 d ∧
      embSigma2 d * embSigma2 d = embProj01 d ∧
      embSigma3 d * embSigma3 d = embProj01 d ∧
      embSigma1 d * embSigma2 d = Complex.I • embSigma3 d ∧
      embSigma2 d * embSigma1 d = -(Complex.I • embSigma3 d) ∧
      embSigma2 d * embSigma3 d = Complex.I • embSigma1 d ∧
      embSigma3 d * embSigma2 d = -(Complex.I • embSigma1 d) ∧
      embSigma3 d * embSigma1 d = Complex.I • embSigma2 d ∧
      embSigma1 d * embSigma3 d = -(Complex.I • embSigma2 d) ∧
      compProj d 0 * embSigma3 d * compProj d 0 = compProj d 0 ∧
      compProj d 1 * embSigma3 d * compProj d 1 = -compProj d 1 := by
  have h01 := fin_zero_ne_one d
  have h10 := h01.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold embSigma1 embProj01
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  · unfold embSigma2 embProj01
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  · unfold embSigma3 embProj01
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ring
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ring
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ring
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ring
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ((try ring_nf); (try simp only [Complex.I_sq]); try ring)
  · unfold embSigma1 embSigma2 embSigma3
    ext i j
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, Matrix.single_apply]
    split_ifs <;> ring
  · unfold compProj embSigma3
    simp [h10]
  · unfold compProj embSigma3
    ext i j
    simp [h01, Matrix.single_apply]
    split_ifs <;> ring

/-- Repaired Eq. (1.1) embedded weak measurement operators `{P_i(x)}` on `Fin (d + 2)`:
`P₀(x) = √((1 - tanh x)/2) Π₀ + √((1 + tanh x)/2) Π₁`,
`P₁(x) = √((1 + tanh x)/2) Π₀ + √((1 - tanh x)/2) Π₁`,
and `P_j(x) = Π_j` for all `2 ≤ j < d + 2` (fixing Eq. (1.1)'s missing `j = 2`). -/
def embWeakOp (d : ℕ) (x : ℝ) (i : Fin (d + 2)) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  if i = 0 then
    (weakCoefficient (-1) x : ℂ) • compProj d 0 + (weakCoefficient 1 x : ℂ) • compProj d 1
  else if i = 1 then
    (weakCoefficient 1 x : ℂ) • compProj d 0 + (weakCoefficient (-1) x : ℂ) • compProj d 1
  else
    compProj d i

/-- Diagonal form of `embWeakOp d x i` makes algebraic properties immediate. -/
theorem embWeakOp_apply (d : ℕ) (x : ℝ) (i a b : Fin (d + 2)) :
    embWeakOp d x i a b =
      if a = b then
        if i = 0 then
          if a = 0 then (weakCoefficient (-1) x : ℂ)
          else if a = 1 then (weakCoefficient 1 x : ℂ) else 0
        else if i = 1 then
          if a = 0 then (weakCoefficient 1 x : ℂ)
          else if a = 1 then (weakCoefficient (-1) x : ℂ) else 0
        else if a = i then 1 else 0
      else 0 := by
  unfold embWeakOp compProj
  have h01 := fin_zero_ne_one d
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0
      · subst ha0; simp
      · by_cases ha1 : a = 1
        · subst ha1; simp [h01.symm]
        · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]
    · simp only [hab, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h0 : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      have h1 : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      simp [h0, h1]
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [h01.symm, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : a = 0
        · subst ha0; simp
        · by_cases ha1 : a = 1
          · subst ha1; simp [h01.symm]
          · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]
      · simp only [hab, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h0 : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
        have h1 : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
        simp [h0, h1]
    · simp only [hi0, hi1, ↓reduceIte, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai, Ne.symm hai]
      · have hne : ¬(i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
        simp [hab, hne]

private lemma embWeakOp_mul_diag (d : ℕ) (x : ℝ) (i j a b : Fin (d + 2)) :
    (embWeakOp d x i * embWeakOp d x j) a b =
      if a = b then embWeakOp d x i a a * embWeakOp d x j a a else 0 := by
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · intro k _ hka
      rw [embWeakOp_apply]; simp [Ne.symm hka]
    · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hak : a = k
    · subst hak
      rw [embWeakOp_apply d x j a b]; simp [hab]
    · rw [embWeakOp_apply d x i a k]; simp [hak]

/-- Eq. (1.2)(i)–(ii): the repaired weak-measurement operators satisfy exact completeness
`∑_i P_i(x)² = I` and pairwise commutativity `P_i(x) P_j(x) = P_j(x) P_i(x)` for all `d, x`. -/
theorem embWeakOp_complete_and_comm (d : ℕ) (x : ℝ) :
    (∑ i : Fin (d + 2), embWeakOp d x i * embWeakOp d x i = 1) ∧
      (∀ i j : Fin (d + 2), embWeakOp d x i * embWeakOp d x j = embWeakOp d x j * embWeakOp d x i) := by
  have h01 := fin_zero_ne_one d
  have hsqC : (weakCoefficient (-1) x : ℂ) * (weakCoefficient (-1) x : ℂ) +
      (weakCoefficient 1 x : ℂ) * (weakCoefficient 1 x : ℂ) = 1 := by
    have h := weakCoefficient_completeness_repair x
    have hC := congrArg (fun r : ℝ => (r : ℂ)) h
    simpa [sq, Complex.ofReal_add, Complex.ofReal_mul] using hC
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.sum_apply, Matrix.one_apply, embWeakOp_mul_diag]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        have hsum : ∑ i : Fin (d + 2), embWeakOp d x i 0 0 * embWeakOp d x i 0 0 =
            embWeakOp d x 0 0 0 * embWeakOp d x 0 0 0 +
            embWeakOp d x 1 0 0 * embWeakOp d x 1 0 0 := by
          rw [← Finset.sum_subset (s₁ := ({0, 1} : Finset (Fin (d + 2)))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h01]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [embWeakOp_apply]
            simp [hi.1, hi.2, Ne.symm hi.1]
        rw [hsum, embWeakOp_apply, embWeakOp_apply]
        simpa [h01.symm] using hsqC
      · by_cases ha1 : a = 1
        · subst ha1
          have hsum : ∑ i : Fin (d + 2), embWeakOp d x i 1 1 * embWeakOp d x i 1 1 =
              embWeakOp d x 0 1 1 * embWeakOp d x 0 1 1 +
              embWeakOp d x 1 1 1 * embWeakOp d x 1 1 1 := by
            rw [← Finset.sum_subset (s₁ := ({0, 1} : Finset (Fin (d + 2)))) (Finset.subset_univ _)]
            · rw [Finset.sum_pair h01]
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              rw [embWeakOp_apply]
              simp [hi.1, hi.2, Ne.symm hi.2]
          rw [hsum, embWeakOp_apply, embWeakOp_apply]
          simp only [↓reduceIte, h01.symm]
          rw [add_comm]
          exact hsqC
        · rw [Finset.sum_eq_single a]
          · rw [embWeakOp_apply]; simp [ha0, ha1]
          · intro i _ hia
            rw [embWeakOp_apply]
            by_cases hi0 : i = 0
            · simp [hi0, ha0, ha1]
            · by_cases hi1 : i = 1
              · simp [hi1, h01.symm, ha0, ha1]
              · simp [hi0, hi1, Ne.symm hia]
          · simp
    · simp [hab]
  · intro i j
    ext a b
    rw [embWeakOp_mul_diag, embWeakOp_mul_diag]
    by_cases hab : a = b
    · simp [hab, mul_comm]
    · simp [hab]

/-- Eq. (1.2)(iii): strong-measurement limits of the weak-measurement coefficients as
`x → +∞` (`P₀ → Π₁, P₁ → Π₀`) and `x → -∞` (`P₀ → Π₀, P₁ → Π₁`). -/
theorem weakCoefficient_strong_limits :
    Filter.Tendsto (weakCoefficient (-1)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (weakCoefficient 1) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (weakCoefficient (-1)) Filter.atBot (nhds 1) ∧
      Filter.Tendsto (weakCoefficient 1) Filter.atBot (nhds 0) := by
  have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
    have h1 : Real.tanh = fun x : ℝ => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
      funext x
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos1 : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
      have hpos2 : 0 < 1 + Real.exp (-2 * x) := add_pos one_pos (Real.exp_pos _)
      have hmul : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff hpos1.ne' hpos2.ne']
      nlinarith [hmul]
    rw [h1]
    have hexp0 : Filter.Tendsto (fun x : ℝ => Real.exp (-2 * x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0).div
      (tendsto_const_nhds (x := (1 : ℝ)).add hexp0) (by norm_num)
    simpa [Pi.div_def] using hdiv
  have htanh_bot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
    have hneg : Real.tanh = fun x : ℝ => -Real.tanh (-x) := by
      funext x; rw [Real.tanh_neg, neg_neg]
    rw [hneg]
    simpa using (htanh_top.comp Filter.tendsto_neg_atBot_atTop).neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · have harg : Filter.Tendsto (fun x : ℝ => (1 + (-1 : ℝ) * Real.tanh x) / 2) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds (x := (-1 : ℝ)).mul htanh_top)).div_const 2
      simpa [show (1 + (-1 : ℝ) * 1) / 2 = 0 by norm_num] using h
    have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt ((1 + (-1 : ℝ) * Real.tanh x) / 2))
        Filter.atTop (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp harg
    rw [Real.sqrt_zero] at hc
    exact hc
  · have harg : Filter.Tendsto (fun x : ℝ => (1 + (1 : ℝ) * Real.tanh x) / 2) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds (x := (1 : ℝ)).mul htanh_top)).div_const 2
      simpa [show (1 + (1 : ℝ) * 1) / 2 = 1 by norm_num] using h
    have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt ((1 + (1 : ℝ) * Real.tanh x) / 2))
        Filter.atTop (nhds (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp harg
    rw [Real.sqrt_one] at hc
    exact hc
  · have harg : Filter.Tendsto (fun x : ℝ => (1 + (-1 : ℝ) * Real.tanh x) / 2) Filter.atBot (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds (x := (-1 : ℝ)).mul htanh_bot)).div_const 2
      simpa [show (1 + (-1 : ℝ) * (-1)) / 2 = 1 by norm_num] using h
    have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt ((1 + (-1 : ℝ) * Real.tanh x) / 2))
        Filter.atBot (nhds (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp harg
    rw [Real.sqrt_one] at hc
    exact hc
  · have harg : Filter.Tendsto (fun x : ℝ => (1 + (1 : ℝ) * Real.tanh x) / 2) Filter.atBot (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds (x := (1 : ℝ)).mul htanh_bot)).div_const 2
      simpa [show (1 + (1 : ℝ) * (-1)) / 2 = 0 by norm_num] using h
    have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt ((1 + (1 : ℝ) * Real.tanh x) / 2))
        Filter.atBot (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp harg
    rw [Real.sqrt_zero] at hc
    exact hc

/-- Block-unitary `SU(2)` embedding `V₀ = (t P₀₁ + i (y₁ σ₁ + y₂ σ₂ + y₃ σ₃)) + (I - P₀₁)`
on `Fin (d + 2)` (repairing p. 4's non-unitary `t I + i ∑ y_i σ_i` for `d ≥ 1`). -/
def su2EmbedMat (d : ℕ) (t y₁ y₂ y₃ : ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  (t : ℂ) • embProj01 d +
    Complex.I • ((y₁ : ℂ) • embSigma1 d + (y₂ : ℂ) • embSigma2 d + (y₃ : ℂ) • embSigma3 d) +
    embProjComp d

private lemma embProj01_mul_sigmas (d : ℕ) :
    embProj01 d * embProj01 d = embProj01 d ∧
      embProjComp d * embProjComp d = embProjComp d ∧
      embProj01 d * embProjComp d = 0 ∧
      embProjComp d * embProj01 d = 0 ∧
      embProj01 d * embSigma1 d = embSigma1 d ∧ embSigma1 d * embProj01 d = embSigma1 d ∧
      embProj01 d * embSigma2 d = embSigma2 d ∧ embSigma2 d * embProj01 d = embSigma2 d ∧
      embProj01 d * embSigma3 d = embSigma3 d ∧ embSigma3 d * embProj01 d = embSigma3 d ∧
      embProjComp d * embSigma1 d = 0 ∧ embSigma1 d * embProjComp d = 0 ∧
      embProjComp d * embSigma2 d = 0 ∧ embSigma2 d * embProjComp d = 0 ∧
      embProjComp d * embSigma3 d = 0 ∧ embSigma3 d * embProjComp d = 0 := by
  have h01 := fin_zero_ne_one d
  have h10 := h01.symm
  have hp2 : embProj01 d * embProj01 d = embProj01 d := by
    unfold embProj01
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs1L : embProj01 d * embSigma1 d = embSigma1 d := by
    unfold embProj01 embSigma1
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs1R : embSigma1 d * embProj01 d = embSigma1 d := by
    unfold embProj01 embSigma1
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  have hs2L : embProj01 d * embSigma2 d = embSigma2 d := by
    unfold embProj01 embSigma2
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs2R : embSigma2 d * embProj01 d = embSigma2 d := by
    unfold embProj01 embSigma2
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  have hs3L : embProj01 d * embSigma3 d = embSigma3 d := by
    unfold embProj01 embSigma3
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs3R : embSigma3 d * embProj01 d = embSigma3 d := by
    unfold embProj01 embSigma3
    simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  refine ⟨hp2, ?_, ?_, ?_, hs1L, hs1R, hs2L, hs2R, hs3L, hs3R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold embProjComp; simp [Matrix.sub_mul, Matrix.mul_sub, hp2]
  · unfold embProjComp; simp [Matrix.mul_sub, hp2]
  · unfold embProjComp; simp [Matrix.sub_mul, hp2]
  · unfold embProjComp; simp [Matrix.sub_mul, hs1L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs1R]
  · unfold embProjComp; simp [Matrix.sub_mul, hs2L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs2R]
  · unfold embProjComp; simp [Matrix.sub_mul, hs3L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs3R]

private lemma embProj01_hermitian (d : ℕ) :
    (embProj01 d)ᴴ = embProj01 d ∧ (embProjComp d)ᴴ = embProjComp d := by
  have h0 : (embProj01 d)ᴴ = embProj01 d := by
    unfold embProj01
    rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose, star_one]
  refine ⟨h0, ?_⟩
  unfold embProjComp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h0]

private lemma su2EmbedMat_conjTranspose (d : ℕ) (t y₁ y₂ y₃ : ℝ) :
    (su2EmbedMat d t y₁ y₂ y₃)ᴴ = su2EmbedMat d t (-y₁) (-y₂) (-y₃) := by
  obtain ⟨h1, h2, h3⟩ := embSigma_hermitian d
  obtain ⟨hp, hc⟩ := embProj01_hermitian d
  unfold su2EmbedMat
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1, h2, h3, hp, hc,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    neg_smul, smul_neg, smul_add]

/-- `su2EmbedMat d t y₁ y₂ y₃` is unitary on `Fin (d + 2)` whenever `t² + y₁² + y₂² + y₃² = 1`. -/
def su2Embed (d : ℕ) (t y₁ y₂ y₃ : ℝ) (hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    Matrix.unitaryGroup (Fin (d + 2)) ℂ :=
  ⟨su2EmbedMat d t y₁ y₂ y₃, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, su2EmbedMat_conjTranspose]
    have hnormC : (t : ℂ) * t + (y₁ : ℂ) * y₁ + (y₂ : ℂ) * y₂ + (y₃ : ℂ) * y₃ = 1 := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hnorm
      simpa [sq, Complex.ofReal_add, Complex.ofReal_mul] using h
    obtain ⟨s11, s22, s33, s12, s21, s23, s32, s31, s13, _, _⟩ := embSigma_algebra d
    obtain ⟨pp, cc, pc, cp, p1, p1R, p2, p2R, p3, p3R, c1, c1R, c2, c2R, c3, c3R⟩ := embProj01_mul_sigmas d
    unfold su2EmbedMat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pp, cc, pc, cp, p1, p1R, p2, p2R, p3, p3R, c1, c1R, c2, c2R, c3, c3R,
      s11, s22, s33, s12, s21, s23, s32, s31, s13, smul_zero, add_zero, zero_add,
      smul_add, smul_neg, smul_smul, Complex.ofReal_neg]
    have hcoeff :
        ((t : ℂ) * t + (-(Complex.I * Complex.I)) * ((y₁ : ℂ) * y₁ + (y₂ : ℂ) * y₂ + (y₃ : ℂ) * y₃)) = 1 := by
      rw [Complex.I_mul_I]; linear_combination hnormC
    -- Group all terms by the four matrices embProj01, embSigma1, embSigma2, embSigma3, embProjComp
    have hgrp :
        ((t : ℂ) * t) • embProj01 d +
          (t : ℂ) • (Complex.I • ((-(y₁ : ℂ)) • embSigma1 d + (-(y₂ : ℂ)) • embSigma2 d + (-(y₃ : ℂ)) • embSigma3 d)) +
          ((Complex.I * t) • ((y₁ : ℂ) • embSigma1 d + (y₂ : ℂ) • embSigma2 d + (y₃ : ℂ) • embSigma3 d) +
            ((Complex.I * y₁ * (Complex.I * -y₁)) • embProj01 d +
              (Complex.I * y₁ * (Complex.I * -y₂) * Complex.I) • embSigma3 d +
              -(Complex.I * y₁ * (Complex.I * -y₃) * Complex.I) • embSigma2 d +
            (-(Complex.I * y₂ * (Complex.I * -y₁) * Complex.I) • embSigma3 d +
              (Complex.I * y₂ * (Complex.I * -y₂)) • embProj01 d +
              (Complex.I * y₂ * (Complex.I * -y₃) * Complex.I) • embSigma1 d) +
            ((Complex.I * y₃ * (Complex.I * -y₁) * Complex.I) • embSigma2 d +
              -(Complex.I * y₃ * (Complex.I * -y₂) * Complex.I) • embSigma1 d +
              (Complex.I * y₃ * (Complex.I * -y₃)) • embProj01 d))) +
          embProjComp d =
        embProj01 d + embProjComp d := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; linear_combination (embProj01 d i j) * hnormC
    have hsum : embProj01 d + embProjComp d = 1 := by unfold embProjComp; abel
    rw [← hsum]
    convert hgrp using 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring⟩

/-- All three `SU(2)` conjugation formulas in Eq. (2.5) (plus invariance of complement
generators), proved unconditionally for every `d : ℕ` and `t² + y₁² + y₂² + y₃² = 1`. -/
theorem su2Embed_eq25_conjugation (d : ℕ) (t y₁ y₂ y₃ : ℝ)
    (hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    let V := (su2Embed d t y₁ y₂ y₃ hnorm).val
    (Vᴴ * embSigma1 d * V =
        ((t ^ 2 + y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 : ℝ) : ℂ) • embSigma1 d +
        ((2 * (y₁ * y₂ + t * y₃) : ℝ) : ℂ) • embSigma2 d +
        ((2 * (y₁ * y₃ - t * y₂) : ℝ) : ℂ) • embSigma3 d) ∧
    (Vᴴ * embSigma2 d * V =
        ((t ^ 2 + y₂ ^ 2 - y₁ ^ 2 - y₃ ^ 2 : ℝ) : ℂ) • embSigma2 d +
        ((2 * (y₂ * y₃ + t * y₁) : ℝ) : ℂ) • embSigma3 d +
        ((2 * (y₁ * y₂ - t * y₃) : ℝ) : ℂ) • embSigma1 d) ∧
    (Vᴴ * embSigma3 d * V =
        ((t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2 : ℝ) : ℂ) • embSigma3 d +
        ((2 * (y₁ * y₃ + t * y₂) : ℝ) : ℂ) • embSigma1 d +
        ((2 * (y₂ * y₃ - t * y₁) : ℝ) : ℂ) • embSigma2 d) ∧
    (∀ j : Fin (d + 2), j ≠ 0 → j ≠ 1 → V * compProj d j * Vᴴ = compProj d j) := by
  dsimp only
  obtain ⟨s11, s22, s33, s12, s21, s23, s32, s31, s13, _, _⟩ := embSigma_algebra d
  obtain ⟨pp, _, pc, _, p1, p1R, p2, p2R, p3, p3R, c1, c1R, c2, c2R, c3, c3R⟩ := embProj01_mul_sigmas d
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (su2EmbedMat d t y₁ y₂ y₃)ᴴ * embSigma1 d * su2EmbedMat d t y₁ y₂ y₃ = _
    rw [su2EmbedMat_conjTranspose]
    unfold su2EmbedMat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, pp, pc,
      p1, p1R, p2, p2R, p3, p3R, c1, c1R, c2R, c3R,
      s11, s22, s33, s12, s21, s23, s32, s31, s13, smul_zero, add_zero, zero_add,
      smul_add, smul_neg, smul_smul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI4]; ring
  · change (su2EmbedMat d t y₁ y₂ y₃)ᴴ * embSigma2 d * su2EmbedMat d t y₁ y₂ y₃ = _
    rw [su2EmbedMat_conjTranspose]
    unfold su2EmbedMat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, pp, pc,
      p1, p1R, p2, p2R, p3, p3R, c1R, c2, c2R, c3R,
      s11, s22, s33, s12, s21, s23, s32, s31, s13, smul_zero, add_zero, zero_add,
      smul_add, smul_neg, smul_smul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI4]; ring
  · change (su2EmbedMat d t y₁ y₂ y₃)ᴴ * embSigma3 d * su2EmbedMat d t y₁ y₂ y₃ = _
    rw [su2EmbedMat_conjTranspose]
    unfold su2EmbedMat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, pp, pc,
      p1, p1R, p2, p2R, p3, p3R, c1R, c2R, c3, c3R,
      s11, s22, s33, s12, s21, s23, s32, s31, s13, smul_zero, add_zero, zero_add,
      smul_add, smul_neg, smul_smul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI4]; ring
  · intro j hj0 hj1
    have h0j : (0 : Fin (d + 2)) ≠ j := Ne.symm hj0
    have h1j : (1 : Fin (d + 2)) ≠ j := Ne.symm hj1
    have hact : su2EmbedMat d t y₁ y₂ y₃ * compProj d j = compProj d j := by
      unfold su2EmbedMat embProjComp embProj01 embSigma1 embSigma2 embSigma3 compProj
      simp [Matrix.add_mul, Matrix.sub_mul, h0j, h1j]
    have hactH : compProj d j * (su2EmbedMat d t y₁ y₂ y₃)ᴴ = compProj d j := by
      rw [su2EmbedMat_conjTranspose]
      unfold su2EmbedMat embProjComp embProj01 embSigma1 embSigma2 embSigma3 compProj
      simp [Matrix.mul_add, Matrix.mul_sub, hj0, hj1]
    change su2EmbedMat d t y₁ y₂ y₃ * compProj d j * (su2EmbedMat d t y₁ y₂ y₃)ᴴ = compProj d j
    rw [hact, hactH]

/-- Unit-sphere identity for the Bloch vector `(z₁, z₂, z₃)` induced by `V₀† σ₃ V₀` in Eq. (2.5). -/
theorem su2_bloch_unit_norm {t y₁ y₂ y₃ : ℝ} (hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    (2 * (y₁ * y₃ + t * y₂)) ^ 2 + (2 * (y₂ * y₃ - t * y₁)) ^ 2 +
      (t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2) ^ 2 = 1 := by
  nlinarith [hnorm]

/-- Confirmed erratum `e007` (Sec. 1 Eq. (1.1) and Sec. 2 Eq. (2.2) & p. 4 `V₀`):
1. Omitting `j = 2` in Eq. (1.1) leaves `∑_{i ∈ {0,1}} P_i(x)² ≠ I₃` on `d = 3` (`(2,2)` entry is `0`).
2. Eq. (2.2)'s printed `w₁` with upper sum limit `k` equals `|0⟩⟨0|` (trace `1 ≠ 0`, not `σ₃`).
3. Page 4's printed `V₀ = t I + i ∑_{j=1}^3 y_j σ_j` at `t = 0, y₁ = 1` on `d = 3` is not unitary
   (`(V₀† V₀) 2 2 = 0 ≠ 1`). -/
theorem erratum_e007_eq11_eq22_V0_defects :
    ((embWeakOp 1 0 0 * embWeakOp 1 0 0 + embWeakOp 1 0 1 * embWeakOp 1 0 1) 2 2 = 0) ∧
    ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ) +
        Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℂ) -
        Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℂ)).trace = 1) ∧
    (((Complex.I • embSigma1 1)ᴴ * (Complex.I • embSigma1 1)) 2 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [embWeakOp_mul_diag, embWeakOp_apply]
  · simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
  · simp [embSigma1, Matrix.mul_apply]

/-! ## Section 2: `paperH`, weak POVM ensemble, repaired Theorems 2.1–2.2, and erratum `e003` -/

/-- The paper's auxiliary function `H(θ) = (1 + θ) log₂(1 + θ) + (1 - θ) log₂(1 - θ)` (p. 5),
using the continuous extension `0 log₂ 0 = 0` via `Real.negMulLog`. -/
def paperH (θ : ℝ) : ℝ :=
  -(Real.negMulLog (1 + θ) + Real.negMulLog (1 - θ)) / Real.log 2

theorem paperH_zero : paperH 0 = 0 := by
  unfold paperH Real.negMulLog; simp

theorem paperH_one : paperH 1 = 2 := by
  unfold paperH Real.negMulLog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, neg_zero, add_zero]
  field_simp [hlog2]

theorem paperH_even (θ : ℝ) : paperH (-θ) = paperH θ := by
  unfold paperH
  rw [show 1 + -θ = 1 - θ by ring, show 1 - -θ = 1 + θ by ring, add_comm]

/-- `paperH` is strictly increasing on `[0, 1]` and nonnegative on `[-1, 1]`. -/
theorem paperH_strictMonoOn : StrictMonoOn paperH (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold paperH
  rw [div_lt_div_iff_of_pos_right hlog2]
  have hstrict :
      (1 + a) * Real.log (1 + a) + (1 - a) * Real.log (1 - a) <
        (1 + b) * Real.log (1 + b) + (1 - b) * Real.log (1 - b) := by
    have hbpos : 0 < b := lt_of_le_of_lt ha.1 hab
    set t : ℝ := (b + a) / (2 * b)
    have ht0 : 0 < t := div_pos (by linarith [ha.1]) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mt : 0 < 1 - t := by linarith
    have hmem1 : 1 + b ∈ Set.Ici (0 : ℝ) := by simp; linarith [hb.1]
    have hmem2 : 1 - b ∈ Set.Ici (0 : ℝ) := by simp; linarith [hb.2]
    have hne : 1 + b ≠ 1 - b := by linarith
    have hc1 := Real.strictConvexOn_mul_log.2 hmem1 hmem2 hne ht0 h1mt (by ring)
    have hc2 := Real.strictConvexOn_mul_log.2 hmem2 hmem1 hne.symm ht0 h1mt (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have h1 : t * (1 + b) + (1 - t) * (1 - b) = 1 + a := by
      dsimp only [t]; field_simp [hbpos.ne']; ring
    have h2 : t * (1 - b) + (1 - t) * (1 + b) = 1 - a := by
      dsimp only [t]; field_simp [hbpos.ne']; ring
    rw [h1] at hc1
    rw [h2] at hc2
    have hadd := add_lt_add hc1 hc2
    have hcomb :
        t * ((1 + b) * Real.log (1 + b)) + (1 - t) * ((1 - b) * Real.log (1 - b)) +
          (t * ((1 - b) * Real.log (1 - b)) + (1 - t) * ((1 + b) * Real.log (1 + b))) =
        (1 + b) * Real.log (1 + b) + (1 - b) * Real.log (1 - b) := by ring
    linarith
  unfold Real.negMulLog
  linarith

theorem paperH_nonneg {θ : ℝ} (hlo : -1 ≤ θ) (hhi : θ ≤ 1) : 0 ≤ paperH θ := by
  have h01 : |θ| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg θ, abs_le.mpr ⟨hlo, hhi⟩⟩
  have heq : paperH θ = paperH |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, paperH_even]
  rw [heq, ← paperH_zero]
  exact paperH_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ h01 (abs_nonneg θ)

/-- Rotated weak measurement POVM `{P̃_i(x)²}` associated with `V : unitaryGroup (Fin (d + 2)) ℂ`
(Eq. (2.3)). -/
def rotWeakEffect (d : ℕ) (x : ℝ) (V : Matrix.unitaryGroup (Fin (d + 2)) ℂ) (i : Fin (d + 2)) :
    HermitianMat (Fin (d + 2)) ℂ :=
  ⟨V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ, by
    have hdiagH : (embWeakOp d x i * embWeakOp d x i)ᴴ = embWeakOp d x i * embWeakOp d x i := by
      ext a b
      rw [Matrix.conjTranspose_apply, embWeakOp_mul_diag, embWeakOp_mul_diag]
      by_cases hab : a = b
      · subst hab; simp [embWeakOp_apply]
        by_cases hi0 : i = 0
        · simp [hi0]; split_ifs <;> simp
        · by_cases hi1 : i = 1
          · simp [hi1]; split_ifs <;> simp
          · simp [hi0, hi1]; split_ifs <;> simp
      · simp [hab, Ne.symm hab]
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiagH]
    simp only [Matrix.mul_assoc]⟩

def rotWeakPOVM (d : ℕ) (x : ℝ) (V : Matrix.unitaryGroup (Fin (d + 2)) ℂ) :
    POVM (Fin (d + 2)) (Fin (d + 2)) where
  mats := rotWeakEffect d x V
  nonneg i := by
    rw [HermitianMat.zero_le_iff]
    change (V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ).PosSemidef
    have hH : (embWeakOp d x i)ᴴ = embWeakOp d x i := by
      ext a b
      rw [Matrix.conjTranspose_apply, embWeakOp_apply, embWeakOp_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [hab, Ne.symm hab]
    have hmul : V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ =
        (V.val * embWeakOp d x i) * (V.val * embWeakOp d x i)ᴴ := by
      rw [Matrix.conjTranspose_mul, hH]
      simp only [Matrix.mul_assoc]
    rw [hmul]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  normalized := by
    rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
    change ∑ i : Fin (d + 2), V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ = 1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, (embWeakOp_complete_and_comm d x).1, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property

/-- Explicit expression for the two active effects `E₀, E₁` of `embWeakOp`:
`P₀(x)² = (1/2)(P₀₁ - (tanh x) σ₃)` and `P₁(x)² = (1/2)(P₀₁ + (tanh x) σ₃)`. -/
theorem embWeakOp_sq_eq (d : ℕ) (x : ℝ) :
    embWeakOp d x 0 * embWeakOp d x 0 =
        ((1 / 2 : ℝ) : ℂ) • embProj01 d - ((Real.tanh x / 2 : ℝ) : ℂ) • embSigma3 d ∧
      embWeakOp d x 1 * embWeakOp d x 1 =
        ((1 / 2 : ℝ) : ℂ) • embProj01 d + ((Real.tanh x / 2 : ℝ) : ℂ) • embSigma3 d ∧
      (∀ j : Fin (d + 2), j ≠ 0 → j ≠ 1 → embWeakOp d x j * embWeakOp d x j = compProj d j) := by
  have hm : (weakCoefficient (-1) x) ^ 2 = (1 - Real.tanh x) / 2 := by
    unfold weakCoefficient
    rw [Real.sq_sqrt (by linarith [Real.tanh_lt_one x])]; ring
  have hp : (weakCoefficient 1 x) ^ 2 = (1 + Real.tanh x) / 2 := by
    unfold weakCoefficient
    rw [Real.sq_sqrt (by linarith [Real.neg_one_lt_tanh x])]; ring
  have h01 := fin_zero_ne_one d
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    rw [embWeakOp_mul_diag]
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0
      · subst ha0
        simp only [↓reduceIte, embWeakOp_apply, Matrix.sub_apply, Matrix.smul_apply,
          embProj01, embSigma3, Matrix.add_apply, Matrix.single_apply, smul_eq_mul,
          h01.symm]
        have hC : (weakCoefficient (-1) x : ℂ) * (weakCoefficient (-1) x : ℂ) =
            ((1 / 2 : ℝ) : ℂ) - ((Real.tanh x / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hm, ← Complex.ofReal_sub]; congr 1; ring
        simpa [h01] using hC
      · by_cases ha1 : a = 1
        · subst ha1
          simp only [↓reduceIte, embWeakOp_apply, Matrix.sub_apply, Matrix.smul_apply,
            embProj01, embSigma3, Matrix.add_apply, Matrix.single_apply, h01.symm, smul_eq_mul]
          have hC : (weakCoefficient 1 x : ℂ) * (weakCoefficient 1 x : ℂ) =
              ((1 / 2 : ℝ) : ℂ) - ((Real.tanh x / 2 : ℝ) : ℂ) * (-1) := by
            rw [← Complex.ofReal_mul, ← sq, hp]
            have : (((1 + Real.tanh x) / 2 : ℝ) : ℂ) =
                ((1 / 2 : ℝ) : ℂ) - ((Real.tanh x / 2 : ℝ) : ℂ) * (-1) := by
              push_cast; ring
            exact this
          simpa [h01] using hC
        · simp [embWeakOp_apply, embProj01, embSigma3, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
    · simp only [hab, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, embProj01, embSigma3,
        Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
      have h0 : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      have h1 : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      simp [h0, h1]
  · ext a b
    rw [embWeakOp_mul_diag]
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0
      · subst ha0
        simp only [↓reduceIte, embWeakOp_apply, Matrix.add_apply, Matrix.smul_apply,
          embProj01, embSigma3, Matrix.single_apply, h01.symm, smul_eq_mul]
        have hC : (weakCoefficient 1 x : ℂ) * (weakCoefficient 1 x : ℂ) =
            ((1 / 2 : ℝ) : ℂ) + ((Real.tanh x / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hp, ← Complex.ofReal_add]; congr 1; ring
        simpa [h01] using hC
      · by_cases ha1 : a = 1
        · subst ha1
          simp only [↓reduceIte, embWeakOp_apply, Matrix.add_apply, Matrix.smul_apply,
            embProj01, embSigma3, Matrix.single_apply, h01.symm, smul_eq_mul]
          have hC : (weakCoefficient (-1) x : ℂ) * (weakCoefficient (-1) x : ℂ) =
              ((1 / 2 : ℝ) : ℂ) + ((Real.tanh x / 2 : ℝ) : ℂ) * (-1) := by
            rw [← Complex.ofReal_mul, ← sq, hm]
            have : (((1 - Real.tanh x) / 2 : ℝ) : ℂ) =
                ((1 / 2 : ℝ) : ℂ) + ((Real.tanh x / 2 : ℝ) : ℂ) * (-1) := by
              push_cast; ring
            exact this
          simpa [h01] using hC
        · simp [embWeakOp_apply, h01.symm, embProj01, embSigma3, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
    · simp only [hab, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, embProj01, embSigma3,
        Matrix.single_apply, smul_eq_mul]
      have h0 : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      have h1 : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
      simp [h0, h1]
  · intro j hj0 hj1
    ext a b
    rw [embWeakOp_mul_diag, compProj, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, embWeakOp_apply]
      by_cases haj : a = j
      · subst haj; simp [hj0, hj1]
      · simp [hj0, hj1, haj, Ne.symm haj]
    · have hne : ¬(j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
      simp [hab, hne]

/-- Exact von Neumann entropy in bits of a `D`-dimensional qubit-block state
`(1 / D) (I + v₁ σ₁ + v₂ σ₂ + v₃ σ₃)` (Eq. (2.8)):
`S_bit(ρ_v) = log₂ D - (1 / D) paperH (‖v‖₂)`. -/
theorem blockState_S_bit (d : ℕ) (ρ : MState (Fin (d + 2))) (v₁ v₂ v₃ : ℝ)
    (hv : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 ≤ 1)
    (hρ : ρ.m = (((d + 2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (1 + (v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d)) :
    S_bit ρ = Real.logb 2 (d + 2) - (1 / (d + 2 : ℝ)) * paperH (Real.sqrt (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)) := by
  let D : ℝ := d + 2
  have hD : 0 < D := by positivity
  let θ : ℝ := Real.sqrt (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    exact le_trans (Real.sqrt_le_sqrt hv) (by norm_num)
  have hθsq : θ ^ 2 = v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
  -- Construct explicit SU(2) unitary diagonalizing the active {0,1} block of ρ!
  have hex : ∃ U : Matrix.unitaryGroup (Fin (d + 2)) ℂ,
      (ρ.uConj U).m = Matrix.diagonal (fun i : Fin (d + 2) =>
        if i = 0 then (((1 + θ) / D : ℝ) : ℂ)
        else if i = 1 then (((1 - θ) / D : ℝ) : ℂ)
        else ((1 / D : ℝ) : ℂ)) := by
    by_cases hθz : θ = 0
    · have hv0 : v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
        have hsq : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = 0 := by rw [← hθsq, hθz]; norm_num
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      refine ⟨1, ?_⟩
      change (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) * ρ.m * (1 : Matrix _ _ ℂ)ᴴ = _
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hρ, hv0.1, hv0.2.1, hv0.2.2, hθz]
      ext a b
      simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, add_zero, sub_zero, one_div]
      by_cases hab : a = b
      · subst hab; by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> simp [ha0, ha1, D]
      · simp [hab]
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      -- Unit vector n = (v₁/θ, v₂/θ, v₃/θ); build SU(2) rotating n to (0,0,1)!
      let n₁ : ℝ := v₁ / θ
      let n₂ : ℝ := v₂ / θ
      let n₃ : ℝ := v₃ / θ
      have hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 := by
        dsimp only [n₁, n₂, n₃]; field_simp [hθpos.ne']; linarith [hθsq]
      -- Find (t, y₁, y₂, y₃) with t² + y₁² + y₂² + y₃² = 1 and V† (n·σ) V = σ₃, i.e. V σ₃ V† = n·σ
      -- Take W = V† = su2Embed d t (-y₁) (-y₂) (-y₃) so W† σ₃ W = V σ₃ V† = n·σ, hence V† (n·σ) V = σ₃!
      have hex_su2 : ∃ t y₁ y₂ y₃ : ℝ, t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 ∧
          2 * (y₁ * y₃ + t * y₂) = n₁ ∧
          2 * (y₂ * y₃ - t * y₁) = n₂ ∧
          t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = n₃ := by
        by_cases hn3 : n₃ = -1
        · refine ⟨0, 1, 0, 0, by norm_num, ?_, ?_, ?_⟩
          · have : n₁ = 0 := by nlinarith [hn, hn3]
            linarith
          · have : n₂ = 0 := by nlinarith [hn, hn3]
            linarith
          · linarith
        · have h1p : 0 < 1 + n₃ := by
            have hge : -1 ≤ n₃ := by nlinarith [hn, sq_nonneg n₁, sq_nonneg n₂]
            exact lt_of_le_of_ne (by linarith) (fun h => hn3 (by linarith))
          let r : ℝ := Real.sqrt ((1 + n₃) / 2)
          have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
          have hrsq : r ^ 2 = (1 + n₃) / 2 := Real.sq_sqrt (by linarith)
          refine ⟨r, -n₂ / (2 * r), n₁ / (2 * r), 0, ?_, ?_, ?_, ?_⟩
          · have h2r : 2 * r ≠ 0 := by linarith
            field_simp [h2r]
            nlinarith [hrsq, hn]
          · field_simp [hrpos.ne']; ring
          · field_simp [hrpos.ne']; ring
          · have h2r : 2 * r ≠ 0 := by linarith
            field_simp [h2r]
            nlinarith [hrsq, hn]
      obtain ⟨t, y₁, y₂, y₃, hnorm, hz1, hz2, hz3⟩ := hex_su2
      -- Let W = su2Embed d t y₁ y₂ y₃ hnorm, so Wᴴ σ₃ W = n₁ σ₁ + n₂ σ₂ + n₃ σ₃.
      -- Then U = Wᴴ satisfies U (n·σ) Uᴴ = Wᴴ (W σ₃ Wᴴ) W? Wait: we want U (n·σ) Uᴴ = σ₃, so U = W!
      -- Wait: Wᴴ σ₃ W = n·σ => W (n·σ) Wᴴ = W Wᴴ σ₃ W Wᴴ = σ₃! So U := W!
      let W := su2Embed d t y₁ y₂ y₃ hnorm
      refine ⟨W, ?_⟩
      have hconj3 := (su2Embed_eq25_conjugation d t y₁ y₂ y₃ hnorm).2.2.1
      rw [hz1, hz2, hz3] at hconj3
      have hW_mul : W.val * ((n₁ : ℂ) • embSigma1 d + (n₂ : ℂ) • embSigma2 d + (n₃ : ℂ) • embSigma3 d) * W.valᴴ =
          embSigma3 d := by
        have h1 : W.valᴴ * embSigma3 d * W.val =
            (n₁ : ℂ) • embSigma1 d + (n₂ : ℂ) • embSigma2 d + (n₃ : ℂ) • embSigma3 d := by
          convert hconj3 using 1; abel
        have hW1 : W.val * W.valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.property
        calc W.val * ((n₁ : ℂ) • embSigma1 d + (n₂ : ℂ) • embSigma2 d + (n₃ : ℂ) • embSigma3 d) * W.valᴴ
            = W.val * (W.valᴴ * embSigma3 d * W.val) * W.valᴴ := by rw [← h1]
          _ = (W.val * W.valᴴ) * embSigma3 d * (W.val * W.valᴴ) := by simp only [Matrix.mul_assoc]
          _ = embSigma3 d := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
      have hW1 : W.val * W.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.property
      have hvec : (v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d =
          (θ : ℂ) • ((n₁ : ℂ) • embSigma1 d + (n₂ : ℂ) • embSigma2 d + (n₃ : ℂ) • embSigma3 d) := by
        simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
        have h1 : θ * n₁ = v₁ := mul_div_cancel₀ v₁ hθpos.ne'
        have h2 : θ * n₂ = v₂ := mul_div_cancel₀ v₂ hθpos.ne'
        have h3 : θ * n₃ = v₃ := mul_div_cancel₀ v₃ hθpos.ne'
        rw [h1, h2, h3]
      change W.val * ρ.m * W.valᴴ = _
      rw [hρ]
      have hsum_vec : (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) +
          (v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d =
          1 + ((v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d) := by
        abel
      have hstep : W.val * ((((d + 2 : ℝ)⁻¹ : ℝ) : ℂ) •
          (1 + (v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d)) * W.valᴴ =
          (((d + 2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (θ : ℂ) • embSigma3 d) := by
        rw [hsum_vec, hvec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, hW1, Matrix.mul_smul, Matrix.smul_mul, hW_mul]
      rw [hstep]
      have h01 := fin_zero_ne_one d
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, embSigma3,
        Matrix.single_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        by_cases ha0 : a = 0
        · subst ha0; simp [D, div_eq_inv_mul]
        · by_cases ha1 : a = 1
          · subst ha1; simp [h01.symm, D, div_eq_inv_mul, sub_eq_add_neg]
          · simp [Ne.symm ha0, Ne.symm ha1, ha0, ha1, D]
      · have h0 : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
        have h1 : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => hab (h.1.symm.trans h.2)
        simp [hab, h0, h1]
  obtain ⟨U, hU⟩ := hex
  let p : ProbDistribution (Fin (d + 2)) :=
    ProbDistribution.mk'
      (fun i => if i = 0 then (1 + θ) / D else if i = 1 then (1 - θ) / D else 1 / D)
      (fun i => by
        split_ifs
        · exact div_nonneg (by linarith) hD.le
        · exact div_nonneg (by linarith) hD.le
        · exact div_nonneg (by norm_num) hD.le)
      (by
        have h01 := fin_zero_ne_one d
        have hsplit : (∑ i : Fin (d + 2),
            if i = 0 then (1 + θ) / D else if i = 1 then (1 - θ) / D else 1 / D) =
          ((1 + θ) / D + (1 - θ) / D) +
            ∑ i ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1}, (1 / D : ℝ) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (Fin (d + 2)))), add_comm]
          congr 1
          · rw [Finset.sum_pair h01]; simp [h01.symm]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.2.1, hi.2.2]
        rw [hsplit, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, Finset.card_pair h01]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        dsimp only [D]
        field_simp [hD.ne']
        ring)
  have heq : ρ.uConj U = MState.ofClassical p := by
    apply MState.ext_m
    rw [hU]
    ext a b
    simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0
      · subst ha0; simp [p, ProbDistribution.mk']
      · by_cases ha1 : a = 1
        · subst ha1; simp [ha0, p, ProbDistribution.mk']
        · simp [ha0, ha1, p, ProbDistribution.mk']
    · simp [hab]
  have hS : Sᵥₙ ρ = Hₛ p := by
    have h1 : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := congrArg Hₛ (MState.uConj_spectrum_eq ρ U)
    rw [← h1, heq, Sᵥₙ_ofClassical]
  -- Evaluate Hₛ p = log D - (1 / D) * (-negMulLog (1 + θ) - negMulLog (1 - θ))
  have hscale : ∀ x : ℝ, 0 ≤ x →
      Real.negMulLog (x / D) = Real.negMulLog x / D + (x / D) * Real.log D := by
    intro x hx
    unfold Real.negMulLog
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [Real.log_div hxpos.ne' hD.ne']
      ring
  have h01 := fin_zero_ne_one d
  have hHs : Hₛ p = Real.log D + (Real.negMulLog (1 + θ) + Real.negMulLog (1 - θ)) / D := by
    have hsplit : Hₛ p =
        Real.negMulLog ((1 + θ) / D) + Real.negMulLog ((1 - θ) / D) +
          ∑ _i ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1}, Real.negMulLog (1 / D) := by
      unfold Hₛ H₁
      rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (Fin (d + 2)))), add_comm]
      congr 1
      · rw [Finset.sum_pair h01]
        change Real.negMulLog (p 0) + Real.negMulLog (p 1) = _
        simp [p, ProbDistribution.mk', h01.symm]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        change Real.negMulLog (p i) = _
        simp [p, ProbDistribution.mk', hi.2.1, hi.2.2]
    rw [hsplit, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair h01]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hscale (1 + θ) (by linarith), hscale (1 - θ) (by linarith), hscale 1 (by norm_num)]
    simp only [Real.negMulLog_one, zero_div, zero_add]
    dsimp only [D]
    field_simp [hD.ne']
    ring
  unfold S_bit paperH Real.logb
  rw [hS, hHs]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp only [D]
  field_simp [hlog2, hD.ne']
  ring

/-- The three-term correlation matrix `D⁻² (I ⊗ I + ∑_{j,k=1}^3 t_{jk} σ_j ⊗ σ_k)` (Eq. (2.11)). -/
def corrMat3x3 (d : ℕ) (T : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℂ :=
  let s : Fin 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ
    | 0 => embSigma1 d
    | 1 => embSigma2 d
    | 2 => embSigma3 d
  (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) •
    ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) +
      ∑ j : Fin 3, ∑ k : Fin 3, ((T j k : ℝ) : ℂ) • (s j ⊗ₖ s k))

/-- Exact trace identities `Tr(σ_a σ_b) = 2 δ_{ab}` and `Tr(σ_a) = 0` on `Fin (d + 2)`. -/
private lemma embSigma_traces (d : ℕ) :
    (embSigma1 d).trace = 0 ∧ (embSigma2 d).trace = 0 ∧ (embSigma3 d).trace = 0 ∧
      (embProj01 d).trace = 2 ∧
      (embSigma1 d * embSigma1 d).trace = 2 ∧ (embSigma2 d * embSigma2 d).trace = 2 ∧
      (embSigma3 d * embSigma3 d).trace = 2 ∧
      (embSigma1 d * embSigma2 d).trace = 0 ∧ (embSigma2 d * embSigma1 d).trace = 0 ∧
      (embSigma2 d * embSigma3 d).trace = 0 ∧ (embSigma3 d * embSigma2 d).trace = 0 ∧
      (embSigma3 d * embSigma1 d).trace = 0 ∧ (embSigma1 d * embSigma3 d).trace = 0 := by
  have h01 := fin_zero_ne_one d
  have htr_single : ∀ a b : Fin (d + 2), ∀ c : ℂ,
      (Matrix.single a b c).trace = if a = b then c else 0 := by
    intro a b c
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Matrix.trace, Finset.sum_eq_single a]
      · simp [Matrix.diag]
      · intro k _ hka; simp [Matrix.diag, Ne.symm hka]
      · simp
    · simp only [hab, ↓reduceIte, Matrix.trace]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [Matrix.diag, Matrix.single_apply]
      have : ¬(a = k ∧ b = k) := fun h => hab (h.1.trans h.2.symm)
      simp [this]
  have hs1 : (embSigma1 d).trace = 0 := by
    unfold embSigma1; rw [Matrix.trace_add, htr_single, htr_single]; simp [h01, h01.symm]
  have hs2 : (embSigma2 d).trace = 0 := by
    unfold embSigma2; rw [Matrix.trace_add, htr_single, htr_single]; simp [h01, h01.symm]
  have hs3 : (embSigma3 d).trace = 0 := by
    unfold embSigma3; rw [Matrix.trace_add, htr_single, htr_single]; simp
  have hp01 : (embProj01 d).trace = 2 := by
    unfold embProj01; rw [Matrix.trace_add, htr_single, htr_single]; norm_num
  obtain ⟨s11, s22, s33, s12, s21, s23, s32, s31, s13, _, _⟩ := embSigma_algebra d
  refine ⟨hs1, hs2, hs3, hp01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [s11, s22, s33, s12, s21, s23, s32, s31, s13, hs1, hs2, hs3, hp01]

/-- Automatically, any valid `MState` of the qubit-block form `(1/D)(I + v₁ σ₁ + v₂ σ₂ + v₃ σ₃)`
has Bloch vector inside the unit ball `v₁² + v₂² + v₃² ≤ 1`. -/
theorem blockState_bloch_norm_sq_le_one (d : ℕ) (ρ : MState (Fin (d + 2))) (v₁ v₂ v₃ : ℝ)
    (hρ : ρ.m = (((d + 2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (1 + (v₁ : ℂ) • embSigma1 d + (v₂ : ℂ) • embSigma2 d + (v₃ : ℂ) • embSigma3 d)) :
    v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 ≤ 1 := by
  let D : ℝ := d + 2
  have hD : 0 < D := by positivity
  let r : ℝ := Real.sqrt (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
  have h01 := fin_zero_ne_one d
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2
  have hquad : ∀ α β : ℂ,
      0 ≤ (star (fun i : Fin (d + 2) => if i = 0 then α else if i = 1 then β else 0) ⬝ᵥ
        (ρ.m *ᵥ (fun i : Fin (d + 2) => if i = 0 then α else if i = 1 then β else 0))).re := by
    intro α β
    have h0 := hpsd (fun i : Fin (d + 2) => if i = 0 then α else if i = 1 then β else 0)
    exact (Complex.le_def.mp h0).1
  have heval : ∀ α β : ℂ,
      star (fun i : Fin (d + 2) => if i = 0 then α else if i = 1 then β else 0) ⬝ᵥ
        (ρ.m *ᵥ (fun i : Fin (d + 2) => if i = 0 then α else if i = 1 then β else 0)) =
      ((D⁻¹ : ℝ) : ℂ) *
        (star α * α * (1 + (v₃ : ℂ)) + star α * β * ((v₁ : ℂ) - Complex.I * (v₂ : ℂ)) +
          star β * α * ((v₁ : ℂ) + Complex.I * (v₂ : ℂ)) + star β * β * (1 - (v₃ : ℂ))) := by
    intro α β
    let ψ : Fin (d + 2) → ℂ := fun i => if i = 0 then α else if i = 1 then β else 0
    have hmul : ∀ i : Fin (d + 2),
        (ρ.m *ᵥ ψ) i = ρ.m i 0 * α + ρ.m i 1 * β := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (Fin (d + 2)))), add_comm]
      have hrest : ∑ j ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1}, ρ.m i j * ψ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [ψ, hj.2.1, hj.2.2]
      rw [hrest, add_zero, Finset.sum_pair h01]
      simp [ψ, h01.symm]
    have hdot : star ψ ⬝ᵥ (ρ.m *ᵥ ψ) =
        star α * (ρ.m 0 0 * α + ρ.m 0 1 * β) + star β * (ρ.m 1 0 * α + ρ.m 1 1 * β) := by
      simp only [dotProduct, Pi.star_apply]
      rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (Fin (d + 2)))), add_comm]
      have hrest : ∑ i ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1},
          star (ψ i) * (ρ.m *ᵥ ψ) i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [ψ, hi.2.1, hi.2.2]
      rw [hrest, add_zero, Finset.sum_pair h01, hmul 0, hmul 1]
      simp [ψ, h01.symm]
    have hm00 : ρ.m 0 0 = ((D⁻¹ : ℝ) : ℂ) * (1 + (v₃ : ℂ)) := by
      rw [hρ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, embSigma1, embSigma2,
        embSigma3, Matrix.single_apply, smul_eq_mul, h01.symm, ↓reduceIte, and_self,
        false_and, and_false, mul_one, mul_zero, add_zero, D]
    have hm11 : ρ.m 1 1 = ((D⁻¹ : ℝ) : ℂ) * (1 - (v₃ : ℂ)) := by
      rw [hρ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, embSigma1, embSigma2,
        embSigma3, Matrix.single_apply, smul_eq_mul, h01, ↓reduceIte, and_self,
        false_and, and_false, mul_zero, add_zero, zero_add, D]
      ring
    have hm01 : ρ.m 0 1 = ((D⁻¹ : ℝ) : ℂ) * ((v₁ : ℂ) - Complex.I * (v₂ : ℂ)) := by
      rw [hρ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h01, embSigma1, embSigma2,
        embSigma3, Matrix.single_apply, smul_eq_mul, h01, h01.symm, ↓reduceIte, and_self,
        false_and, and_false, mul_zero, add_zero, zero_add, D]
      ring
    have hm10 : ρ.m 1 0 = ((D⁻¹ : ℝ) : ℂ) * ((v₁ : ℂ) + Complex.I * (v₂ : ℂ)) := by
      rw [hρ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h01.symm, embSigma1,
        embSigma2, embSigma3, Matrix.single_apply, smul_eq_mul, h01, h01.symm, ↓reduceIte,
        and_self, false_and, and_false, mul_zero, add_zero, zero_add, D]
      ring
    rw [hdot, hm00, hm01, hm10, hm11]; ring
  have hr_le : r ≤ 1 := by
    by_cases hv3 : v₃ = r
    · have h1 := hquad 0 1
      rw [heval 0 1] at h1
      simp only [star_zero, zero_mul, add_zero, zero_add, star_one, one_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.one_re, sub_zero] at h1
      have hpos : 0 < D⁻¹ := inv_pos.mpr hD
      nlinarith [h1, hpos, hv3]
    · have hv3_lt : v₃ < r := by
        have hle : v₃ ≤ r := by
          have : v₃ ^ 2 ≤ r ^ 2 := by linarith [hrsq, sq_nonneg v₁, sq_nonneg v₂]
          nlinarith [sq_nonneg (r - v₃)]
        exact lt_of_le_of_ne hle hv3
      have hrpos : 0 < r := by
        by_contra h
        have hrzero : r = 0 := le_antisymm (not_lt.mp h) hr0
        have hv1 : v₁ = 0 := by nlinarith [hrsq, hrzero, sq_nonneg v₂, sq_nonneg v₃]
        have hv2 : v₂ = 0 := by nlinarith [hrsq, hrzero, sq_nonneg v₁, sq_nonneg v₃]
        have hv3z : v₃ = 0 := by nlinarith [hrsq, hrzero, sq_nonneg v₁, sq_nonneg v₂]
        exact hv3 (by linarith)
      have h1 := hquad ((r - v₃ : ℝ) : ℂ) (-((v₁ : ℂ) + Complex.I * (v₂ : ℂ)))
      rw [heval] at h1
      have hre :
          (((D⁻¹ : ℝ) : ℂ) *
            (star ((r - v₃ : ℝ) : ℂ) * ((r - v₃ : ℝ) : ℂ) * (1 + (v₃ : ℂ)) +
              star ((r - v₃ : ℝ) : ℂ) * (-((v₁ : ℂ) + Complex.I * (v₂ : ℂ))) *
                ((v₁ : ℂ) - Complex.I * (v₂ : ℂ)) +
              star (-((v₁ : ℂ) + Complex.I * (v₂ : ℂ))) * ((r - v₃ : ℝ) : ℂ) *
                ((v₁ : ℂ) + Complex.I * (v₂ : ℂ)) +
              star (-((v₁ : ℂ) + Complex.I * (v₂ : ℂ))) * (-((v₁ : ℂ) + Complex.I * (v₂ : ℂ))) *
                (1 - (v₃ : ℂ)))).re =
          D⁻¹ * (2 * r * (r - v₃) * (1 - r)) := by
        simp only [Complex.star_def, map_neg, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im]
        linear_combination D⁻¹ * (1 - 2 * r + v₃) * (-hrsq)
      rw [hre] at h1
      have hcoeff : 0 < D⁻¹ * (2 * r * (r - v₃)) := by
        have : 0 < D⁻¹ := inv_pos.mpr hD
        positivity
      nlinarith [h1, hcoeff]
  nlinarith [hrsq, hr0, hr_le]

/-- Exact weak-measurement classical correlation (REPAIRING Theorems 2.1, 2.2, 3.1 / `e003`!):
for ANY valid bipartite `MState` `ρ` with `ρ.m = corrMat3x3 d T` and ANY `SU(2)`-rotated
weak measurement `rotWeakPOVM d x V` (`V = su2Embed d t y₁ y₂ y₃ hnorm`),
the outcome distribution is uniform `p_i = 1 / D`, and the exact Holevo classical
correlation in bits is **`(2 / D²) paperH θ`** (NOT `(2 / D) paperH θ`!), where
`θ = |tanh x| √(∑_k (∑_j z_j T_{jk})²)` and `(z₁, z₂, z₃)` is the Bloch image of `V σ₃ V†`. -/
theorem corrMat3x3_weak_classicalCorr (d : ℕ) (T : Fin 3 → Fin 3 → ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) (hρ : ρ.m = corrMat3x3 d T)
    (x t y₁ y₂ y₃ : ℝ) (hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    let V := su2Embed d t y₁ y₂ y₃ hnorm
    let z : Fin 3 → ℝ
      | 0 => 2 * (y₁ * y₃ - t * y₂)
      | 1 => 2 * (y₂ * y₃ + t * y₁)
      | 2 => t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2
    let w : Fin 3 → ℝ := fun k => ∑ j : Fin 3, z j * T j k
    let θ : ℝ := |Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
    (∀ i : Fin (d + 2), (povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ) = (d + 2 : ℝ)⁻¹) ∧
      I_bit (qcState ρ.SWAP (rotWeakPOVM d x V)) =
        (2 / (d + 2 : ℝ) ^ 2) * paperH θ := by
  dsimp only
  let D : ℝ := d + 2
  have hD : 0 < D := by positivity
  let V := su2Embed d t y₁ y₂ y₃ hnorm
  let z : Fin 3 → ℝ
    | 0 => 2 * (y₁ * y₃ - t * y₂)
    | 1 => 2 * (y₂ * y₃ + t * y₁)
    | 2 => t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2
  let w : Fin 3 → ℝ := fun k => ∑ j : Fin 3, z j * T j k
  let s : Fin 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ
    | 0 => embSigma1 d
    | 1 => embSigma2 d
    | 2 => embSigma3 d
  have htr_all := embSigma_traces d
  -- First compute the SWAP reduced states: both are MState.uniform!
  have htr_s : ∀ j : Fin 3, (s j).trace = 0 := by
    intro j; fin_cases j <;> simp [s, htr_all]
  have htr_one : (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ).trace = (D : ℂ) := by
    simp [Matrix.trace_one, D]
  have hSWAP_m : ∀ b₁ a₁ b₂ a₂, ρ.SWAP.m (b₁, a₁) (b₂, a₂) = ρ.m (a₁, b₁) (a₂, b₂) :=
    fun _ _ _ _ => rfl
  have hunif_m : (MState.uniform : MState (Fin (d + 2))).m =
      ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) := by
    ext a b
    simp only [MState.uniform, MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform_def,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, D]
    by_cases hab : a = b <;> simp [hab]
  have hmargR : ρ.SWAP.traceRight = MState.uniform := by
    apply MState.ext_m
    ext b₁ b₂
    change ∑ a : Fin (d + 2), ρ.m (a, b₁) (a, b₂) = (MState.uniform : MState (Fin (d + 2))).m b₁ b₂
    rw [hρ, hunif_m]
    unfold corrMat3x3
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hzero : ∀ j k : Fin 3,
        (∑ a : Fin (d + 2), ((T j k : ℝ) : ℂ) * (s j a a * s k b₁ b₂)) = 0 := by
      intro j k
      have : (∑ a : Fin (d + 2), ((T j k : ℝ) : ℂ) * (s j a a * s k b₁ b₂)) =
          ((T j k : ℝ) : ℂ) * (s j).trace * s k b₁ b₂ := by
        rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by simp [Matrix.diag]; ring
      rw [this, htr_s j, mul_zero, zero_mul]
    have hsum0 : (∑ a : Fin (d + 2), ∑ j : Fin 3, ∑ k : Fin 3,
        ((T j k : ℝ) : ℂ) * (s j a a * s k b₁ b₂)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => hzero j k
    have hsum1 : (∑ a : Fin (d + 2), (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a a *
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b₁ b₂) =
        (D : ℂ) * (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b₁ b₂ := by
      rw [← Finset.sum_mul]; congr 1
    rw [hsum1, hsum0, add_zero]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [Matrix.one_apply_eq, mul_one]
      have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      simp only [D, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_ofNat] at hDc ⊢
      field_simp [hDc]
    · simp [Matrix.one_apply_ne hb]
  have hmargL : ρ.SWAP.traceLeft = MState.uniform := by
    apply MState.ext_m
    ext a₁ a₂
    change ∑ b : Fin (d + 2), ρ.m (a₁, b) (a₂, b) = (MState.uniform : MState (Fin (d + 2))).m a₁ a₂
    rw [hρ, hunif_m]
    unfold corrMat3x3
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hzero : ∀ j k : Fin 3,
        (∑ b : Fin (d + 2), ((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b b)) = 0 := by
      intro j k
      have : (∑ b : Fin (d + 2), ((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b b)) =
          ((T j k : ℝ) : ℂ) * s j a₁ a₂ * (s k).trace := by
        rw [Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by simp [Matrix.diag]; ring
      rw [this, htr_s k, mul_zero]
    have hsum0 : (∑ b : Fin (d + 2), ∑ j : Fin 3, ∑ k : Fin 3,
        ((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b b)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => hzero j k
    have hsum1 : (∑ b : Fin (d + 2), (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a₁ a₂ *
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b b) =
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a₁ a₂ * (D : ℂ) := by
      rw [← Finset.mul_sum]; congr 1
    rw [hsum1, hsum0, add_zero]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [Matrix.one_apply_eq, one_mul, mul_one]
      have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      simp only [D, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_ofNat] at hDc ⊢
      field_simp [hDc]
    · simp [Matrix.one_apply_ne ha]
  -- Compute trace of every rotated effect: Tr(E_i) = 1!
  have htrE : ∀ i : Fin (d + 2), (rotWeakEffect d x V i).mat.trace = 1 := by
    intro i
    change (V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ).trace = 1
    have hVU : V.valᴴ * V.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
    rw [Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
    by_cases hi0 : i = 0
    · subst hi0
      rw [(embWeakOp_sq_eq d x).1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        htr_all.2.2.2.1, htr_all.2.2.1]
      simp
    · by_cases hi1 : i = 1
      · subst hi1
        rw [(embWeakOp_sq_eq d x).2.1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          htr_all.2.2.2.1, htr_all.2.2.1]
        simp
      · rw [(embWeakOp_sq_eq d x).2.2 i hi0 hi1]
        unfold compProj
        rw [Matrix.trace, Finset.sum_eq_single i]
        · simp [Matrix.diag]
        · intro k _ hki; simp [Matrix.diag, Ne.symm hki]
        · simp
  have hprob : ∀ i : Fin (d + 2), (povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ) = D⁻¹ := by
    intro i
    change (⟪rotWeakEffect d x V i, ρ.SWAP.traceLeft.M⟫ : ℝ) = D⁻¹
    rw [hmargL, HermitianMat.inner_eq_re_trace]
    change ((rotWeakEffect d x V i).mat * (MState.uniform : MState (Fin (d + 2))).m).trace.re = D⁻¹
    rw [hunif_m, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htrE i]
    simp
  refine ⟨hprob, ?_⟩
  -- Compute unnormPostMat ρ.SWAP E_i for every i!
  have hunnorm : ∀ E : HermitianMat (Fin (d + 2)) ℂ,
      unnormPostMat ρ.SWAP E =
        (((D ^ 2)⁻¹ : ℝ) : ℂ) •
          (E.mat.trace • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) +
            ∑ j : Fin 3, ∑ k : Fin 3, (((T j k : ℝ) : ℂ) * (s j * E.mat).trace) • s k) := by
    intro E
    ext b₁ b₂
    rw [unnormPostMat_apply]
    have hstep : ∀ a₁ a₂, ρ.SWAP.m (b₁, a₁) (b₂, a₂) = corrMat3x3 d T (a₁, b₁) (a₂, b₂) :=
      fun a₁ a₂ => by rw [hSWAP_m, hρ]
    simp_rw [hstep]
    unfold corrMat3x3
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ a₁ : Fin (d + 2), ∑ a₂ : Fin (d + 2),
        ((D ^ 2)⁻¹ : ℂ) * ((1 : Matrix _ _ ℂ) a₁ a₂ * (1 : Matrix _ _ ℂ) b₁ b₂) * E.mat a₂ a₁) =
        ((D ^ 2)⁻¹ : ℂ) * (E.mat.trace * (1 : Matrix _ _ ℂ) b₁ b₂) := by
      rw [Matrix.trace, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · simp [Matrix.diag]; ring
      · intro a₂ _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
      · simp
    have h2 : ∀ j k : Fin 3,
        (∑ a₁ : Fin (d + 2), ∑ a₂ : Fin (d + 2),
          ((D ^ 2)⁻¹ : ℂ) * (((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b₁ b₂)) * E.mat a₂ a₁) =
        ((D ^ 2)⁻¹ : ℂ) * (((T j k : ℝ) : ℂ) * (s j * E.mat).trace * s k b₁ b₂) := by
      intro j k
      rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => by ring
    have h2sum :
        (∑ a₁ : Fin (d + 2), ∑ a₂ : Fin (d + 2), ∑ j : Fin 3, ∑ k : Fin 3,
          ((D ^ 2)⁻¹ : ℂ) * (((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b₁ b₂)) * E.mat a₂ a₁) =
        ∑ j : Fin 3, ∑ k : Fin 3,
          ((D ^ 2)⁻¹ : ℂ) * (((T j k : ℝ) : ℂ) * (s j * E.mat).trace * s k b₁ b₂) := by
      have hswap1 : ∀ f : Fin (d + 2) → Fin (d + 2) → Fin 3 → ℂ,
          (∑ a₁, ∑ a₂, ∑ j, f a₁ a₂ j) = ∑ j, ∑ a₁, ∑ a₂, f a₁ a₂ j := by
        intro f
        trans ∑ a₁, ∑ j, ∑ a₂, f a₁ a₂ j
        · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hswap1]
      exact Finset.sum_congr rfl fun k _ => h2 j k
    have hD2 : (((D ^ 2)⁻¹ : ℝ) : ℂ) = (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) := by
      simp [D]
    rw [hD2]
    change (∑ a₁, ∑ a₂, (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) * ((1 : Matrix _ _ ℂ) a₁ a₂ * (1 : Matrix _ _ ℂ) b₁ b₂) * E.mat a₂ a₁) +
        (∑ a₁, ∑ a₂, ∑ j : Fin 3, ∑ k : Fin 3,
          (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) * (((T j k : ℝ) : ℂ) * (s j a₁ a₂ * s k b₁ b₂)) * E.mat a₂ a₁) = _
    simp only [D] at h1 h2sum
    rw [h1, h2sum]
  -- Compute Tr(s j * rotWeakEffect d x V i) for i = 0, 1, and i ≥ 2!
  have htr_sj : ∀ (j : Fin 3) (i : Fin (d + 2)),
      (s j * (rotWeakEffect d x V i).mat).trace =
        if i = 0 then ((-(Real.tanh x * z j) : ℝ) : ℂ)
        else if i = 1 then (((Real.tanh x * z j) : ℝ) : ℂ)
        else 0 := by
    intro j i
    change (s j * (V.val * (embWeakOp d x i * embWeakOp d x i) * V.valᴴ)).trace = _
    rw [← Matrix.mul_assoc (s j), Matrix.trace_mul_cycle, Matrix.mul_assoc V.valᴴ]
    have hconj := su2Embed_eq25_conjugation d t y₁ y₂ y₃ hnorm
    have hP01_tr : ∀ a₁ a₂ a₃ : ℂ,
        ((a₁ • embSigma1 d + a₂ • embSigma2 d + a₃ • embSigma3 d) * embProj01 d).trace = 0 := by
      intro a₁ a₂ a₃
      obtain ⟨_, _, _, _, _, p1R, _, p2R, _, p3R, _, _, _, _, _, _⟩ := embProj01_mul_sigmas d
      simp [Matrix.add_mul, p1R, p2R, p3R, htr_all]
    have hS3_tr : ∀ a₁ a₂ a₃ : ℂ,
        ((a₁ • embSigma1 d + a₂ • embSigma2 d + a₃ • embSigma3 d) * embSigma3 d).trace = 2 * a₃ := by
      intro a₁ a₂ a₃
      simp [Matrix.add_mul, htr_all]; ring
    have hComp_tr : ∀ (a₁ a₂ a₃ : ℂ) (k : Fin (d + 2)), k ≠ 0 → k ≠ 1 →
        ((a₁ • embSigma1 d + a₂ • embSigma2 d + a₃ • embSigma3 d) * compProj d k).trace = 0 := by
      intro a₁ a₂ a₃ k hk0 hk1
      have h0k : (0 : Fin (d + 2)) ≠ k := Ne.symm hk0
      have h1k : (1 : Fin (d + 2)) ≠ k := Ne.symm hk1
      have h1 : embSigma1 d * compProj d k = 0 := by
        unfold embSigma1 compProj; simp [Matrix.add_mul, h0k, h1k]
      have h2 : embSigma2 d * compProj d k = 0 := by
        unfold embSigma2 compProj; simp [Matrix.add_mul, h0k, h1k]
      have h3 : embSigma3 d * compProj d k = 0 := by
        unfold embSigma3 compProj; simp [Matrix.add_mul, h0k, h1k]
      simp [Matrix.add_mul, h1, h2, h3]
    have hcoeff_j : ∃ a₁ a₂ : ℂ,
        V.valᴴ * s j * V.val = a₁ • embSigma1 d + a₂ • embSigma2 d + (z j : ℂ) • embSigma3 d := by
      fin_cases j
      · refine ⟨((t ^ 2 + y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 : ℝ) : ℂ),
          ((2 * (y₁ * y₂ + t * y₃) : ℝ) : ℂ), ?_⟩
        exact hconj.1
      · refine ⟨((2 * (y₁ * y₂ - t * y₃) : ℝ) : ℂ),
          ((t ^ 2 + y₂ ^ 2 - y₁ ^ 2 - y₃ ^ 2 : ℝ) : ℂ), ?_⟩
        convert hconj.2.1 using 1; abel
      · refine ⟨((2 * (y₁ * y₃ + t * y₂) : ℝ) : ℂ),
          ((2 * (y₂ * y₃ - t * y₁) : ℝ) : ℂ), ?_⟩
        convert hconj.2.2.1 using 1; abel
    obtain ⟨a₁, a₂, hV⟩ := hcoeff_j
    rw [← Matrix.mul_assoc V.valᴴ, ← Matrix.mul_assoc (V.valᴴ * s j), hV]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      rw [(embWeakOp_sq_eq d x).1, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hP01_tr, hS3_tr]
      simp only [smul_eq_mul, mul_zero, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [hi0, ↓reduceIte]
        rw [(embWeakOp_sq_eq d x).2.1, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP01_tr, hS3_tr]
        simp only [smul_eq_mul, mul_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat]
        ring
      · simp only [hi0, hi1, ↓reduceIte]
        rw [(embWeakOp_sq_eq d x).2.2 i hi0 hi1, hComp_tr _ _ _ i hi0 hi1]
  -- Extract postState matrices for i = 0, i = 1, and i ≥ 2
  have hpost_m : ∀ i : Fin (d + 2),
      (postState ρ.SWAP (rotWeakPOVM d x V) i).m =
        ((D : ℝ) : ℂ) • unnormPostMat ρ.SWAP (rotWeakEffect d x V i) := by
    intro i
    have hne : (povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ) ≠ 0 := by
      rw [hprob i]; exact inv_ne_zero hD.ne'
    unfold postState
    split_ifs with h0
    · exact absurd h0 hne
    · change ((povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ)⁻¹ : ℝ) •
        unnormPostMat ρ.SWAP (rotWeakEffect d x V i) = _
      rw [hprob i, inv_inv]
      ext a b
      simp [Complex.real_smul]
  have hD_cancel : (((D : ℝ) : ℂ) * (((D ^ 2)⁻¹ : ℝ) : ℂ)) = ((D⁻¹ : ℝ) : ℂ) := by
    have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    simp only [Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [hDc]
  have h01 := fin_zero_ne_one d
  have hpost0 : (postState ρ.SWAP (rotWeakPOVM d x V) 0).m =
      ((D⁻¹ : ℝ) : ℂ) •
        (1 + ((-(Real.tanh x * w 0) : ℝ) : ℂ) • embSigma1 d +
          ((-(Real.tanh x * w 1) : ℝ) : ℂ) • embSigma2 d +
          ((-(Real.tanh x * w 2) : ℝ) : ℂ) • embSigma3 d) := by
    rw [hpost_m 0, hunnorm (rotWeakEffect d x V 0), htrE 0, smul_smul, hD_cancel]
    congr 1
    rw [one_smul, Finset.sum_comm]
    have hsumk : (∑ k : Fin 3, ∑ j : Fin 3,
        (((T j k : ℝ) : ℂ) * (s j * (rotWeakEffect d x V 0).mat).trace) • s k) =
      ((-(Real.tanh x * w 0) : ℝ) : ℂ) • embSigma1 d +
        ((-(Real.tanh x * w 1) : ℝ) : ℂ) • embSigma2 d +
        ((-(Real.tanh x * w 2) : ℝ) : ℂ) • embSigma3 d := by
      rw [Fin.sum_univ_three]
      have hterm : ∀ k : Fin 3,
          (∑ j : Fin 3, (((T j k : ℝ) : ℂ) * (s j * (rotWeakEffect d x V 0).mat).trace) • s k) =
          ((-(Real.tanh x * w k) : ℝ) : ℂ) • s k := by
        intro k
        rw [← Finset.sum_smul]
        congr 1
        simp only [htr_sj, ↓reduceIte]
        simp only [w, Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hterm 0, hterm 1, hterm 2]
    rw [hsumk]; abel
  have hpost1 : (postState ρ.SWAP (rotWeakPOVM d x V) 1).m =
      ((D⁻¹ : ℝ) : ℂ) •
        (1 + ((Real.tanh x * w 0 : ℝ) : ℂ) • embSigma1 d +
          ((Real.tanh x * w 1 : ℝ) : ℂ) • embSigma2 d +
          ((Real.tanh x * w 2 : ℝ) : ℂ) • embSigma3 d) := by
    rw [hpost_m 1, hunnorm (rotWeakEffect d x V 1), htrE 1, smul_smul, hD_cancel]
    congr 1
    rw [one_smul, Finset.sum_comm]
    have hsumk : (∑ k : Fin 3, ∑ j : Fin 3,
        (((T j k : ℝ) : ℂ) * (s j * (rotWeakEffect d x V 1).mat).trace) • s k) =
      ((Real.tanh x * w 0 : ℝ) : ℂ) • embSigma1 d +
        ((Real.tanh x * w 1 : ℝ) : ℂ) • embSigma2 d +
        ((Real.tanh x * w 2 : ℝ) : ℂ) • embSigma3 d := by
      rw [Fin.sum_univ_three]
      have hterm : ∀ k : Fin 3,
          (∑ j : Fin 3, (((T j k : ℝ) : ℂ) * (s j * (rotWeakEffect d x V 1).mat).trace) • s k) =
          ((Real.tanh x * w k : ℝ) : ℂ) • s k := by
        intro k
        rw [← Finset.sum_smul]
        congr 1
        simp only [htr_sj, h01.symm, ↓reduceIte]
        simp only [w, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hterm 0, hterm 1, hterm 2]
    rw [hsumk]; abel
  have hpost_other : ∀ i : Fin (d + 2), i ≠ 0 → i ≠ 1 →
      postState ρ.SWAP (rotWeakPOVM d x V) i = MState.uniform := by
    intro i hi0 hi1
    apply MState.ext_m
    rw [hpost_m i, hunnorm (rotWeakEffect d x V i), htrE i, smul_smul, hD_cancel]
    have hzero : (∑ j : Fin 3, ∑ k : Fin 3,
        (((T j k : ℝ) : ℂ) * (s j * (rotWeakEffect d x V i).mat).trace) • s k) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [htr_sj j i]; simp [hi0, hi1]
    rw [hzero, add_zero, one_smul, hunif_m]
  -- Compute entropies in bits of MState.uniform and postStates!
  have hS_unif : S_bit (MState.uniform : MState (Fin (d + 2))) = Real.logb 2 D := by
    have h0 := blockState_S_bit d (MState.uniform : MState (Fin (d + 2))) 0 0 0 (by norm_num) (by
      rw [hunif_m]; simp [D])
    simpa [paperH_zero, D] using h0
  have hv1_le : (Real.tanh x * w 0) ^ 2 + (Real.tanh x * w 1) ^ 2 + (Real.tanh x * w 2) ^ 2 ≤ 1 :=
    blockState_bloch_norm_sq_le_one d (postState ρ.SWAP (rotWeakPOVM d x V) 1)
      (Real.tanh x * w 0) (Real.tanh x * w 1) (Real.tanh x * w 2) hpost1
  have hv0_le : (-(Real.tanh x * w 0)) ^ 2 + (-(Real.tanh x * w 1)) ^ 2 + (-(Real.tanh x * w 2)) ^ 2 ≤ 1 := by
    simpa only [neg_sq] using hv1_le
  have hnorm_eq :
      Real.sqrt ((Real.tanh x * w 0) ^ 2 + (Real.tanh x * w 1) ^ 2 + (Real.tanh x * w 2) ^ 2) =
        |Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    have hfac : (Real.tanh x * w 0) ^ 2 + (Real.tanh x * w 1) ^ 2 + (Real.tanh x * w 2) ^ 2 =
        (Real.tanh x) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hS0 : S_bit (postState ρ.SWAP (rotWeakPOVM d x V) 0) =
      Real.logb 2 D - (1 / D) * paperH (|Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := by
    have h0 := blockState_S_bit d (postState ρ.SWAP (rotWeakPOVM d x V) 0)
      (-(Real.tanh x * w 0)) (-(Real.tanh x * w 1)) (-(Real.tanh x * w 2)) hv0_le hpost0
    simpa only [neg_sq, hnorm_eq, D] using h0
  have hS1 : S_bit (postState ρ.SWAP (rotWeakPOVM d x V) 1) =
      Real.logb 2 D - (1 / D) * paperH (|Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := by
    have h1 := blockState_S_bit d (postState ρ.SWAP (rotWeakPOVM d x V) 1)
      (Real.tanh x * w 0) (Real.tanh x * w 1) (Real.tanh x * w 2) hv1_le hpost1
    simpa only [hnorm_eq, D] using h1
  -- Assemble I_bit (qcState ρ.SWAP (rotWeakPOVM d x V)) via qMutualInfo_qcState_eq_povmHolevo!
  unfold I_bit
  rw [qMutualInfo_qcState_eq_povmHolevo, povmHolevo, sub_div, Finset.sum_div]
  have hterm_div : ∀ i : Fin (d + 2),
      (povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ) *
          Sᵥₙ (postState ρ.SWAP (rotWeakPOVM d x V) i) / Real.log 2 =
        D⁻¹ * S_bit (postState ρ.SWAP (rotWeakPOVM d x V) i) := by
    intro i; rw [hprob i, S_bit, mul_div_assoc]
  have hsum_eq :
      (∑ i : Fin (d + 2),
        (povmOutcomeProb ρ.SWAP (rotWeakPOVM d x V) i : ℝ) *
          Sᵥₙ (postState ρ.SWAP (rotWeakPOVM d x V) i) / Real.log 2) =
      ∑ i : Fin (d + 2), D⁻¹ * S_bit (postState ρ.SWAP (rotWeakPOVM d x V) i) :=
    Finset.sum_congr rfl fun i _ => hterm_div i
  rw [hsum_eq]
  have hmargS : Sᵥₙ ρ.SWAP.traceRight / Real.log 2 = Real.logb 2 D := by
    rw [hmargR]; exact hS_unif
  rw [hmargS]
  rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (Fin (d + 2)))), add_comm]
  have hsum_pair :
      ∑ i ∈ ({0, 1} : Finset (Fin (d + 2))),
        D⁻¹ * S_bit (postState ρ.SWAP (rotWeakPOVM d x V) i) =
      D⁻¹ * (2 * Real.logb 2 D - (2 / D) * paperH (|Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))) := by
    rw [Finset.sum_pair h01, hS0, hS1]; ring
  have hsum_rest :
      ∑ i ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1},
        D⁻¹ * S_bit (postState ρ.SWAP (rotWeakPOVM d x V) i) =
      (d : ℝ) * (D⁻¹ * Real.logb 2 D) := by
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin (d + 2))) \ {0, 1},
        D⁻¹ * S_bit (postState ρ.SWAP (rotWeakPOVM d x V) i) = D⁻¹ * Real.logb 2 D := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hpost_other i hi.2.1 hi.2.2, hS_unif]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair h01, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hsum_pair, hsum_rest]
  change Real.logb 2 D -
      (D⁻¹ * (2 * Real.logb 2 D -
        2 / D * paperH (|Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))) +
        ↑d * (D⁻¹ * Real.logb 2 D)) =
      2 / D ^ 2 * paperH (|Real.tanh x| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
  dsimp only [D]
  field_simp [hD.ne']
  ring

end

end QatlibQuantumInformation.Papers.SuperDiscord23
