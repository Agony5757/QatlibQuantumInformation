module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QatlibQuantumInformation.Papers.SkewInfoUR24.MixedUncertaintyEqualities

@[expose] public section

/-!
# State-Independent Skew-Information Uncertainty Bounds and Counterexample

Formalization of Sections III.B–D (Theorems 5–6, Corollary 2, Eqs. (26), (28), (33)–(34), (39),
(46)–(48), (73), and Appendix D boundary analysis) of:
Sahil, *State-dependent and state-independent uncertainty relations for skew information and
standard deviation*, arXiv:2402.03159v3 (2024).

## Main results
* `wySkewInfo_bipartite_hermitian_eq` & `sum_wySkewInfo_bipartite_eq` (Eqs. (26), (28), (35)):
  realization of `∑ k, I_ρ(A_k)` as the expectation value `⟨Φ_ρ | H_tot | Φ_ρ⟩` on `H ⊗ H`.
* `state_independent_wy_ground_bound` & `state_independent_wy_excited_bound` (Theorem 5,
  Eqs. (33)–(34)): ground-state bound `≥ ε₀` and first-excited-state bound
  `≥ ε₁ (1 - (Tr √ρ)² / d)` under the exact spectral gap condition orthogonal to `|Φ_max⟩`.
* `state_independent_pure_variance_bound` (Corollary 2, Eq. (39)): state-independent variance sum
  lower bound on pure states.
* `state_independent_channel_coherence_bounds` (Theorem 6, Eqs. (47)–(48)): state-independent
  coherence uncertainty relations for a collection of quantum channels.
* `appendix_d_no_common_eigenstate_counterexample`: machine-checked 4D counterexample showing
  that "no common eigenstate" in Appendix D / Theorem 5 fails to ensure a one-dimensional kernel
  for `H_tot`.
* `qubit_spin_variance_sum_eq` (Eq. (73)): exact qubit spin-1/2 variance sum `1 - (1/2) Tr(ρ²)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.SkewInfoUR24

open scoped BigOperators ComplexOrder Matrix Kronecker

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Bipartite Hermitian difference operator `H_A = (1/√2) (A ⊗ I - I ⊗ Aᵀ)` on `d × d` (Sec. III.B). -/
def bipDiffOp (A : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (A ⊗ₖ (1 : Matrix d d ℂ) - (1 : Matrix d d ℂ) ⊗ₖ A.transpose)

/-- Total bipartite operator `H_tot = ∑ k, (H_{A_k,1}² + H_{A_k,2}²)` for a family `{A_k}`
(Eq. (28)). -/
def bipTotalOp {ι : Type*} (s : Finset ι) (A : ι → Matrix d d ℂ) :
    Matrix (d × d) (d × d) ℂ :=
  ∑ k ∈ s, (bipDiffOp (hermPart (A k)) * bipDiffOp (hermPart (A k)) +
    bipDiffOp (imagPart (A k)) * bipDiffOp (imagPart (A k)))

/-- Vectorized purification `|Φ_ρ⟩ ∈ ℂ^{d × d}` with entries `(Φ_ρ)(i, j) = (√ρ)_{i j}`
(Sec. III.B, `s = 1/2`). -/
def sqrtPurifVec (ρ : MState d) : d × d → ℂ :=
  fun p => ρ.M.sqrt.mat p.1 p.2

/-- Maximally entangled unit vector `|Φ_max⟩ ∈ ℂ^{d × d}` with entries
`(Φ_max)(i, j) = δ_{i j} / √d`. -/
def maxEntVec (d : Type) [Fintype d] [DecidableEq d] : d × d → ℂ :=
  fun p => if p.1 = p.2 then ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) else 0

/-- Quantum channel Wigner–Yanase skew information `I_ρ(E) = ∑_i I_ρ(K_i)` for a Kraus
representation `{K_i}` (Sec. III.C, Eq. (46)). -/
def channelSkewInfo {κ : Type*} (s : Finset κ) (ρ : MState d) (K : κ → Matrix d d ℂ) : ℝ :=
  ∑ i ∈ s, wySkewInfo ρ (K i)

/-- Action of `bipDiffOp A` on the vectorized purification `|Φ_ρ⟩`:
`(H_A |Φ_ρ⟩)(i, j) = (1/√2) (A √ρ - √ρ A)_{i j}`. -/
theorem bipDiffOp_mulVec_sqrtPurifVec (ρ : MState d) (A : Matrix d d ℂ) (i j : d) :
    (bipDiffOp A *ᵥ sqrtPurifVec ρ) (i, j) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * ρ.M.sqrt.mat - ρ.M.sqrt.mat * A) i j := by
  simp only [bipDiffOp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    sqrtPurifVec]
  have hinner : ∀ k : d,
      ∑ l : d, (A i k * (if j = l then (1 : ℂ) else 0) - (if i = k then (1 : ℂ) else 0) * A l j) *
          ρ.M.sqrt.mat k l =
        A i k * ρ.M.sqrt.mat k j - (if i = k then (1 : ℂ) else 0) * ∑ l : d, A l j * ρ.M.sqrt.mat k l := by
    intro k
    simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · split_ifs
      · simp
      · simp
  simp_rw [hinner, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [Fintype d] in
private lemma bipDiffOp_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (bipDiffOp A).IsHermitian := by
  unfold bipDiffOp Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
    Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hA.eq]
  have hAT : A.transposeᴴ = A.transpose := by
    ext i j
    have hji := congrFun (congrFun hA.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hji
  rw [hAT]

/-- Eq. (26) (`s = 1/2`): for Hermitian `A`, the Wigner–Yanase skew information equals the
expectation value `⟨Φ_ρ | H_A² | Φ_ρ⟩` of the bipartite operator `H_A²`. -/
theorem wySkewInfo_bipartite_hermitian_eq (ρ : MState d) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    wySkewInfo ρ A =
      (dotProduct (star (sqrtPurifVec ρ))
        ((bipDiffOp A * bipDiffOp A) *ᵥ sqrtPurifVec ρ)).re := by
  have hHA := bipDiffOp_isHermitian hA
  have hquad :
      dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp A * bipDiffOp A) *ᵥ sqrtPurifVec ρ) =
        dotProduct (star (bipDiffOp A *ᵥ sqrtPurifVec ρ)) (bipDiffOp A *ᵥ sqrtPurifVec ρ) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    calc ∑ p : d × d, star (sqrtPurifVec ρ p) * ∑ q : d × d, bipDiffOp A p q *
            (∑ r : d × d, bipDiffOp A q r * sqrtPurifVec ρ r)
        = ∑ p : d × d, ∑ q : d × d,
            (star (sqrtPurifVec ρ p) * bipDiffOp A p q) *
              (∑ r : d × d, bipDiffOp A q r * sqrtPurifVec ρ r) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : d × d, (∑ p : d × d, star (sqrtPurifVec ρ p) * bipDiffOp A p q) *
            (∑ r : d × d, bipDiffOp A q r * sqrtPurifVec ρ r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
      _ = ∑ q : d × d, star (∑ p : d × d, bipDiffOp A q p * sqrtPurifVec ρ p) *
            (∑ r : d × d, bipDiffOp A q r * sqrtPurifVec ρ r) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          rw [star_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hpq : star (bipDiffOp A q p) = bipDiffOp A p q := by
            have := congrFun (congrFun hHA.eq p) q
            simpa [Matrix.conjTranspose_apply] using this
          rw [star_mul', hpq, mul_comm]
  rw [hquad]
  have hsum :
      (dotProduct (star (bipDiffOp A *ᵥ sqrtPurifVec ρ)) (bipDiffOp A *ᵥ sqrtPurifVec ρ)).re =
        (1 / 2 : ℝ) * (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
    have hterm : ∀ i j : d,
        (star ((bipDiffOp A *ᵥ sqrtPurifVec ρ) (i, j)) *
          (bipDiffOp A *ᵥ sqrtPurifVec ρ) (i, j)).re =
          (1 / 2 : ℝ) * ‖(matComm ρ.M.sqrt.mat A) i j‖ ^ 2 := by
      intro i j
      rw [bipDiffOp_mulVec_sqrtPurifVec]
      have hneg : (A * ρ.M.sqrt.mat - ρ.M.sqrt.mat * A) i j = -matComm ρ.M.sqrt.mat A i j := by
        simp [matComm]
      rw [hneg]
      have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        rw [hhalf]
        norm_num
      have hmul :
          star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-matComm ρ.M.sqrt.mat A i j)) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-matComm ρ.M.sqrt.mat A i j)) =
            (((1 / 2 : ℝ) * ‖matComm ρ.M.sqrt.mat A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (matComm ρ.M.sqrt.mat A i j) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * -matComm ρ.M.sqrt.mat A i j)
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (matComm ρ.M.sqrt.mat A i j * (starRingEnd ℂ) (matComm ρ.M.sqrt.mat A i j)) := by
              ring
          _ = (1 / 2 : ℂ) * ((‖matComm ρ.M.sqrt.mat A i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [hsq2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          _ = (((1 / 2 : ℝ) * ‖matComm ρ.M.sqrt.mat A i j‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
      rw [hmul, Complex.ofReal_re]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have htr :
        (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re =
          ∑ i : d, ∑ j : d, ‖(matComm ρ.M.sqrt.mat A) i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
  rw [hsum]
  rfl

/-- Eq. (28) / Eq. (35): for any finite family `{A_k}` of arbitrary operators,
`∑ k, I_ρ(A_k) = ⟨Φ_ρ | H_tot | Φ_ρ⟩`. -/
theorem sum_wySkewInfo_bipartite_eq {ι : Type*} (s : Finset ι) (ρ : MState d)
    (A : ι → Matrix d d ℂ) :
    ∑ k ∈ s, wySkewInfo ρ (A k) =
      (dotProduct (star (sqrtPurifVec ρ)) (bipTotalOp s A *ᵥ sqrtPurifVec ρ)).re := by
  have hsum :
      bipTotalOp s A *ᵥ sqrtPurifVec ρ =
        ∑ k ∈ s, ((bipDiffOp (hermPart (A k)) * bipDiffOp (hermPart (A k))) *ᵥ sqrtPurifVec ρ +
          (bipDiffOp (imagPart (A k)) * bipDiffOp (imagPart (A k))) *ᵥ sqrtPurifVec ρ) := by
    unfold bipTotalOp
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.add_apply,
      Matrix.add_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm]
  rw [hsum, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wySkewInfo_hermitian_decomp ρ (A k), dotProduct_add, Complex.add_re]
  rcases herm_imag_decomp (A k) with ⟨h1, h2, _⟩
  rw [wySkewInfo_bipartite_hermitian_eq ρ h1, wySkewInfo_bipartite_hermitian_eq ρ h2]

/-- The vectorized purification `|Φ_ρ⟩` has unit norm: `⟨Φ_ρ | Φ_ρ⟩ = 1`. -/
theorem sqrtPurifVec_norm_sq (ρ : MState d) :
    dotProduct (star (sqrtPurifVec ρ)) (sqrtPurifVec ρ) = 1 := by
  have hSsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  have hSH : ρ.M.sqrt.matᴴ = ρ.M.sqrt.mat := ρ.M.sqrt.2
  calc dotProduct (star (sqrtPurifVec ρ)) (sqrtPurifVec ρ)
      = (ρ.M.sqrt.matᴴ * ρ.M.sqrt.mat).trace := by
        simp only [dotProduct, Pi.star_apply, sqrtPurifVec, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
    _ = 1 := by rw [hSH, hSsq, ρ.tr']

/-- `H_A |Φ_max⟩ = 0` for every operator `A`, so `|Φ_max⟩` always lies in `ker(H_tot)`. -/
theorem bipDiffOp_mulVec_maxEntVec (A : Matrix d d ℂ) :
    bipDiffOp A *ᵥ maxEntVec d = 0 := by
  ext ⟨i, j⟩
  simp only [bipDiffOp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hzero :
      ((A ⊗ₖ (1 : Matrix d d ℂ) - (1 : Matrix d d ℂ) ⊗ₖ A.transpose) *ᵥ maxEntVec d) (i, j) = 0 := by
    simp only [Matrix.mulVec, dotProduct, maxEntVec, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
    have h1 : ∀ a : d,
        ∑ b : d, (A i a * (if j = b then (1 : ℂ) else 0) -
            (if i = a then (1 : ℂ) else 0) * A b j) *
          (if a = b then ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) else 0) =
        (A i a * (if j = a then (1 : ℂ) else 0) - (if i = a then (1 : ℂ) else 0) * A a j) *
          ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [h1, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have hs1 : ∑ a : d, A i a * (if j = a then (1 : ℂ) else 0) = A i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [Ne.symm haj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hs2 : ∑ a : d, (if i = a then (1 : ℂ) else 0) * A a j = A i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [Ne.symm hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hs1, hs2, sub_self, zero_mul]
  rw [hzero, mul_zero]

/-- Overlap `⟨Φ_max | Φ_ρ⟩ = Tr(√ρ) / √d` (Appendix D). -/
theorem inner_maxEntVec_sqrtPurifVec (ρ : MState d) :
    dotProduct (star (maxEntVec d)) (sqrtPurifVec ρ) =
      (((ρ.M.sqrt.mat.trace).re / Real.sqrt (Fintype.card d) : ℝ) : ℂ) := by
  have htr_real : ρ.M.sqrt.mat.trace = ((ρ.M.sqrt.mat.trace.re : ℝ) : ℂ) := by
    have hconj : star ρ.M.sqrt.mat.trace = ρ.M.sqrt.mat.trace := by
      rw [← Matrix.trace_conjTranspose]
      exact congrArg Matrix.trace ρ.M.sqrt.2
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him
      simp
      linarith
  simp only [dotProduct, Pi.star_apply, maxEntVec, sqrtPurifVec, Fintype.sum_prod_type]
  have hrow : ∀ i : d,
      ∑ j : d, star (if i = j then ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) else 0) *
          ρ.M.sqrt.mat i j =
        ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) * ρ.M.sqrt.mat i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, ← Finset.mul_sum]
  change ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) * ρ.M.sqrt.mat.trace = _
  conv_lhs => rw [htr_real]
  rw [← Complex.ofReal_mul]
  congr 1
  ring

/-- Theorem 5, Eq. (33): state-independent lower bound `∑ k, I_ρ(A_k) ≥ ε₀` where `ε₀` is any
lower bound on the Rayleigh quotient of `H_tot` (in particular its ground-state eigenvalue). -/
theorem state_independent_wy_ground_bound {ι : Type*} (s : Finset ι) (ρ : MState d)
    (A : ι → Matrix d d ℂ) {ε₀ : ℝ}
    (hε₀ : ∀ v : d × d → ℂ,
      ε₀ * (dotProduct (star v) v).re ≤ (dotProduct (star v) (bipTotalOp s A *ᵥ v)).re) :
    ε₀ ≤ ∑ k ∈ s, wySkewInfo ρ (A k) := by
  rw [sum_wySkewInfo_bipartite_eq]
  have h := hε₀ (sqrtPurifVec ρ)
  rw [sqrtPurifVec_norm_sq, Complex.one_re, mul_one] at h
  exact h

/-- Theorem 5, Eq. (34) (under the exact sharp spectral gap condition orthogonal to `|Φ_max⟩`):
whenever `⟨v | H_tot | v⟩ ≥ ε₁ ‖v‖²` for all `v ⊥ |Φ_max⟩`,
`∑ k, I_ρ(A_k) ≥ ε₁ (1 - (Tr √ρ)² / d)`. -/
theorem state_independent_wy_excited_bound {ι : Type*} (s : Finset ι) (ρ : MState d)
    (A : ι → Matrix d d ℂ) {ε₁ : ℝ}
    (hε₁ : ∀ v : d × d → ℂ, dotProduct (star (maxEntVec d)) v = 0 →
      ε₁ * (dotProduct (star v) v).re ≤ (dotProduct (star v) (bipTotalOp s A *ᵥ v)).re) :
    ε₁ * (1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / (Fintype.card d : ℝ)) ≤
      ∑ k ∈ s, wySkewInfo ρ (A k) := by
  have hd_pos : 0 < (Fintype.card d : ℝ) := by
    have : Nonempty d := ρ.nonempty
    exact_mod_cast Fintype.card_pos (α := d)
  set c : ℝ := (ρ.M.sqrt.mat.trace).re / Real.sqrt (Fintype.card d)
  set v : d × d → ℂ := sqrtPurifVec ρ - (c : ℂ) • maxEntVec d
  have hmax_norm : dotProduct (star (maxEntVec d)) (maxEntVec d) = 1 := by
    simp only [dotProduct, Pi.star_apply, maxEntVec, Fintype.sum_prod_type]
    have hrow : ∀ i : d,
        ∑ j : d, star (if i = j then ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) else 0) *
            (if i = j then ((1 / Real.sqrt (Fintype.card d) : ℝ) : ℂ) else 0) =
          (((1 / (Fintype.card d : ℝ)) : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul]
    have hmul : (Fintype.card d : ℝ) * (1 / (Fintype.card d : ℝ)) = 1 :=
      mul_one_div_cancel (ne_of_gt hd_pos)
    rw [hmul, Complex.ofReal_one]
  have hv_orth : dotProduct (star (maxEntVec d)) v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, inner_maxEntVec_sqrtPurifVec,
      hmax_norm, mul_one]
    exact sub_self (c : ℂ)
  have hHmax : bipTotalOp s A *ᵥ maxEntVec d = 0 := by
    unfold bipTotalOp
    have hterm : ∀ k ∈ s,
        (bipDiffOp (hermPart (A k)) * bipDiffOp (hermPart (A k)) +
          bipDiffOp (imagPart (A k)) * bipDiffOp (imagPart (A k))) *ᵥ maxEntVec d = 0 := by
      intro k _
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        bipDiffOp_mulVec_maxEntVec, bipDiffOp_mulVec_maxEntVec, Matrix.mulVec_zero,
        Matrix.mulVec_zero, add_zero]
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact congrFun (hterm k hk) p
  have hHtot_H : (bipTotalOp s A).IsHermitian := by
    unfold bipTotalOp Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases herm_imag_decomp (A k) with ⟨h1, h2, _⟩
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (bipDiffOp_isHermitian h1).eq, (bipDiffOp_isHermitian h2).eq]
  have hHv : bipTotalOp s A *ᵥ v = bipTotalOp s A *ᵥ sqrtPurifVec ρ := by
    simp [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hHmax]
  have hquad_eq :
      dotProduct (star v) (bipTotalOp s A *ᵥ v) =
        dotProduct (star (sqrtPurifVec ρ)) (bipTotalOp s A *ᵥ sqrtPurifVec ρ) := by
    rw [hHv]
    have hmax_left : dotProduct (star (maxEntVec d)) (bipTotalOp s A *ᵥ sqrtPurifVec ρ) = 0 := by
      have hsym :
          dotProduct (star (maxEntVec d)) (bipTotalOp s A *ᵥ sqrtPurifVec ρ) =
            star (dotProduct (star (sqrtPurifVec ρ)) (bipTotalOp s A *ᵥ maxEntVec d)) := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul', star_star]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        have hqp : star (bipTotalOp s A q p) = bipTotalOp s A p q := by
          have := congrFun (congrFun hHtot_H.eq p) q
          simpa [Matrix.conjTranspose_apply] using this
        rw [hqp]; ring
      rw [hsym, hHmax]
      simp
    simp only [v, star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      hmax_left, mul_zero, sub_zero]
  have hv_norm :
      (dotProduct (star v) v).re = 1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / (Fintype.card d : ℝ) := by
    have hinner_sym :
        dotProduct (star (sqrtPurifVec ρ)) (maxEntVec d) = (c : ℂ) := by
      have hconj :
          dotProduct (star (sqrtPurifVec ρ)) (maxEntVec d) =
            star (dotProduct (star (maxEntVec d)) (sqrtPurifVec ρ)) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hconj, inner_maxEntVec_sqrtPurifVec]
      simp [c]
    have hexp : dotProduct (star v) v = 1 - ((c ^ 2 : ℝ) : ℂ) := by
      simp only [v, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        sqrtPurifVec_norm_sq, inner_maxEntVec_sqrtPurifVec, hinner_sym, hmax_norm]
      push_cast [c]
      ring
    rw [hexp, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    have hc2 : c ^ 2 = ((ρ.M.sqrt.mat.trace).re) ^ 2 / (Fintype.card d : ℝ) := by
      simp only [c, div_pow, Real.sq_sqrt hd_pos.le]
    rw [hc2]
  rw [sum_wySkewInfo_bipartite_eq, ← hquad_eq, ← hv_norm]
  exact hε₁ v hv_orth

/-- Corollary 2, Eq. (39): for a pure state `|ψ⟩`, the sum of variances of arbitrary operators
`{A_k}` satisfies `∑ k, V_{|ψ⟩⟨ψ|}(A_k) ≥ ε₀`. -/
theorem state_independent_pure_variance_bound {ι : Type*} (s : Finset ι) (ψ : Ket d)
    (A : ι → Matrix d d ℂ) {ε₀ : ℝ}
    (hε₀ : ∀ v : d × d → ℂ,
      ε₀ * (dotProduct (star v) v).re ≤ (dotProduct (star v) (bipTotalOp s A *ᵥ v)).re) :
    ε₀ ≤ ∑ k ∈ s, opVar (MState.pure ψ) (A k) := by
  have h := state_independent_wy_ground_bound s (MState.pure ψ) A hε₀
  simpa [wySkewInfo_pure_eq_opVar] using h

/-- Theorem 6, Eqs. (47)–(48): state-independent uncertainty relations for the sum of
Wigner–Yanase skew informations of a collection of quantum channels `{E_l}` with Kraus operators
`{K_{l,i}}`. -/
theorem state_independent_channel_coherence_bounds {ι κ : Type*}
    (sL : Finset ι) (sK : Finset κ) (ρ : MState d) (K : ι → κ → Matrix d d ℂ)
    {ε₀ ε₁ : ℝ}
    (hε₀ : ∀ v : d × d → ℂ,
      ε₀ * (dotProduct (star v) v).re ≤
        (dotProduct (star v) (bipTotalOp (sL ×ˢ sK) (fun p => K p.1 p.2) *ᵥ v)).re)
    (hε₁ : ∀ v : d × d → ℂ, dotProduct (star (maxEntVec d)) v = 0 →
      ε₁ * (dotProduct (star v) v).re ≤
        (dotProduct (star v) (bipTotalOp (sL ×ˢ sK) (fun p => K p.1 p.2) *ᵥ v)).re) :
    ε₀ ≤ ∑ l ∈ sL, channelSkewInfo sK ρ (K l) ∧
      ε₁ * (1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / (Fintype.card d : ℝ)) ≤
        ∑ l ∈ sL, channelSkewInfo sK ρ (K l) := by
  have hsum :
      ∑ l ∈ sL, channelSkewInfo sK ρ (K l) =
        ∑ p ∈ sL ×ˢ sK, wySkewInfo ρ (K p.1 p.2) := by
    unfold channelSkewInfo
    rw [Finset.sum_product]
  rw [hsum]
  exact ⟨state_independent_wy_ground_bound (sL ×ˢ sK) ρ (fun p => K p.1 p.2) hε₀,
    state_independent_wy_excited_bound (sL ×ˢ sK) ρ (fun p => K p.1 p.2) hε₁⟩

/-- Machine-checked counterexample to the Appendix D / Theorem 5 claim that "no common eigenstate"
suffices to make `|Φ_max⟩` the unique ground state of `H_tot`: on `ℂ⁴ = ℂ² ⊕ ℂ²`, the Hermitian
operators `A₁ = σ_x ⊕ σ_x` and `A₂ = σ_z ⊕ σ_z` share NO common eigenvector, yet for
`ρ = diag(1/2, 1/2, 0, 0)` we have `I_ρ(A₁) + I_ρ(A₂) = 0` while `1 - (Tr √ρ)² / 4 = 1/2 > 0`. -/
theorem appendix_d_no_common_eigenstate_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ) (ρ : MState (Fin 4)),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (∀ v : Fin 4 → ℂ, (∃ μ₁ μ₂ : ℂ, A₁ *ᵥ v = μ₁ • v ∧ A₂ *ᵥ v = μ₂ • v) → v = 0) ∧
      wySkewInfo ρ A₁ + wySkewInfo ρ A₂ = 0 ∧
      1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 4 = 1 / 2 := by
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, 1, 0, 0;
       1, 0, 0, 0;
       0, 0, 0, 1;
       0, 0, 1, 0]
  let A₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1,  0, 0,  0;
       0, -1, 0,  0;
       0,  0, 1,  0;
       0,  0, 0, -1]
  let dist : ProbDistribution (Fin 4) :=
    ProbDistribution.mk'
      (fun i => match i with
        | 0 => (1 / 2 : ℝ)
        | 1 => (1 / 2 : ℝ)
        | 2 => (0 : ℝ)
        | 3 => (0 : ℝ))
      (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num)
  let ρ : MState (Fin 4) := MState.ofClassical dist
  have hA₁ : A₁.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have hA₂ : A₂.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hno_eig : ∀ v : Fin 4 → ℂ, (∃ μ₁ μ₂ : ℂ, A₁ *ᵥ v = μ₁ • v ∧ A₂ *ᵥ v = μ₂ • v) → v = 0 := by
    rintro v ⟨μ₁, μ₂, h1, h2⟩
    have e10 := congrFun h1 0
    have e11 := congrFun h1 1
    have e12 := congrFun h1 2
    have e13 := congrFun h1 3
    have e20 := congrFun h2 0
    have e21 := congrFun h2 1
    have e22 := congrFun h2 2
    have e23 := congrFun h2 3
    simp only [A₁, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul, zero_mul, one_mul, neg_mul, zero_add, add_zero] at e10 e11 e12 e13 e20 e21 e22 e23
    have hv0 : v 0 = 0 := by
      by_cases h : μ₂ = 1
      · have hv1 : v 1 = 0 := by
          have : -v 1 = 1 * v 1 := by simpa [h] using e21
          linear_combination -this / 2
        have h0' : v 0 = μ₁ * v 1 := e11
        rw [hv1] at h0'; simpa using h0'
      · have : (1 - μ₂) * v 0 = 0 := by linear_combination e20
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h))
    have hv1 : v 1 = 0 := by
      have : v 1 = μ₁ * v 0 := e10
      rw [hv0] at this; simpa using this
    have hv2 : v 2 = 0 := by
      by_cases h : μ₂ = 1
      · have hv3 : v 3 = 0 := by
          have : -v 3 = 1 * v 3 := by simpa [h] using e23
          linear_combination -this / 2
        have h2' : v 2 = μ₁ * v 3 := e13
        rw [hv3] at h2'; simpa using h2'
      · have : (1 - μ₂) * v 2 = 0 := by linear_combination e22
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h))
    have hv3 : v 3 = 0 := by
      have : v 3 = μ₁ * v 2 := e12
      rw [hv2] at this; simpa using this
    ext i; fin_cases i <;> assumption
  have hS : ρ.M.sqrt = HermitianMat.diagonal ℂ (fun i => Real.sqrt (dist i : ℝ)) := by
    have hM : ρ.M = HermitianMat.diagonal ℂ (fun i => (dist i : ℝ)) := by
      apply HermitianMat.ext
      ext i j
      simp [ρ, MState.coe_ofClassical, HermitianMat.diagonal, Matrix.diagonal]
    rw [HermitianMat.sqrt, hM, HermitianMat.cfc_diagonal]
    rfl
  have hSmat : ∀ i j : Fin 4,
      ρ.M.sqrt.mat i j = if i = j then (if i.val < 2 then (Real.sqrt (1 / 2) : ℂ) else 0) else 0 := by
    intro i j
    rw [hS]
    change (Matrix.diagonal fun k : Fin 4 => (Real.sqrt (dist k : ℝ) : ℂ)) i j = _
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [Matrix.diagonal, dist, ProbDistribution.mk']
    · simp [Matrix.diagonal, hij]
  have hcomm1 : matComm ρ.M.sqrt.mat A₁ = 0 := by
    ext i j
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four,
      hSmat]
    fin_cases i <;> fin_cases j <;> simp [A₁]
  have hcomm2 : matComm ρ.M.sqrt.mat A₂ = 0 := by
    ext i j
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four,
      hSmat]
    fin_cases i <;> fin_cases j <;> simp [A₂]
  have hwy0 : wySkewInfo ρ A₁ + wySkewInfo ρ A₂ = 0 := by
    simp [wySkewInfo, hcomm1, hcomm2]
  have htr : 1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 4 = 1 / 2 := by
    have htr_eq : (ρ.M.sqrt.mat.trace).re = Real.sqrt 2 := by
      have h3 : ¬ ((3 : Fin 4) : ℕ) < 2 := by decide
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, hSmat, Complex.add_re]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Nat.ofNat_pos, ↓reduceIte,
        Nat.one_lt_ofNat, lt_self_iff_false, h3, Complex.ofReal_re, Complex.zero_re, add_zero]
      have hsq : Real.sqrt (1 / 2) + Real.sqrt (1 / 2) = Real.sqrt 2 := by
        have hpos : (0 : ℝ) ≤ Real.sqrt (1 / 2) + Real.sqrt (1 / 2) := by positivity
        have hsq2 : (Real.sqrt (1 / 2) + Real.sqrt (1 / 2)) ^ 2 = 2 := by
          have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
          nlinarith
        rw [← Real.sqrt_sq hpos, hsq2]
      exact hsq
    rw [htr_eq, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨A₁, A₂, ρ, hA₁, hA₂, hno_eig, hwy0, htr⟩

/-- Sec. III.D, Eq. (73): for a qubit density matrix `ρ` and the three spin-1/2 operators
`S_k = (1/2) σ_k` (`k = x, y, z`),
`V_ρ(S_x) + V_ρ(S_y) + V_ρ(S_z) = 1 - (1/2) Tr(ρ²)`. -/
theorem qubit_spin_variance_sum_eq (ρ : MState (Fin 2)) :
    let Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]
    let Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]
    let Sz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    opVar ρ Sx + opVar ρ Sy + opVar ρ Sz = 1 - (1 / 2 : ℝ) * ((ρ.m * ρ.m).trace).re := by
  intro Sx Sy Sz
  have hSx : Sx.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sx]
  have hSy : Sy.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sy]
  have hSz : Sz.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sz]
  rw [opVar_hermitian ρ hSx, opVar_hermitian ρ hSy, opVar_hermitian ρ hSz]
  have htr1 : ρ.m 0 0 + ρ.m 1 1 = 1 := by
    have := ρ.tr'
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
  have h00_re : (ρ.m 0 0).im = 0 := by
    have h := congrFun (congrFun ρ.Hermitian.eq 0) 0
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h11_re : (ρ.m 1 1).im = 0 := by
    have h := congrFun (congrFun ρ.Hermitian.eq 1) 1
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h10 : ρ.m 1 0 = star (ρ.m 0 1) := by
    have h := congrFun (congrFun ρ.Hermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hre_sum : (ρ.m 0 0).re + (ρ.m 1 1).re = 1 := by
    have := congrArg Complex.re htr1
    simpa using this
  have hSx2 : Sx * Sx = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sx, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSy2 : Sy * Sy = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sy, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hSz2 : Sz * Sz = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sz, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      X * X = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
        ((X * X * ρ.m).trace).re = 1 / 4 := by
    intro X hX
    rw [hX, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]
    norm_num
  rw [hq Sx hSx2, hq Sy hSy2, hq Sz hSz2]
  have hx : ((Sx * ρ.m).trace).re = (ρ.m 0 1).re := by
    simp [Sx, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have hy : ((Sy * ρ.m).trace).re = -(ρ.m 0 1).im := by
    simp [Sy, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hz : ((Sz * ρ.m).trace).re = ((ρ.m 0 0).re - (ρ.m 1 1).re) / 2 := by
    simp [Sz, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hpur :
      ((ρ.m * ρ.m).trace).re =
        (ρ.m 0 0).re ^ 2 + (ρ.m 1 1).re ^ 2 + 2 * ((ρ.m 0 1).re ^ 2 + (ρ.m 0 1).im ^ 2) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10, h00_re, h11_re,
      Complex.mul_re]
    ring
  rw [hx, hy, hz, hpur]
  nlinarith [hre_sum]

end QatlibQuantumInformation.Papers.SkewInfoUR24
