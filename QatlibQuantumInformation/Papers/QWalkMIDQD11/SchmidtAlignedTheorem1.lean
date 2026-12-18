module

public import QatlibQuantumInformation.Papers.QWalkMIDQD11.MeasurementDisturbance

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Repaired Theorem 1 for Schmidt-aligned and nondegenerate pure states

As shown in `DegenerateCounterexample`, the unaligned statement of Theorem 1 in
Rao–Srikanth–Chandrashekar–Banerjee (Phys. Rev. A 83, 064302 (2011),
arXiv:1012.5040v3) fails when the reduced density matrices have degenerate
eigenvalues and the two local spectral bases are chosen independently.

This module formalizes two repaired versions of Theorem 1:

1. `repaired_theorem1_schmidt_aligned`: for any finite-dimensional bipartite
   pure state `|ψ⟩` and any pair of local orthonormal bases `(UA, UB)` that are
   Schmidt-aligned for `|ψ⟩` (at most one nonzero amplitude per row and per
   column), `UA` and `UB` diagonalize the two reduced states and
   `midWith (MState.pure ψ) UA UB = quantumDiscord (MState.pure ψ) = S(A) = S(B)`,
   with symmetric quantum discord.
2. `repaired_theorem1_nondegenerate_spectralMID`: when the nonzero eigenvalues
   of both reduced states are simple (nondegenerate), the canonical eigenbases
   used in `spectralMID` are automatically Schmidt-aligned, so
   `spectralMID (MState.pure ψ) = quantumDiscord (MState.pure ψ) = S(A) = S(B)`.
-/

namespace QatlibQuantumInformation.Papers.QWalkMIDQD11

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

variable {d dA dB : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

private lemma pure_traceRight_m_apply (φ : Ket (dA × dB)) (a₁ a₂ : dA) :
    (MState.pure φ).traceRight.m a₁ a₂ = ∑ b : dB, φ (a₁, b) * star (φ (a₂, b)) := by
  change ∑ b : dB, (MState.pure φ).m (a₁, b) (a₂, b) = _
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [MState.pure_apply, Ket.apply, Complex.star_def]

private lemma pure_traceLeft_m_apply (φ : Ket (dA × dB)) (b₁ b₂ : dB) :
    (MState.pure φ).traceLeft.m b₁ b₂ = ∑ a : dA, φ (a, b₁) * star (φ (a, b₂)) := by
  change ∑ a : dA, (MState.pure φ).m (a, b₁) (a, b₂) = _
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [MState.pure_apply, Ket.apply, Complex.star_def]

private lemma ofClassical_m_apply' (p : ProbDistribution d) (i j : d) :
    (MState.ofClassical p).m i j = if i = j then (p i : ℂ) else 0 := rfl

private lemma uConj_kron_m_apply (σ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (a₁ a₂ : dA) (b₁ b₂ : dB) :
    (σ.uConj (kronUnitary UA UB)).m (a₁, b₁) (a₂, b₂) =
      ∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
        UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂) *
          star (UA.val a₂ p₂) * star (UB.val b₂ q₂) := by
  have hdef : (σ.uConj (kronUnitary UA UB)).m (a₁, b₁) (a₂, b₂) =
      ∑ p₂ : dA, ∑ q₂ : dB,
        (∑ p₁ : dA, ∑ q₁ : dB, UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂)) *
          (star (UA.val a₂ p₂) * star (UB.val b₂ q₂)) := by
    change ((UA.val ⊗ₖ UB.val) * σ.m * (UA.val ⊗ₖ UB.val)ᴴ) (a₁, b₁) (a₂, b₂) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    rw [star_mul']
  rw [hdef]
  have hexp :
      (∑ p₂ : dA, ∑ q₂ : dB,
          (∑ p₁ : dA, ∑ q₁ : dB, UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂)) *
            (star (UA.val a₂ p₂) * star (UB.val b₂ q₂))) =
        ∑ p₂ : dA, ∑ q₂ : dB, ∑ p₁ : dA, ∑ q₁ : dB,
          UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂) *
            star (UA.val a₂ p₂) * star (UB.val b₂ q₂) := by
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => by ring
  rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext q₂
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext q₂
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Local unitary action `(UA ⊗ UB) |ψ⟩` on a bipartite pure state. -/
def localUnitaryKet (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (ψ : Ket (dA × dB)) : Ket (dA × dB) where
  vec p := ∑ x : dA, ∑ y : dB, UA.val p.1 x * UB.val p.2 y * ψ (x, y)
  normalized' := by
    have hU : UA.valᴴ * UA.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA.property
    have hV : UB.valᴴ * UB.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UB.property
    have hU_entry : ∀ x₁ x₂ : dA,
        ∑ a : dA, star (UA.val a x₁) * UA.val a x₂ = if x₁ = x₂ then 1 else 0 := by
      intro x₁ x₂
      have h := congrFun (congrFun hU x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hV_entry : ∀ y₁ y₂ : dB,
        ∑ b : dB, star (UB.val b y₁) * UB.val b y₂ = if y₁ = y₂ then 1 else 0 := by
      intro y₁ y₂
      have h := congrFun (congrFun hV y₁) y₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hC :
        (∑ p : dA × dB, ((‖∑ x : dA, ∑ y : dB, UA.val p.1 x * UB.val p.2 y * ψ (x, y)‖ ^ 2 : ℝ) : ℂ)) =
          (1 : ℂ) := by
      simp_rw [← star_mul_eq_norm_sq]
      rw [Fintype.sum_prod_type]
      have hstep :
          (∑ a : dA, ∑ b : dB,
              star (∑ x : dA, ∑ y : dB, UA.val a x * UB.val b y * ψ (x, y)) *
                (∑ x' : dA, ∑ y' : dB, UA.val a x' * UB.val b y' * ψ (x', y'))) =
            ∑ x : dA, ∑ y : dB, ∑ x' : dA, ∑ y' : dB,
              (∑ a : dA, star (UA.val a x) * UA.val a x') *
                (∑ b : dB, star (UB.val b y) * UB.val b y') *
                (star (ψ (x, y)) * ψ (x', y')) := by
        have hexpand : ∀ a : dA, ∀ b : dB,
            star (∑ x : dA, ∑ y : dB, UA.val a x * UB.val b y * ψ (x, y)) *
              (∑ x' : dA, ∑ y' : dB, UA.val a x' * UB.val b y' * ψ (x', y')) =
            ∑ x : dA, ∑ y : dB, ∑ x' : dA, ∑ y' : dB,
              (star (UA.val a x) * UA.val a x') * (star (UB.val b y) * UB.val b y') *
                (star (ψ (x, y)) * ψ (x', y')) := by
          intro a b
          simp only [star_sum, star_mul']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => by ring
        simp_rw [hexpand]
        trans (∑ x : dA, ∑ y : dB, ∑ x' : dA, ∑ y' : dB,
            ∑ a : dA, ∑ b : dB,
              (star (UA.val a x) * UA.val a x') * (star (UB.val b y) * UB.val b y') *
                (star (ψ (x, y)) * ψ (x', y')))
        · rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun x' _ =>
                Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      rw [hstep]
      simp_rw [hU_entry, hV_entry]
      have hcollapse :
          (∑ x : dA, ∑ y : dB, ∑ x' : dA, ∑ y' : dB,
              (if x = x' then (1 : ℂ) else 0) * (if y = y' then (1 : ℂ) else 0) *
                (star (ψ (x, y)) * ψ (x', y'))) =
            ∑ p : dA × dB, ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte, one_mul]
            exact star_mul_eq_norm_sq (ψ (x, y))
          · intro y' _ hy; simp [Ne.symm hy]
          · simp
        · intro x' _ hx; simp [Ne.symm hx]
        · simp
      rw [hcollapse, ← Complex.ofReal_sum]
      exact_mod_cast ψ.normalized'
    rw [← Complex.ofReal_sum] at hC
    exact Complex.ofReal_injective hC

/-- Entrywise formula for `localUnitaryKet`. -/
@[simp] theorem localUnitaryKet_apply (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) (ψ : Ket (dA × dB)) (a : dA) (b : dB) :
    localUnitaryKet UA UB ψ (a, b) =
      ∑ x : dA, ∑ y : dB, UA.val a x * UB.val b y * ψ (x, y) := rfl

/-- Pure state of a locally rotated ket equals local unitary conjugation of the pure state. -/
theorem pure_localUnitaryKet (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) (ψ : Ket (dA × dB)) :
    MState.pure (localUnitaryKet UA UB ψ) = (MState.pure ψ).uConj (kronUnitary UA UB) := by
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [uConj_kron_m_apply]
  have hlhs : (MState.pure (localUnitaryKet UA UB ψ)).m (a₁, b₁) (a₂, b₂) =
      (∑ x₁ : dA, ∑ y₁ : dB, UA.val a₁ x₁ * UB.val b₁ y₁ * ψ (x₁, y₁)) *
        star (∑ x₂ : dA, ∑ y₂ : dB, UA.val a₂ x₂ * UB.val b₂ y₂ * ψ (x₂, y₂)) := by
    simp only [MState.pure_apply, Ket.apply, Complex.star_def]
    rfl
  rw [hlhs]
  simp only [star_sum, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  have hp : (MState.pure ψ).m (x₁, y₁) (x₂, y₂) = ψ (x₁, y₁) * star (ψ (x₂, y₂)) := by
    simp only [MState.pure_apply, Ket.apply, Complex.star_def]
  rw [hp]
  ring

/-- A bipartite ket is Schmidt-diagonal in the computational basis when each row and each column
of its amplitude matrix has at most one nonzero entry. -/
def IsSchmidtDiagonal (φ : Ket (dA × dB)) : Prop :=
  (∀ a b₁ b₂, φ (a, b₁) ≠ 0 → φ (a, b₂) ≠ 0 → b₁ = b₂) ∧
    (∀ a₁ a₂ b, φ (a₁, b) ≠ 0 → φ (a₂, b) ≠ 0 → a₁ = a₂)

/-- Local orthonormal bases `UA`, `UB` are Schmidt-aligned for `|ψ⟩` when the rotated ket
`(UA† ⊗ UB†) |ψ⟩` is Schmidt-diagonal in the computational basis. -/
def IsSchmidtAligned (ψ : Ket (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) : Prop :=
  IsSchmidtDiagonal (localUnitaryKet (star UA) (star UB) ψ)

/-- A density matrix has simple nonzero spectrum if distinct indices cannot share the same
nonzero eigenvalue. -/
def HasSimpleNonzeroSpectrum [Nonempty d] (σ : MState d) : Prop :=
  ∀ i j : d, σ.M.H.eigenvalues i ≠ 0 → σ.M.H.eigenvalues i = σ.M.H.eigenvalues j → i = j

/-- Entrywise formula for a rotated rank-one basis projector. -/
private lemma basisEffect_entry (U : Matrix.unitaryGroup d ℂ) (x b₂ b₁ : d) :
    (basisEffect U x) b₂ b₁ = U.val b₂ x * star (U.val b₁ x) := by
  rw [basisEffect_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro k _ hk
    have hz : ∀ j : d, (if x = j ∧ x = k then (1 : ℂ) else 0) = 0 := by
      intro j; simp [Ne.symm hk]
    simp [hz]
  · simp

/-- Entrywise formula for computational-basis right dephasing. -/
private theorem dephaseRightBasis_one_apply (σ : MState (dA × dB))
    (a₁ a₂ : dA) (b₁ b₂ : dB) :
    (dephaseRightBasis σ 1).m (a₁, b₁) (a₂, b₂) =
      if b₁ = b₂ then σ.m (a₁, b₁) (a₂, b₁) else 0 := by
  rw [dephaseRightBasis_apply]
  have hone : (1 : Matrix.unitaryGroup dB ℂ).val = (1 : Matrix dB dB ℂ) := rfl
  simp only [hone, Matrix.one_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single b₁]
    · simp only [↓reduceIte, one_mul, star_one, mul_one, unnormPostMat_apply]
      have hsingle : ∀ x y : dB,
          ((basisPOVM (1 : Matrix.unitaryGroup dB ℂ)).mats b₁).mat x y =
            if b₁ = x ∧ b₁ = y then 1 else 0 := by
        intro x y
        change (basisEffect (1 : Matrix.unitaryGroup dB ℂ) b₁) x y = _
        rw [basisEffect_entry, hone]
        simp only [Matrix.one_apply]
        by_cases h1 : b₁ = x
        · subst h1
          by_cases h2 : b₁ = y
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      trans (∑ x : dB, ∑ y : dB, σ.m (a₁, x) (a₂, y) * (if b₁ = y ∧ b₁ = x then 1 else 0))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hsingle y x]
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single b₁]
        · simp only [and_self, ↓reduceIte, mul_one]
        · intro y _ hy
          simp only [Ne.symm hy, false_and, ↓reduceIte, mul_zero]
        · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [Ne.symm hx, and_false, ↓reduceIte, mul_zero]
      · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : b₁ = x
    · subst h1; simp [Ne.symm hb]
    · simp [h1]

/-- Entrywise formula for computational-basis two-sided dephasing. -/
theorem dephaseBasis_one_one_apply (σ : MState (dA × dB)) (a₁ a₂ : dA) (b₁ b₂ : dB) :
    (dephaseBasis σ 1 1).m (a₁, b₁) (a₂, b₂) =
      if a₁ = a₂ ∧ b₁ = b₂ then σ.m (a₁, b₁) (a₁, b₁) else 0 := by
  unfold dephaseBasis
  change (dephaseRightBasis (dephaseRightBasis σ 1).SWAP 1).m (b₁, a₁) (b₂, a₂) = _
  rw [dephaseRightBasis_one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, true_and]
    change (dephaseRightBasis σ 1).m (a₁, b₁) (a₁, b₂) = _
    rw [dephaseRightBasis_one_apply]
  · simp [ha]

/-- Right-local basis dephasing is equivariant under local unitary conjugation. -/
theorem dephaseRightBasis_uConj (σ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    dephaseRightBasis (σ.uConj (kronUnitary UA UB)) UB =
      (dephaseRightBasis σ 1).uConj (kronUnitary UA UB) := by
  have hV : UB.valᴴ * UB.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UB.property
  have hV_entry : ∀ x y : dB,
      ∑ b : dB, star (UB.val b x) * UB.val b y = if x = y then 1 else 0 := by
    intro x y
    have h := congrFun (congrFun hV x) y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hV_entry' : ∀ x y : dB,
      ∑ b : dB, UB.val b x * star (UB.val b y) = if y = x then 1 else 0 := by
    intro x y
    simpa [mul_comm] using hV_entry y x
  have hpost : ∀ (x : dB) (a₁ a₂ : dA),
      unnormPostMat (σ.uConj (kronUnitary UA UB)) ((basisPOVM UB).mats x) a₁ a₂ =
        ∑ p₁ : dA, ∑ p₂ : dA, UA.val a₁ p₁ * σ.m (p₁, x) (p₂, x) * star (UA.val a₂ p₂) := by
    intro x a₁ a₂
    rw [unnormPostMat_apply]
    have hrewrite :
        (∑ b₁ : dB, ∑ b₂ : dB,
            (σ.uConj (kronUnitary UA UB)).m (a₁, b₁) (a₂, b₂) *
              ((basisPOVM UB).mats x).mat b₂ b₁) =
          ∑ b₁ : dB, ∑ b₂ : dB,
            (∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
              UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂) *
                star (UA.val a₂ p₂) * star (UB.val b₂ q₂)) *
              (UB.val b₂ x * star (UB.val b₁ x)) := by
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [uConj_kron_m_apply]
      congr 1
      exact basisEffect_entry UB x b₂ b₁
    rw [hrewrite]
    trans (∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
        UA.val a₁ p₁ * σ.m (p₁, q₁) (p₂, q₂) * star (UA.val a₂ p₂) *
          (∑ b₁ : dB, star (UB.val b₁ x) * UB.val b₁ q₁) *
          (∑ b₂ : dB, UB.val b₂ x * star (UB.val b₂ q₂)))
    · have hexp : ∀ b₁ b₂ : dB,
          (∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
            UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂) *
              star (UA.val a₂ p₂) * star (UB.val b₂ q₂)) *
            (UB.val b₂ x * star (UB.val b₁ x)) =
          ∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
            UA.val a₁ p₁ * σ.m (p₁, q₁) (p₂, q₂) * star (UA.val a₂ p₂) *
              (star (UB.val b₁ x) * UB.val b₁ q₁) *
              (UB.val b₂ x * star (UB.val b₂ q₂)) := by
        intro b₁ b₂
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₂ _ => by ring
      simp_rw [hexp]
      trans (∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
          ∑ b₁ : dB, ∑ b₂ : dB,
            UA.val a₁ p₁ * σ.m (p₁, q₁) (p₂, q₂) * star (UA.val a₂ p₂) *
              (star (UB.val b₁ x) * UB.val b₁ q₁) *
              (UB.val b₂ x * star (UB.val b₂ q₂)))
      · rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun p₁ _ =>
          Finset.sum_congr rfl fun q₁ _ =>
            Finset.sum_congr rfl fun p₂ _ =>
              Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    · simp_rw [hV_entry, hV_entry']
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_one]
        · intro q₂ _ hq₂; simp only [hq₂, ↓reduceIte, mul_zero]
        · simp
      · intro q₁ _ hq₁
        refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₂ _ => ?_
        simp only [Ne.symm hq₁, ↓reduceIte, mul_zero, zero_mul]
      · simp
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [dephaseRightBasis_apply, uConj_kron_m_apply]
  simp_rw [hpost, dephaseRightBasis_one_apply]
  trans (∑ x : dB, ∑ p₁ : dA, ∑ p₂ : dA,
      UA.val a₁ p₁ * UB.val b₁ x * σ.m (p₁, x) (p₂, x) *
        star (UA.val a₂ p₂) * star (UB.val b₂ x))
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ => by ring
  · symm
    have hcollapse :
        (∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA, ∑ q₂ : dB,
            UA.val a₁ p₁ * UB.val b₁ q₁ *
              (if q₁ = q₂ then σ.m (p₁, q₁) (p₂, q₁) else 0) *
              star (UA.val a₂ p₂) * star (UB.val b₂ q₂)) =
          ∑ p₁ : dA, ∑ q₁ : dB, ∑ p₂ : dA,
            UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₁) *
              star (UA.val a₂ p₂) * star (UB.val b₂ q₁) := by
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
        Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceIte]
      · intro q₂ _ hq₂; simp only [Ne.symm hq₂, ↓reduceIte, mul_zero, zero_mul]
      · simp
    rw [hcollapse, Finset.sum_comm]

/-- Swapping factors commutes with local unitary conjugation. -/
private theorem uConj_kronUnitary_SWAP (σ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    (σ.uConj (kronUnitary UA UB)).SWAP = σ.SWAP.uConj (kronUnitary UB UA) := by
  apply MState.ext_m
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  change (σ.uConj (kronUnitary UA UB)).m (a₁, b₁) (a₂, b₂) = _
  rw [uConj_kron_m_apply, uConj_kron_m_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  change UA.val a₁ p₁ * UB.val b₁ q₁ * σ.m (p₁, q₁) (p₂, q₂) *
      star (UA.val a₂ p₂) * star (UB.val b₂ q₂) =
    UB.val b₁ q₁ * UA.val a₁ p₁ * σ.m (p₁, q₁) (p₂, q₂) *
      star (UB.val b₂ q₂) * star (UA.val a₂ p₂)
  ring

/-- Two-sided basis dephasing is equivariant under local unitary conjugation. -/
theorem dephaseBasis_uConj (σ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    dephaseBasis (σ.uConj (kronUnitary UA UB)) UA UB =
      (dephaseBasis σ 1 1).uConj (kronUnitary UA UB) := by
  unfold dephaseBasis
  rw [dephaseRightBasis_uConj, uConj_kronUnitary_SWAP, dephaseRightBasis_uConj,
    uConj_kronUnitary_SWAP]

/-- `midWith` is invariant when rotating both the state and the two measurement bases by the
same local unitaries. -/
theorem midWith_uConj (σ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    midWith (σ.uConj (kronUnitary UA UB)) UA UB = midWith σ 1 1 := by
  have hI : ∀ τ : MState (dA × dB),
      qMutualInfo (τ.uConj (kronUnitary UA UB)) = qMutualInfo τ := by
    intro τ
    have h := quantumDiscord_localUnitary τ UA UB
    have hJ := h.2.2.2.1
    have hD := h.2.2.2.2
    unfold quantumDiscord at hD
    linarith
  unfold midWith
  rw [dephaseBasis_uConj, hI, hI]

/-- Rotating by `UA† ⊗ UB†` reduces `midWith ρ UA UB` to computational-basis dephasing. -/
theorem midWith_eq_computational (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    midWith ρ UA UB = midWith (ρ.uConj (kronUnitary (star UA) (star UB))) 1 1 := by
  have hback : (ρ.uConj (kronUnitary (star UA) (star UB))).uConj (kronUnitary UA UB) = ρ := by
    apply MState.ext_m
    change ((UA.val ⊗ₖ UB.val) * ((UA.valᴴ ⊗ₖ UB.valᴴ) * ρ.m * (UA.valᴴ ⊗ₖ UB.valᴴ)ᴴ) *
      (UA.val ⊗ₖ UB.val)ᴴ) = ρ.m
    have hUA1 : UA.val * UA.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA.property
    have hUB1 : UB.val * UB.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB.property
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc (UA.val ⊗ₖ UB.val), ← Matrix.mul_assoc (UA.val ⊗ₖ UB.val),
      ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one,
      Matrix.mul_one]
  conv_lhs => rw [← hback]
  exact midWith_uConj _ UA UB

/-- Computational-basis probability distribution of a pure state `|φ⟩`. -/
def pureProbDist (φ : Ket (dA × dB)) : ProbDistribution (dA × dB) :=
  ProbDistribution.mk'
    (f := fun p => ‖φ p‖ ^ 2)
    (h₁ := fun _ => sq_nonneg _)
    (hN := φ.normalized')

/-- Left marginal classical distribution of `pureProbDist φ`. -/
def pureProbDistLeft (φ : Ket (dA × dB)) : ProbDistribution dA :=
  ProbDistribution.mk'
    (f := fun a => ∑ b : dB, ‖φ (a, b)‖ ^ 2)
    (h₁ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hN := by
      have h := φ.normalized'
      rw [Fintype.sum_prod_type] at h
      exact h)

/-- Right marginal classical distribution of `pureProbDist φ`. -/
def pureProbDistRight (φ : Ket (dA × dB)) : ProbDistribution dB :=
  ProbDistribution.mk'
    (f := fun b => ∑ a : dA, ‖φ (a, b)‖ ^ 2)
    (h₁ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hN := by
      have h := φ.normalized'
      rw [Fintype.sum_prod_type, Finset.sum_comm] at h
      exact h)

/-- Computational-basis dephasing of a pure state equals the classical mixture of its
computational-basis probabilities. -/
theorem dephaseBasis_pure_one_one (φ : Ket (dA × dB)) :
    dephaseBasis (MState.pure φ) 1 1 = MState.ofClassical (pureProbDist φ) := by
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [dephaseBasis_one_one_apply, ofClassical_m_apply']
  simp only [Prod.mk.injEq]
  split_ifs with h
  · have hp : (MState.pure φ).m (a₁, b₁) (a₁, b₁) = φ (a₁, b₁) * star (φ (a₁, b₁)) := by
      simp only [MState.pure_apply, Ket.apply, Complex.star_def]
    rw [hp, mul_star_eq_norm_sq]
    rfl
  · rfl

/-- For a Schmidt-diagonal pure state, both reduced states are diagonal in the computational
basis, and their entries match the marginals of `dephaseBasis (MState.pure φ) 1 1`. -/
theorem isSchmidtDiagonal_marginals (φ : Ket (dA × dB)) (hdiag : IsSchmidtDiagonal φ) :
    (MState.pure φ).traceRight = MState.ofClassical (pureProbDistLeft φ) ∧
      (MState.pure φ).traceLeft = MState.ofClassical (pureProbDistRight φ) ∧
      (dephaseBasis (MState.pure φ) 1 1).traceRight = (MState.pure φ).traceRight ∧
      (dephaseBasis (MState.pure φ) 1 1).traceLeft = (MState.pure φ).traceLeft := by
  have htrR : (MState.pure φ).traceRight = MState.ofClassical (pureProbDistLeft φ) := by
    apply MState.ext_m
    ext a₁ a₂
    rw [pure_traceRight_m_apply, ofClassical_m_apply']
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, pureProbDistLeft, ProbDistribution.funlike_apply, ProbDistribution.mk',
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ => mul_star_eq_norm_sq _
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : φ (a₁, b) = 0
      · simp [h1]
      · have h2 : φ (a₂, b) = 0 := by
          by_contra h2
          exact ha (hdiag.2 a₁ a₂ b h1 h2)
        simp [h2]
  have htrL : (MState.pure φ).traceLeft = MState.ofClassical (pureProbDistRight φ) := by
    apply MState.ext_m
    ext b₁ b₂
    rw [pure_traceLeft_m_apply, ofClassical_m_apply']
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, pureProbDistRight, ProbDistribution.funlike_apply, ProbDistribution.mk',
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ => mul_star_eq_norm_sq _
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : φ (a, b₁) = 0
      · simp [h1]
      · have h2 : φ (a, b₂) = 0 := by
          by_contra h2
          exact hb (hdiag.1 a b₁ b₂ h1 h2)
        simp [h2]
  have hdepR : (dephaseBasis (MState.pure φ) 1 1).traceRight = (MState.pure φ).traceRight := by
    rw [htrR, dephaseBasis_pure_one_one]
    apply MState.ext_m
    ext a₁ a₂
    change ∑ b : dB, (MState.ofClassical (pureProbDist φ)).m (a₁, b) (a₂, b) = _
    simp_rw [ofClassical_m_apply', Prod.mk.injEq, and_true]
    simp only [pureProbDist, pureProbDistLeft, ProbDistribution.funlike_apply, ProbDistribution.mk']
    by_cases ha : a₁ = a₂
    · subst ha; simp [Complex.ofReal_sum]
    · simp [ha]
  have hdepL : (dephaseBasis (MState.pure φ) 1 1).traceLeft = (MState.pure φ).traceLeft := by
    rw [htrL, dephaseBasis_pure_one_one]
    apply MState.ext_m
    ext b₁ b₂
    change ∑ a : dA, (MState.ofClassical (pureProbDist φ)).m (a, b₁) (a, b₂) = _
    simp_rw [ofClassical_m_apply', Prod.mk.injEq, true_and]
    simp only [pureProbDist, pureProbDistRight, ProbDistribution.funlike_apply, ProbDistribution.mk']
    by_cases hb : b₁ = b₂
    · subst hb; simp [Complex.ofReal_sum]
    · simp [hb]
  exact ⟨htrR, htrL, hdepR, hdepL⟩

/-- A Schmidt-aligned basis pair diagonalizes both reduced states of `|ψ⟩`. -/
theorem isSchmidtAligned_diagonalizes_marginals (ψ : Ket (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (halign : IsSchmidtAligned ψ UA UB) :
    let φ := localUnitaryKet (star UA) (star UB) ψ
    (MState.pure ψ).traceRight.uConj (star UA) = MState.ofClassical (pureProbDistLeft φ) ∧
      (MState.pure ψ).traceLeft.uConj (star UB) = MState.ofClassical (pureProbDistRight φ) := by
  dsimp only
  let φ := localUnitaryKet (star UA) (star UB) ψ
  have hpure : MState.pure φ = (MState.pure ψ).uConj (kronUnitary (star UA) (star UB)) :=
    pure_localUnitaryKet (star UA) (star UB) ψ
  have hlu := quantumDiscord_localUnitary (MState.pure ψ) (star UA) (star UB)
  have hm := isSchmidtDiagonal_marginals φ halign
  constructor
  · rw [← hlu.1, ← hpure]; exact hm.1
  · rw [← hlu.2.1, ← hpure]; exact hm.2.1

/-- For a Schmidt-diagonal pure state, computational-basis dephasing has the same von Neumann
entropy as the left reduced state. -/
theorem Sᵥₙ_dephaseBasis_schmidtDiagonal (φ : Ket (dA × dB)) (hdiag : IsSchmidtDiagonal φ) :
    Sᵥₙ (dephaseBasis (MState.pure φ) 1 1) = Sᵥₙ (MState.pure φ).traceRight := by
  have hm := isSchmidtDiagonal_marginals φ hdiag
  rw [dephaseBasis_pure_one_one, hm.1, Sᵥₙ_ofClassical, Sᵥₙ_ofClassical]
  simp only [Hₛ]
  rw [Fintype.sum_prod_type]
  have hzeroH₁ : ∀ x : ProbDistribution (dA × dB), ∀ p, (x p : ℝ) = 0 → H₁ (x.prob p) = 0 := by
    intro x p hp
    have hprob : x.prob p = 0 := Subtype.ext hp
    rw [hprob]
    simp [H₁]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hex : ∃ b₀ : dB, φ (a, b₀) ≠ 0
  · obtain ⟨b₀, hb₀⟩ := hex
    have hzero : ∀ b : dB, b ≠ b₀ → φ (a, b) = 0 := by
      intro b hne
      by_contra hnz
      exact hne (hdiag.1 a b b₀ hnz hb₀)
    rw [Finset.sum_eq_single b₀]
    · apply congrArg H₁
      apply Subtype.ext
      change ‖φ (a, b₀)‖ ^ 2 = ∑ b : dB, ‖φ (a, b)‖ ^ 2
      symm
      rw [Finset.sum_eq_single b₀]
      · intro b _ hne; simp [hzero b hne]
      · simp
    · intro b _ hne
      exact hzeroH₁ (pureProbDist φ) (a, b) (by
        change ‖φ (a, b)‖ ^ 2 = 0
        simp [hzero b hne])
    · simp
  · push Not at hex
    have hlhs : ∑ b : dB, H₁ ((pureProbDist φ).prob (a, b)) = 0 :=
      Finset.sum_eq_zero fun b _ => hzeroH₁ (pureProbDist φ) (a, b) (by
        change ‖φ (a, b)‖ ^ 2 = 0
        simp [hex b])
    have hrhs : (pureProbDistLeft φ).prob a = 0 := by
      apply Subtype.ext
      change ∑ b : dB, ‖φ (a, b)‖ ^ 2 = 0
      simp [hex]
    rw [hlhs, hrhs]
    simp [H₁]

/-- Repaired Theorem 1 (Schmidt-aligned form): for any finite-dimensional bipartite pure state
and any Schmidt-aligned local basis pair `(UA, UB)`, measurement-induced disturbance, quantum
discord, and both entanglement entropies coincide, and quantum discord is symmetric. -/
theorem repaired_theorem1_schmidt_aligned [Nonempty dA] [Nonempty dB]
    (ψ : Ket (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ)
    (halign : IsSchmidtAligned ψ UA UB) :
    midWith (MState.pure ψ) UA UB = quantumDiscord (MState.pure ψ) ∧
      midWith (MState.pure ψ) UA UB = Sᵥₙ (MState.pure ψ).traceRight ∧
      midWith (MState.pure ψ) UA UB = Sᵥₙ (MState.pure ψ).traceLeft ∧
      quantumDiscord (MState.pure ψ) = quantumDiscord (MState.pure ψ).SWAP := by
  let φ := localUnitaryKet (star UA) (star UB) ψ
  have hpure : MState.pure φ = (MState.pure ψ).uConj (kronUnitary (star UA) (star UB)) :=
    pure_localUnitaryKet (star UA) (star UB) ψ
  have hmid_rot : midWith (MState.pure ψ) UA UB = midWith (MState.pure φ) 1 1 := by
    rw [midWith_eq_computational, ← hpure]
  have hm := isSchmidtDiagonal_marginals φ halign
  have hSdep := Sᵥₙ_dephaseBasis_schmidtDiagonal φ halign
  have hmid_phi : midWith (MState.pure φ) 1 1 = Sᵥₙ (MState.pure φ).traceRight := by
    unfold midWith qMutualInfo
    rw [Sᵥₙ_of_pure_zero, hm.2.2.1, hm.2.2.2, hSdep]
    ring
  have hlu := quantumDiscord_localUnitary (MState.pure ψ) (star UA) (star UB)
  have hqd_phi := quantumDiscord_pure φ
  have hqd := quantumDiscord_pure ψ
  have hSR : Sᵥₙ (MState.pure φ).traceRight = Sᵥₙ (MState.pure ψ).traceRight := by
    rw [← hqd_phi.2.1, hpure, hlu.2.2.2.2, hqd.2.1]
  have hmid_SR : midWith (MState.pure ψ) UA UB = Sᵥₙ (MState.pure ψ).traceRight := by
    rw [hmid_rot, hmid_phi, hSR]
  refine ⟨?_, hmid_SR, ?_, hqd.2.2.2⟩
  · rw [hmid_SR, hqd.2.1]
  · rw [hmid_SR, ← hqd.2.1, hqd.2.2.1]

/-- For the Bell state `|Φ⁺⟩`, the computational bases `(1, 1)` are Schmidt-aligned, so
`midWith = quantumDiscord = log 2`, contrasting with the misaligned `(H, 1)` counterexample. -/
theorem bell_computational_schmidt_aligned :
    IsSchmidtAligned (Ket.MES (Fin 2)) 1 1 ∧
      midWith (MState.pure (Ket.MES (Fin 2))) 1 1 =
        quantumDiscord (MState.pure (Ket.MES (Fin 2))) := by
  have halign : IsSchmidtAligned (Ket.MES (Fin 2)) 1 1 := by
    have hcoeff : ∀ a b : Fin 2,
        localUnitaryKet (star (1 : Matrix.unitaryGroup (Fin 2) ℂ))
          (star (1 : Matrix.unitaryGroup (Fin 2) ℂ)) (Ket.MES (Fin 2)) (a, b) =
          if a = b then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
      intro a b
      rw [localUnitaryKet_apply]
      have h1 : (star (1 : Matrix.unitaryGroup (Fin 2) ℂ)).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp
      simp only [h1, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;>
        simp [Ket.MES, Ket.apply]
    constructor
    · intro a b₁ b₂ h1 h2
      rw [hcoeff] at h1 h2
      split_ifs at h1 with ha1
      · split_ifs at h2 with ha2
        · exact ha1.symm.trans ha2
        · exact absurd rfl h2
      · exact absurd rfl h1
    · intro a₁ a₂ b h1 h2
      rw [hcoeff] at h1 h2
      split_ifs at h1 with ha1
      · split_ifs at h2 with ha2
        · exact ha1.trans ha2.symm
        · exact absurd rfl h2
      · exact absurd rfl h1
  exact ⟨halign, (repaired_theorem1_schmidt_aligned _ 1 1 halign).1⟩

/-- Helper: diagonalizing a Hermitian matrix via `eigenvectorUnitary` gives its eigenvalues. -/
private lemma mstate_uConj_star_eigenvectorUnitary_apply [Nonempty d] (σ : MState d) (i j : d) :
    (σ.uConj (star σ.M.H.eigenvectorUnitary)).m i j =
      if i = j then (σ.M.H.eigenvalues i : ℂ) else 0 := by
  change ((σ.M.H.eigenvectorUnitary.val)ᴴ * σ.m * ((σ.M.H.eigenvectorUnitary.val)ᴴ)ᴴ) i j = _
  have hspec : (σ.M.H.eigenvectorUnitary.val)ᴴ * σ.m * ((σ.M.H.eigenvectorUnitary.val)ᴴ)ᴴ =
      Matrix.diagonal (fun r => (σ.M.H.eigenvalues r : ℂ)) :=
    σ.M.H.conjStarAlgAut_star_eigenvectorUnitary
  have h1 := congrFun (congrFun hspec i) j
  simpa only [Matrix.diagonal_apply] using h1

/-- Abstract Schmidt-diagonal criterion: if a ket `φ` has diagonal reduced matrices with
simple nonzero eigenvalues `lam` and `mu`, then `φ` is Schmidt-diagonal. -/
private theorem isSchmidtDiagonal_of_diag_simple (φ : Ket (dA × dB))
    (lam : dA → ℝ) (mu : dB → ℝ)
    (hdiagA : ∀ a₁ a₂ : dA, ∑ b : dB, φ (a₁, b) * star (φ (a₂, b)) =
      if a₁ = a₂ then (lam a₁ : ℂ) else 0)
    (hdiagB : ∀ b₁ b₂ : dB, ∑ a : dA, φ (a, b₁) * star (φ (a, b₂)) =
      if b₁ = b₂ then (mu b₁ : ℂ) else 0)
    (hA : ∀ i j : dA, lam i ≠ 0 → lam i = lam j → i = j)
    (hB : ∀ i j : dB, mu i ≠ 0 → mu i = mu j → i = j) :
    IsSchmidtDiagonal φ := by
  have hdiagB_star : ∀ b₁ b₂ : dB,
      ∑ a : dA, star (φ (a, b₁)) * φ (a, b₂) = if b₁ = b₂ then (mu b₁ : ℂ) else 0 := by
    intro b₁ b₂
    have hswap : (∑ a : dA, star (φ (a, b₁)) * φ (a, b₂)) =
        ∑ a : dA, φ (a, b₂) * star (φ (a, b₁)) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h2 : ∑ a : dA, φ (a, b₂) * star (φ (a, b₁)) =
        if b₁ = b₂ then (mu b₁ : ℂ) else 0 := by
      rw [hdiagB b₂ b₁]
      by_cases hb : b₁ = b₂
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    exact hswap.trans h2
  have heig_match : ∀ a : dA, ∀ b : dB, (lam a : ℂ) * φ (a, b) = (mu b : ℂ) * φ (a, b) := by
    intro a b
    have hLHS :
        (∑ a' : dA, ∑ b' : dB, φ (a, b') * star (φ (a', b')) * φ (a', b)) =
          (lam a : ℂ) * φ (a, b) := by
      trans (∑ a' : dA, (∑ b' : dB, φ (a, b') * star (φ (a', b'))) * φ (a', b))
      · refine Finset.sum_congr rfl fun a' _ => (Finset.sum_mul _ _ _).symm
      · simp_rw [hdiagA]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; simp [Ne.symm hne]
        · simp
    have hRHS :
        (∑ a' : dA, ∑ b' : dB, φ (a, b') * star (φ (a', b')) * φ (a', b)) =
          (mu b : ℂ) * φ (a, b) := by
      rw [Finset.sum_comm]
      trans (∑ b' : dB, φ (a, b') * (∑ a' : dA, star (φ (a', b')) * φ (a', b)))
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => by ring
      · simp_rw [hdiagB_star]
        rw [Finset.sum_eq_single b]
        · simp [mul_comm]
        · intro b' _ hne; simp [hne]
        · simp
    exact hLHS.symm.trans hRHS
  have hlam_eq_mu : ∀ a b, φ (a, b) ≠ 0 → lam a = mu b ∧ lam a ≠ 0 ∧ mu b ≠ 0 := by
    intro a b hnz
    have hcm : (lam a : ℂ) = (mu b : ℂ) := mul_right_cancel₀ hnz (heig_match a b)
    have hrm : lam a = mu b := Complex.ofReal_injective hcm
    have hlam_sum : lam a = ∑ b' : dB, ‖φ (a, b')‖ ^ 2 := by
      have h1 : (∑ b' : dB, φ (a, b') * star (φ (a, b'))) = (lam a : ℂ) := by
        simpa only [↓reduceIte] using hdiagA a a
      have h2 : (∑ b' : dB, φ (a, b') * star (φ (a, b'))) =
          ((∑ b' : dB, ‖φ (a, b')‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun b' _ => mul_star_eq_norm_sq _
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have hlam_pos : 0 < lam a := by
      rw [hlam_sum]
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hnz))
        (Finset.single_le_sum (f := fun b' : dB => ‖φ (a, b')‖ ^ 2)
          (fun b' _ => sq_nonneg _) (Finset.mem_univ b))
    have hlam_nz : lam a ≠ 0 := ne_of_gt hlam_pos
    exact ⟨hrm, hlam_nz, hrm ▸ hlam_nz⟩
  constructor
  · intro a b₁ b₂ h1 h2
    obtain ⟨heq1, _, hmu1⟩ := hlam_eq_mu a b₁ h1
    obtain ⟨heq2, _, _⟩ := hlam_eq_mu a b₂ h2
    exact hB b₁ b₂ hmu1 (heq1.symm.trans heq2)
  · intro a₁ a₂ b h1 h2
    obtain ⟨heq1, hlam1, _⟩ := hlam_eq_mu a₁ b h1
    obtain ⟨heq2, _, _⟩ := hlam_eq_mu a₂ b h2
    exact hA a₁ a₂ hlam1 (heq1.trans heq2.symm)

/-- If both reduced density matrices of a bipartite pure state have simple (nondegenerate)
nonzero eigenvalues, then their canonical eigenbases are automatically Schmidt-aligned. -/
theorem isSchmidtAligned_of_simple_nonzero_spectrum [Nonempty dA] [Nonempty dB]
    (ψ : Ket (dA × dB))
    (hA : HasSimpleNonzeroSpectrum (MState.pure ψ).traceRight)
    (hB : HasSimpleNonzeroSpectrum (MState.pure ψ).traceLeft) :
    IsSchmidtAligned ψ
      (MState.pure ψ).traceRight.M.H.eigenvectorUnitary
      (MState.pure ψ).traceLeft.M.H.eigenvectorUnitary := by
  have hpure := pure_localUnitaryKet
    (star (MState.pure ψ).traceRight.M.H.eigenvectorUnitary)
    (star (MState.pure ψ).traceLeft.M.H.eigenvectorUnitary) ψ
  have hlu := quantumDiscord_localUnitary (MState.pure ψ)
    (star (MState.pure ψ).traceRight.M.H.eigenvectorUnitary)
    (star (MState.pure ψ).traceLeft.M.H.eigenvectorUnitary)
  refine isSchmidtDiagonal_of_diag_simple _ _ _ ?_ ?_ hA hB
  · intro a₁ a₂
    rw [← pure_traceRight_m_apply, hpure, hlu.1]
    exact mstate_uConj_star_eigenvectorUnitary_apply (MState.pure ψ).traceRight a₁ a₂
  · intro b₁ b₂
    rw [← pure_traceLeft_m_apply, hpure, hlu.2.1]
    exact mstate_uConj_star_eigenvectorUnitary_apply (MState.pure ψ).traceLeft b₁ b₂

/-- Repaired Theorem 1 (nondegenerate-spectrum spectral MID form): whenever the nonzero
eigenvalues of both marginals of a pure state are simple, `spectralMID`, `quantumDiscord`,
and both entanglement entropies coincide. -/
theorem repaired_theorem1_nondegenerate_spectralMID [Nonempty dA] [Nonempty dB]
    (ψ : Ket (dA × dB))
    (hA : HasSimpleNonzeroSpectrum (MState.pure ψ).traceRight)
    (hB : HasSimpleNonzeroSpectrum (MState.pure ψ).traceLeft) :
    spectralMID (MState.pure ψ) = quantumDiscord (MState.pure ψ) ∧
      spectralMID (MState.pure ψ) = Sᵥₙ (MState.pure ψ).traceRight ∧
      spectralMID (MState.pure ψ) = Sᵥₙ (MState.pure ψ).traceLeft ∧
      quantumDiscord (MState.pure ψ) = quantumDiscord (MState.pure ψ).SWAP :=
  repaired_theorem1_schmidt_aligned ψ _ _ (isSchmidtAligned_of_simple_nonzero_spectrum ψ hA hB)

end

end QatlibQuantumInformation.Papers.QWalkMIDQD11
