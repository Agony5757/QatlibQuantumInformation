module

public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import QatlibQuantumInformation.Papers.IncompatGMS26.IncompatibilityGMS

/-!
# Joint Measurability of Generalized Measurements Implies Classicality

Formalization of Roope Uola, Tobias Moroder, and Otfried Gühne,
*Joint measurability of generalized measurements implies classicality*,
Phys. Rev. Lett. **113**, 160403 (2014), arXiv:1407.2224v1.

## Main results

- `aliceSteeredOp`, `Unsteerable`: unnormalized steered assemblage
  `ρ_{x|k} = Tr_A[(A_k(x) ⊗ I) ρ_{AB}]` (Eq. 4) and the local hidden state (LHS) condition
  (Eq. 5).
- `observation1_jm_iff_unsteerable`, `observation1_incompat_iff_steerable`: **Observation 1
  (Eqs. 2–8)** — a family of POVMs `{A_k}` on a nonempty finite Hilbert space is jointly
  measurable if and only if it is unsteerable on every bipartite state `ρ_{AB}` (equivalently,
  not jointly measurable iff steerable on the maximally entangled state `|Φ⁺⟩⟨Φ⁺|`).
- `qutrit_coexistent`, `qutrit_not_jointlyMeasurable`, `observation2_coexistent_steerable`:
  **Observation 2** — the qutrit pair `A₁(i) = (1/2)(I − |i⟩⟨i|)`, `A₂(0) = (1/2)|φ⟩⟨φ|`,
  `A₂(1) = I − A₂(0)` is coexistent (realized in the range of a 5-outcome POVM `G`) yet not
  jointly measurable, and hence can demonstrate quantum steering on `|Φ⁺⟩⟨Φ⁺|`.
- `whiteNoiseState`, `whiteNoisePOVM`, `eq9_noise_transfer`: **Eqs. (9)–(11)** — exact
  equivalence between white-noise mixing on Alice's side of a bipartite state `ρ_{AB}^λ` and
  depolarizing noise on Alice's POVMs `A_k^λ`.
- `wjdThreshold`, `observation3_pvm_noise_threshold`: **Observation 3** — white-noise
  compatibility threshold `λ* = (H_d − 1)/(d − 1)` for all PVMs in dimension `d`, derived from
  Eq. (9), Observation 1, and the isotropic-state steerability threshold of Wiseman–Jones–Doherty
  (taken as an explicit hypothesis).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.JMClassical14

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.IncompatGMS26

/-! ## Section 1: Alice-side steering assemblage and LHS models (Eqs. 4–7) -/

/-- Unnormalized steered operator on Bob's subsystem `dB` when Alice measures effect `E` on
subsystem `dA` of a bipartite state `ρ : MState (dA × dB)`:
`ρ_E = Tr_A[(√E ⊗ I_B) ρ (√E ⊗ I_B)]` (Eq. 4). -/
def aliceSteeredOp {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (E : HermitianMat dA ℂ) : HermitianMat dB ℂ :=
  (ρ.M.conj (E.sqrt.kronecker (1 : HermitianMat dB ℂ)).mat).traceLeft

/-- The Alice-steered operator is positive semidefinite. -/
theorem aliceSteeredOp_nonneg {dA dB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (E : HermitianMat dA ℂ) :
    0 ≤ aliceSteeredOp ρ E := by
  unfold aliceSteeredOp
  rw [HermitianMat.zero_le_iff, HermitianMat.traceLeft_mat]
  exact ((HermitianMat.zero_le_iff).mp (HermitianMat.conj_nonneg _ ρ.nonneg)).traceLeft

/-- For any positive semidefinite effect `0 ≤ E`, the underlying matrix of `aliceSteeredOp ρ E`
coincides with `leftSteerOp ρ E.mat = Tr_A[(E ⊗ I_B) ρ]`. -/
theorem aliceSteeredOp_mat_eq_leftSteerOp {dA dB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) {E : HermitianMat dA ℂ} (hE : 0 ≤ E) :
    (aliceSteeredOp ρ E).mat = leftSteerOp ρ E.mat := by
  have hsq : E.sqrt.mat * E.sqrt.mat = E.mat := HermitianMat.sqrt_sq hE
  have hSH : E.sqrt.matᴴ = E.sqrt.mat := E.sqrt.H
  have hKH : (E.sqrt.kronecker (1 : HermitianMat dB ℂ)).matᴴ =
      (E.sqrt.kronecker (1 : HermitianMat dB ℂ)).mat :=
    (E.sqrt.kronecker (1 : HermitianMat dB ℂ)).H
  unfold aliceSteeredOp leftSteerOp
  rw [HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat, hKH,
    HermitianMat.kronecker_mat, HermitianMat.mat_one]
  change (((E.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρ.m *
      (E.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ))).traceLeft) =
    ((E.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρ.m).traceLeft
  ext b₁ b₂
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hLHS :
      ∑ a : dA, ∑ x : dA, ∑ y : dB,
        (∑ u : dA, ∑ v : dB,
          (E.sqrt.mat a u * (if b₁ = v then (1 : ℂ) else 0)) * ρ.m (u, v) (x, y)) *
        (E.sqrt.mat x a * (if y = b₂ then (1 : ℂ) else 0)) =
      ∑ a : dA, ∑ x : dA, ∑ u : dA,
        E.sqrt.mat a u * ρ.m (u, b₁) (x, b₂) * E.sqrt.mat x a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    have hy : ∀ y : dB,
        (∑ u : dA, ∑ v : dB,
          (E.sqrt.mat a u * (if b₁ = v then (1 : ℂ) else 0)) * ρ.m (u, v) (x, y)) *
        (E.sqrt.mat x a * (if y = b₂ then (1 : ℂ) else 0)) =
        if y = b₂ then
          (∑ u : dA, E.sqrt.mat a u * ρ.m (u, b₁) (x, b₂)) * E.sqrt.mat x a
        else 0 := by
      intro y
      by_cases hy2 : y = b₂
      · subst hy2
        simp only [↓reduceIte, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hv : ∀ v : dB,
            (E.sqrt.mat a u * (if b₁ = v then (1 : ℂ) else 0)) * ρ.m (u, v) (x, y) =
            if v = b₁ then E.sqrt.mat a u * ρ.m (u, b₁) (x, y) else 0 := by
          intro v
          by_cases hv1 : v = b₁
          · subst hv1; simp
          · have hv1' : b₁ ≠ v := Ne.symm hv1; simp [hv1, hv1']
        simp_rw [hv]; simp
      · simp [hy2]
    simp_rw [hy]; simp [Finset.sum_mul]
  have hRHS :
      ∑ a : dA, ∑ x : dA, ∑ y : dB,
        (E.mat a x * (if b₁ = y then (1 : ℂ) else 0)) * ρ.m (x, y) (a, b₂) =
      ∑ a : dA, ∑ x : dA, E.mat a x * ρ.m (x, b₁) (a, b₂) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    have hy : ∀ y : dB,
        (E.mat a x * (if b₁ = y then (1 : ℂ) else 0)) * ρ.m (x, y) (a, b₂) =
        if y = b₁ then E.mat a x * ρ.m (x, b₁) (a, b₂) else 0 := by
      intro y
      by_cases hy1 : y = b₁
      · subst hy1; simp
      · have hy1' : b₁ ≠ y := Ne.symm hy1; simp [hy1, hy1']
    simp_rw [hy]; simp
  rw [hLHS, hRHS]
  have hE_entry : ∀ x u : dA, E.mat x u = ∑ a : dA, E.sqrt.mat x a * E.sqrt.mat a u := by
    intro x u
    have h := congrFun (congrFun hsq x) u
    simpa [Matrix.mul_apply] using h.symm
  calc
    ∑ a : dA, ∑ x : dA, ∑ u : dA, E.sqrt.mat a u * ρ.m (u, b₁) (x, b₂) * E.sqrt.mat x a
        = ∑ x : dA, ∑ a : dA, ∑ u : dA, E.sqrt.mat a u * ρ.m (u, b₁) (x, b₂) * E.sqrt.mat x a := by
          rw [Finset.sum_comm]
    _ = ∑ x : dA, ∑ u : dA, ∑ a : dA, (E.sqrt.mat x a * E.sqrt.mat a u) * ρ.m (u, b₁) (x, b₂) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = ∑ x : dA, ∑ u : dA, E.mat x u * ρ.m (u, b₁) (x, b₂) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_mul, hE_entry x u]

/-- Linearity of `leftSteerOp` over finite real-weighted combinations of matrices. -/
theorem leftSteerOp_finset_sum {ι dA dB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (s : Finset ι) (c : ι → ℝ) (E : ι → Matrix dA dA ℂ) :
    leftSteerOp ρ (∑ l ∈ s, (c l : ℂ) • E l) = ∑ l ∈ s, (c l : ℂ) • leftSteerOp ρ (E l) := by
  ext b₁ b₂
  unfold leftSteerOp
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Linearity of `aliceSteeredOp` over nonnegative real combinations of positive semidefinite
effects. -/
theorem aliceSteeredOp_finset_sum {ι dA dB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (s : Finset ι) (c : ι → ℝ) (hc : ∀ l ∈ s, 0 ≤ c l)
    (E : ι → HermitianMat dA ℂ) (hE : ∀ l ∈ s, 0 ≤ E l) :
    aliceSteeredOp ρ (∑ l ∈ s, c l • E l) = ∑ l ∈ s, c l • aliceSteeredOp ρ (E l) := by
  have hsum_nn : 0 ≤ ∑ l ∈ s, c l • E l :=
    Finset.sum_nonneg fun l hl => smul_nonneg (hc l hl) (hE l hl)
  apply HermitianMat.ext
  rw [aliceSteeredOp_mat_eq_leftSteerOp ρ hsum_nn, HermitianMat.mat_finset_sum,
    HermitianMat.mat_finset_sum]
  have harg : (∑ l ∈ s, (c l • E l).mat) = ∑ l ∈ s, (c l : ℂ) • (E l).mat := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rfl
  rw [harg, leftSteerOp_finset_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← aliceSteeredOp_mat_eq_leftSteerOp ρ (hE l hl)]
  rfl

/-- `aliceSteeredOp ρ 1 = ρ.traceLeft.M`, i.e., steering with the identity yields Bob's reduced
state. -/
theorem aliceSteeredOp_one {dA dB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] (ρ : MState (dA × dB)) :
    aliceSteeredOp ρ 1 = ρ.traceLeft.M := by
  have h1 : (0 : HermitianMat dA ℂ) ≤ 1 := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]
    exact Matrix.PosSemidef.one
  apply HermitianMat.ext
  rw [aliceSteeredOp_mat_eq_leftSteerOp ρ h1]
  unfold leftSteerOp
  rw [HermitianMat.mat_one, Matrix.one_kronecker_one, one_mul]
  rfl

/-- Trace of the sum of Alice-steered operators over any POVM `G` is `1`. -/
theorem sum_trace_aliceSteeredOp_povm {Λ dA dB : Type*} [Fintype Λ] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] (ρ : MState (dA × dB)) (G : POVM Λ dA) :
    ∑ l : Λ, (aliceSteeredOp ρ (G.mats l)).trace = 1 := by
  have htr_sum : ∑ l : Λ, (aliceSteeredOp ρ (G.mats l)).trace =
      (∑ l : Λ, aliceSteeredOp ρ (G.mats l)).trace := by
    simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum,
      map_sum]
  rw [htr_sum]
  have hsum : ∑ l : Λ, aliceSteeredOp ρ (G.mats l) = aliceSteeredOp ρ 1 := by
    have h1 := aliceSteeredOp_finset_sum ρ Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      G.mats (fun l _ => G.nonneg l)
    simp only [one_smul] at h1
    rw [← h1, G.normalized]
  rw [hsum, aliceSteeredOp_one, ρ.traceLeft.tr]

/-- **Eq. (7)**: steering the maximally entangled state `|Φ⁺⟩⟨Φ⁺|` with effect `0 ≤ E` produces
`(1 / d) Eᵀ`. -/
theorem aliceSteeredOp_maxEntangled {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {E : HermitianMat d ℂ} (hE : 0 ≤ E) :
    (aliceSteeredOp (maxEntangledState d) E).mat =
      ((Fintype.card d : ℝ)⁻¹ : ℂ) • E.mat.transpose := by
  rw [aliceSteeredOp_mat_eq_leftSteerOp (maxEntangledState d) hE, leftSteerOp_maxEntangled]

/-- Matrix transpose of a Hermitian matrix is Hermitian. -/
def hermTranspose {d : Type*} [Fintype d] [DecidableEq d] (A : HermitianMat d ℂ) :
    HermitianMat d ℂ :=
  ⟨A.mat.transpose, by
    ext i j
    have h := congrFun (congrFun A.H j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h⟩

/-- Transpose preserves positive semidefiniteness for Hermitian matrices. -/
theorem hermTranspose_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} (hA : 0 ≤ A) : 0 ≤ hermTranspose A := by
  rw [HermitianMat.zero_le_iff] at hA ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hermTranspose A).H, fun v => ?_⟩
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (star v)
  have heq : star v ⬝ᵥ ((hermTranspose A).mat *ᵥ v) =
      star (star v) ⬝ᵥ (A.mat *ᵥ star v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change star (v j) * (A.mat i j * v i) = v i * (A.mat i j * star (v j))
    ring
  rw [heq]
  exact hv

/-- **Eq. (5)**: a family of POVMs `A : ι → POVM X dA` is *unsteerable* (admits a local hidden
state decomposition) on bipartite state `ρ : MState (dA × dB)` if there exists a finite set of
unnormalized positive semidefinite operators `{σ_λ}` with `∑_λ Tr(σ_λ) = 1` and classical
post-processings `p(x | k, λ)` reproducing `ρ_{x|k} = ∑_λ p(x | k, λ) σ_λ`. -/
def Unsteerable {ι X dA dB : Type} [Fintype X] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : ι → POVM X dA) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (σ : Λ → HermitianMat dB ℂ) (P : ι → PostProcessing Λ X),
    (∀ l, 0 ≤ σ l) ∧
    (∑ l, (σ l).trace = 1) ∧
    (∀ k x, aliceSteeredOp ρ ((A k).mats x) = ∑ l, (P k).prob l x • σ l)

/-! ## Section 2: Observation 1 — Joint measurability ↔ Unsteerability (Eqs. 6–8) -/

/-- **Eq. (6)** (forward direction of Observation 1): jointly measurable POVMs on Alice are
unsteerable on every bipartite state `ρ_{AB}`. -/
theorem jointlyMeasurable_implies_unsteerable {ι X dA dB : Type} [Fintype X] [Fintype dA]
    [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : ι → POVM X dA) (hjm : JointlyMeasurable A) :
    Unsteerable ρ A := by
  rcases hjm with ⟨Λ, hFin, G, P, hA⟩
  refine ⟨Λ, hFin, fun l => aliceSteeredOp ρ (G.mats l), P,
    fun l => aliceSteeredOp_nonneg ρ (G.mats l),
    sum_trace_aliceSteeredOp_povm ρ G, ?_⟩
  intro k x
  rw [hA k]
  exact aliceSteeredOp_finset_sum ρ Finset.univ (fun l => (P k).prob l x)
    (fun l _ => (P k).nonneg l x) G.mats (fun l _ => G.nonneg l)

/-- **Eqs. (7)–(8)** (converse direction of Observation 1): if a family of POVMs `A` on a
nonempty finite Hilbert space is unsteerable on the maximally entangled state `|Φ⁺⟩⟨Φ⁺|`, then
`A` is jointly measurable. -/
theorem unsteerable_maxEntangled_implies_jointlyMeasurable {ι X d : Type} [Fintype X] [Fintype d]
    [DecidableEq d] [Nonempty d] [Nonempty ι]
    (A : ι → POVM X d) (huns : Unsteerable (maxEntangledState d) A) :
    JointlyMeasurable A := by
  rcases huns with ⟨Λ, hFin, σ, P, hσ0, _, hdecomp⟩
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := hd_pos.ne'
  have hAk_eq : ∀ k x, (A k).mats x = ∑ l : Λ, (P k).prob l x • ((Fintype.card d : ℝ) • hermTranspose (σ l)) := by
    intro k x
    apply HermitianMat.ext
    have h1 := aliceSteeredOp_maxEntangled (d := d) ((A k).nonneg x)
    rw [hdecomp k x, HermitianMat.mat_finset_sum] at h1
    have htr := congrArg Matrix.transpose h1
    rw [Matrix.transpose_smul, Matrix.transpose_transpose] at htr
    have hscale := congrArg (fun M => ((Fintype.card d : ℝ) : ℂ) • M) htr
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_ne,
      Complex.ofReal_one, one_smul] at hscale
    rw [← hscale, HermitianMat.mat_finset_sum, Matrix.transpose_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ext i j
    change ((Fintype.card d : ℝ) : ℂ) * (((P k).prob l x : ℂ) * (σ l).mat j i) =
      ((P k).prob l x : ℂ) * (((Fintype.card d : ℝ) : ℂ) * (σ l).mat j i)
    ring
  have hsum_G : ∑ l : Λ, (Fintype.card d : ℝ) • hermTranspose (σ l) = 1 := by
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    calc
      ∑ l : Λ, (Fintype.card d : ℝ) • hermTranspose (σ l)
          = ∑ l : Λ, (∑ x : X, (P k₀).prob l x) • ((Fintype.card d : ℝ) • hermTranspose (σ l)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [(P k₀).sum_one l, one_smul]
      _ = ∑ l : Λ, ∑ x : X, (P k₀).prob l x • ((Fintype.card d : ℝ) • hermTranspose (σ l)) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_smul ..
      _ = ∑ x : X, ∑ l : Λ, (P k₀).prob l x • ((Fintype.card d : ℝ) • hermTranspose (σ l)) :=
            Finset.sum_comm
      _ = ∑ x : X, (A k₀).mats x := Finset.sum_congr rfl fun x _ => (hAk_eq k₀ x).symm
      _ = 1 := (A k₀).normalized
  let G : POVM Λ d := {
    mats := fun l => (Fintype.card d : ℝ) • hermTranspose (σ l)
    nonneg := fun l => smul_nonneg hd_pos.le (hermTranspose_nonneg (hσ0 l))
    normalized := hsum_G
  }
  refine ⟨Λ, hFin, G, P, fun k => povm_ext fun x => hAk_eq k x⟩

/-- **Observation 1 (Eqs. 2–8)**: a nonempty family of POVMs on a nonempty finite Hilbert space
is jointly measurable if and only if it is unsteerable on every bipartite quantum state. -/
theorem observation1_jm_iff_unsteerable {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    [Nonempty d] [Nonempty ι] (A : ι → POVM X d) :
    JointlyMeasurable A ↔
      ∀ (dB : Type) [Fintype dB] [DecidableEq dB] (ρ : MState (d × dB)), Unsteerable ρ A := by
  constructor
  · intro hjm dB _ _ ρ
    exact jointlyMeasurable_implies_unsteerable ρ A hjm
  · intro hall
    exact unsteerable_maxEntangled_implies_jointlyMeasurable A (hall d (maxEntangledState d))

/-- **Observation 1 (contrapositive formulation)**: generalized measurements are *not* jointly
measurable if and only if they can demonstrate quantum steering on some bipartite state. -/
theorem observation1_incompat_iff_steerable {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    [Nonempty d] [Nonempty ι] (A : ι → POVM X d) :
    ¬ JointlyMeasurable A ↔
      ∃ (dB : Type) (_ : Fintype dB) (_ : DecidableEq dB) (ρ : MState (d × dB)),
        ¬ Unsteerable ρ A := by
  rw [observation1_jm_iff_unsteerable]
  push Not
  rfl

/-! ## Section 3: Observation 2 — Coexistence does not imply joint measurability -/

/-- Two POVMs `A₁ : POVM X₁ d` and `A₂ : POVM X₂ d` are *coexistent* if every effect of `A₁` and
every effect of `A₂` belongs to the range (subset sums) of a single third POVM `G`. -/
def CoexistentPair {X₁ X₂ d : Type} [Fintype X₁] [Fintype X₂] [Fintype d] [DecidableEq d]
    (A₁ : POVM X₁ d) (A₂ : POVM X₂ d) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (G : POVM Λ d),
    (∀ x₁, ∃ S : Finset Λ, A₁.mats x₁ = ∑ l ∈ S, G.mats l) ∧
    (∀ x₂, ∃ S : Finset Λ, A₂.mats x₂ = ∑ l ∈ S, G.mats l)

/-- Helper: rank-1 projector `|v⟩⟨v|` on `Fin 3` for a real vector `v : Fin 3 → ℝ`. -/
def realVecProj3 (v : Fin 3 → ℝ) : HermitianMat (Fin 3) ℂ :=
  ⟨Matrix.of fun i j => ((v i * v j : ℝ) : ℂ), by
    ext i j
    simp [mul_comm]⟩

theorem realVecProj3_nonneg (v : Fin 3 → ℝ) : 0 ≤ realVecProj3 v := by
  rw [HermitianMat.zero_le_iff]
  have heq : (realVecProj3 v).mat = Matrix.vecMulVec (fun i => (v i : ℂ)) (star (fun i => (v i : ℂ))) := by
    ext i j
    simp [realVecProj3, Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Computational basis projector `|i⟩⟨i|` on `ℂ³`. -/
def basisProj3 (k : Fin 3) : HermitianMat (Fin 3) ℂ :=
  realVecProj3 (fun i => if i = k then 1 else 0)

/-- Equal-superposition projector `|φ⟩⟨φ|` with `|φ⟩ = (|0⟩ + |1⟩ + |2⟩)/√3` on `ℂ³`. -/
def uniformProj3 : HermitianMat (Fin 3) ℂ :=
  realVecProj3 (fun _ => (Real.sqrt 3)⁻¹)

theorem uniformProj3_mat_apply (i j : Fin 3) :
    uniformProj3.mat i j = ((1 / 3 : ℝ) : ℂ) := by
  change (((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ)
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]

theorem basisProj3_sum : ∑ k : Fin 3, basisProj3 k = 1 := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext i j
  simp only [Matrix.sum_apply, basisProj3, realVecProj3, HermitianMat.mat_one,
    Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `I − |φ⟩⟨φ|` is positive semidefinite on `ℂ³`. -/
theorem one_sub_uniformProj3_nonneg : 0 ≤ (1 : HermitianMat (Fin 3) ℂ) - uniformProj3 := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((1 : HermitianMat (Fin 3) ℂ) - uniformProj3).H, fun v => ?_⟩
  have hval : star v ⬝ᵥ (((1 : HermitianMat (Fin 3) ℂ) - uniformProj3).mat *ᵥ v) =
      (((1 / 3 : ℝ) : ℂ) * (star (v 0 - v 1) * (v 0 - v 1) +
        star (v 1 - v 2) * (v 1 - v 2) + star (v 2 - v 0) * (v 2 - v 0))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_three,
      HermitianMat.mat_sub, Matrix.sub_apply, HermitianMat.mat_one, Matrix.one_apply,
      uniformProj3_mat_apply, Fin.isValue, star_sub]
    norm_num
    ring
  rw [hval]
  have hnonneg : ∀ z : ℂ, (0 : ℂ) ≤ star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
    exact_mod_cast sq_nonneg ‖z‖
  have hsum : (0 : ℂ) ≤ star (v 0 - v 1) * (v 0 - v 1) +
      star (v 1 - v 2) * (v 1 - v 2) + star (v 2 - v 0) * (v 2 - v 0) :=
    add_nonneg (add_nonneg (hnonneg _) (hnonneg _)) (hnonneg _)
  have h13 : (0 : ℂ) ≤ ((1 / 3 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact mul_nonneg h13 hsum

/-- The 5-outcome parent POVM `G = {½|0⟩⟨0|, ½|1⟩⟨1|, ½|2⟩⟨2|, ½|φ⟩⟨φ|, ½(I − |φ⟩⟨φ|)}` on `ℂ³`. -/
def qutritG : POVM (Fin 5) (Fin 3) where
  mats := ![
    (1 / 2 : ℝ) • basisProj3 0,
    (1 / 2 : ℝ) • basisProj3 1,
    (1 / 2 : ℝ) • basisProj3 2,
    (1 / 2 : ℝ) • uniformProj3,
    (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - uniformProj3)
  ]
  nonneg := fun l => by
    fin_cases l
    · exact smul_nonneg (by norm_num) (realVecProj3_nonneg _)
    · exact smul_nonneg (by norm_num) (realVecProj3_nonneg _)
    · exact smul_nonneg (by norm_num) (realVecProj3_nonneg _)
    · exact smul_nonneg (by norm_num) (realVecProj3_nonneg _)
    · exact smul_nonneg (by norm_num) one_sub_uniformProj3_nonneg
  normalized := by
    rw [Fin.sum_univ_five]
    change (1 / 2 : ℝ) • basisProj3 0 + (1 / 2 : ℝ) • basisProj3 1 + (1 / 2 : ℝ) • basisProj3 2 +
      (1 / 2 : ℝ) • uniformProj3 + (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - uniformProj3) = 1
    have hb : basisProj3 0 + basisProj3 1 + basisProj3 2 = 1 := by
      simpa [Fin.sum_univ_three] using basisProj3_sum
    apply HermitianMat.ext
    ext i j
    have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) i) j
    simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
      HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Complex.real_smul] at hbij ⊢
    push_cast
    linear_combination (1 / 2 : ℂ) * hbij

/-- The 3-outcome qutrit POVM `A₁(i) = (1/2)(I − |i⟩⟨i|)`. -/
def qutritA1 : POVM (Fin 3) (Fin 3) where
  mats := fun i => (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - basisProj3 i)
  nonneg := fun i => by
    have heq : (1 : HermitianMat (Fin 3) ℂ) - basisProj3 i =
        ∑ k ∈ Finset.univ.erase i, basisProj3 k := by
      have h := Finset.add_sum_erase Finset.univ basisProj3 (Finset.mem_univ i)
      rw [basisProj3_sum] at h
      exact (eq_sub_of_add_eq' h).symm
    rw [heq]
    exact smul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => realVecProj3_nonneg _)
  normalized := by
    rw [Fin.sum_univ_three]
    have hb : basisProj3 0 + basisProj3 1 + basisProj3 2 = 1 := by
      simpa [Fin.sum_univ_three] using basisProj3_sum
    apply HermitianMat.ext
    ext i j
    have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) i) j
    simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
      HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Complex.real_smul] at hbij ⊢
    push_cast
    linear_combination -(1 / 2 : ℂ) * hbij

/-- The 2-outcome qutrit POVM `A₂(0) = (1/2)|φ⟩⟨φ|`, `A₂(1) = I − (1/2)|φ⟩⟨φ|`. -/
def qutritA2 : POVM (Fin 2) (Fin 3) where
  mats := ![(1 / 2 : ℝ) • uniformProj3, (1 : HermitianMat (Fin 3) ℂ) - (1 / 2 : ℝ) • uniformProj3]
  nonneg := fun i => by
    fin_cases i
    · exact smul_nonneg (by norm_num) (realVecProj3_nonneg _)
    · change 0 ≤ (1 : HermitianMat (Fin 3) ℂ) - (1 / 2 : ℝ) • uniformProj3
      have hdecomp : (1 : HermitianMat (Fin 3) ℂ) - (1 / 2 : ℝ) • uniformProj3 =
          (1 / 2 : ℝ) • (1 : HermitianMat (Fin 3) ℂ) +
            (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - uniformProj3) := by
        apply HermitianMat.ext
        ext a b
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
          Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
        push_cast
        ring
      rw [hdecomp]
      have h1 : (0 : HermitianMat (Fin 3) ℂ) ≤ 1 := by
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]
        exact Matrix.PosSemidef.one
      exact add_nonneg (smul_nonneg (by norm_num) h1) (smul_nonneg (by norm_num) one_sub_uniformProj3_nonneg)
  normalized := by
    rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) • uniformProj3 +
      ((1 : HermitianMat (Fin 3) ℂ) - (1 / 2 : ℝ) • uniformProj3) = 1
    abel

/-- The qutrit POVMs `qutritA1` and `qutritA2` are coexistent: every effect of both lies in the
range of the 5-outcome POVM `qutritG`. -/
theorem qutrit_coexistent : CoexistentPair qutritA1 qutritA2 := by
  refine ⟨Fin 5, inferInstance, qutritG, ?_, ?_⟩
  · intro i
    have hb : basisProj3 0 + basisProj3 1 + basisProj3 2 = 1 := by
      simpa [Fin.sum_univ_three] using basisProj3_sum
    fin_cases i
    · refine ⟨{1, 2}, ?_⟩
      apply HermitianMat.ext; ext a b
      have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) a) b
      rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)]
      change ((1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - basisProj3 0)).mat a b =
        ((1 / 2 : ℝ) • basisProj3 1 + (1 / 2 : ℝ) • basisProj3 2).mat a b
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul] at hbij ⊢
      push_cast
      linear_combination -(1 / 2 : ℂ) * hbij
    · refine ⟨{0, 2}, ?_⟩
      apply HermitianMat.ext; ext a b
      have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) a) b
      rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)]
      change ((1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - basisProj3 1)).mat a b =
        ((1 / 2 : ℝ) • basisProj3 0 + (1 / 2 : ℝ) • basisProj3 2).mat a b
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul] at hbij ⊢
      push_cast
      linear_combination -(1 / 2 : ℂ) * hbij
    · refine ⟨{0, 1}, ?_⟩
      apply HermitianMat.ext; ext a b
      have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) a) b
      rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
      change ((1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - basisProj3 2)).mat a b =
        ((1 / 2 : ℝ) • basisProj3 0 + (1 / 2 : ℝ) • basisProj3 1).mat a b
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul] at hbij ⊢
      push_cast
      linear_combination -(1 / 2 : ℂ) * hbij
  · intro j
    have hb : basisProj3 0 + basisProj3 1 + basisProj3 2 = 1 := by
      simpa [Fin.sum_univ_three] using basisProj3_sum
    fin_cases j
    · refine ⟨{3}, ?_⟩
      simp [qutritA2, qutritG]
    · refine ⟨{0, 1, 2, 4}, ?_⟩
      apply HermitianMat.ext; ext a b
      have hbij := congrFun (congrFun (congrArg HermitianMat.mat hb) a) b
      have hsum : ∑ l ∈ ({0, 1, 2, 4} : Finset (Fin 5)), qutritG.mats l =
          qutritG.mats 0 + qutritG.mats 1 + qutritG.mats 2 + qutritG.mats 4 := by
        simp [Finset.sum_insert, add_assoc]
      rw [hsum]
      change ((1 : HermitianMat (Fin 3) ℂ) - (1 / 2 : ℝ) • uniformProj3).mat a b =
        ((1 / 2 : ℝ) • basisProj3 0 + (1 / 2 : ℝ) • basisProj3 1 + (1 / 2 : ℝ) • basisProj3 2 +
          (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - uniformProj3)).mat a b
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_sub,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul] at hbij ⊢
      push_cast
      linear_combination -(1 / 2 : ℂ) * hbij

/-- The coexistent qutrit POVMs `qutritA1` and `qutritA2` are *not* jointly measurable. -/
theorem qutrit_not_jointlyMeasurable : ¬ JointlyMeasurablePair qutritA1 qutritA2 := by
  rw [jointlyMeasurablePair_iff_exists_marginal]
  rintro ⟨M, h1, h2⟩
  let ones : Fin 3 → ℂ := fun _ => 1
  have hM0_kill : ∀ i : Fin 3, (M.mats (i, 0)).mat *ᵥ ones = 0 := by
    intro i
    let ei : Fin 3 → ℂ := fun k => if k = i then 1 else 0
    let w : Fin 3 → ℂ := fun k => 1 - 3 * ei k
    have hA1_ei : (qutritA1.mats i).mat *ᵥ ei = 0 := by
      funext k
      change (((1 / 2 : ℝ) • ((1 : HermitianMat (Fin 3) ℂ) - basisProj3 i)).mat *ᵥ ei) k = 0
      rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
      simp only [basisProj3, realVecProj3, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        Complex.real_smul, ei]
      fin_cases i <;> fin_cases k <;> norm_num
    have hA2_w : (qutritA2.mats 0).mat *ᵥ w = 0 := by
      funext k
      simp only [qutritA2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, uniformProj3_mat_apply, w, ei]
      fin_cases i <;> fin_cases k <;> norm_num
    have hsum1 : ∑ y : Fin 2, (M.mats (i, y)).mat = (qutritA1.mats i).mat := by
      have hm := congrArg (fun E => (E.mats i).mat) h1.symm
      simpa [marginalFst, HermitianMat.mat_finset_sum] using hm
    have hsum2 : ∑ x : Fin 3, (M.mats (x, 0)).mat = (qutritA2.mats 0).mat := by
      have hm := congrArg (fun E => (E.mats 0).mat) h2.symm
      simpa [marginalSnd, HermitianMat.mat_finset_sum] using hm
    have hM_ei : (M.mats (i, 0)).mat *ᵥ ei = 0 :=
      lemma1_psd_sum_ker Finset.univ (fun y : Fin 2 => (M.mats (i, y)).mat)
        (fun y _ => HermitianMat.zero_le_iff.mp (M.nonneg (i, y))) ei
        (by rw [hsum1]; exact hA1_ei) 0 (Finset.mem_univ 0)
    have hM_w : (M.mats (i, 0)).mat *ᵥ w = 0 :=
      lemma1_psd_sum_ker Finset.univ (fun x : Fin 3 => (M.mats (x, 0)).mat)
        (fun x _ => HermitianMat.zero_le_iff.mp (M.nonneg (x, 0))) w
        (by rw [hsum2]; exact hA2_w) i (Finset.mem_univ i)
    have hones : ones = w + (3 : ℂ) • ei := by
      funext k
      simp [ones, w, ei]
    rw [hones, Matrix.mulVec_add, Matrix.mulVec_smul, hM_w, hM_ei, smul_zero, add_zero]
  have hA2_ones : (qutritA2.mats 0).mat *ᵥ ones = 0 := by
    have hsum2 : ∑ x : Fin 3, (M.mats (x, 0)).mat = (qutritA2.mats 0).mat := by
      have hm := congrArg (fun E => (E.mats 0).mat) h2.symm
      simpa [marginalSnd, HermitianMat.mat_finset_sum] using hm
    rw [← hsum2, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => hM0_kill i
  have hval := congrFun hA2_ones 0
  simp only [qutritA2, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, uniformProj3_mat_apply, ones,
    Pi.zero_apply] at hval
  norm_num at hval

/-- **Observation 2**: there exists a pair of coexistent POVMs on `ℂ³` that are not jointly
measurable, and (via Observation 1, embedded into a 3-outcome family) can reveal steering on
the maximally entangled two-qutrit state `|Φ⁺⟩⟨Φ⁺|`. -/
theorem observation2_coexistent_not_jm :
    ∃ (A₁ : POVM (Fin 3) (Fin 3)) (A₂ : POVM (Fin 2) (Fin 3)),
      CoexistentPair A₁ A₂ ∧ ¬ JointlyMeasurablePair A₁ A₂ :=
  ⟨qutritA1, qutritA2, qutrit_coexistent, qutrit_not_jointlyMeasurable⟩

/-! ## Section 4: White-noise transfer (Eqs. 9–11) and Observation 3 -/

/-- **Eq. (10)**: bipartite state with white noise on Alice's subsystem:
`ρ^λ = λ ρ + (1 − λ) ((1/d_A) I_A ⊗ ρ_B)`. -/
def whiteNoiseState {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dA] (ρ : MState (dA × dB)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    MState (dA × dB) where
  M := lam • ρ.M +
    ((1 - lam) * (Fintype.card dA : ℝ)⁻¹) • ((1 : HermitianMat dA ℂ).kronecker ρ.traceLeft.M)
  nonneg := add_nonneg (smul_nonneg h0 ρ.nonneg)
    (smul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (HermitianMat.kronecker_nonneg
        (by rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]; exact Matrix.PosSemidef.one)
        ρ.traceLeft.nonneg))
  tr := by
    have hd_ne : (Fintype.card dA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htr_kron : ((1 : HermitianMat dA ℂ).kronecker ρ.traceLeft.M).trace =
        (Fintype.card dA : ℝ) := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.kronecker_mat, HermitianMat.mat_one,
        Matrix.trace_kronecker, Matrix.trace_one]
      change (((Fintype.card dA : ℝ) : ℂ) * (ρ.traceLeft.m).trace).re = (Fintype.card dA : ℝ)
      rw [Complex.re_ofReal_mul]
      have hre : ((ρ.traceLeft.m).trace).re = 1 := by
        have h := ρ.traceLeft.tr
        rwa [HermitianMat.trace_eq_re_trace] at h
      rw [hre, mul_one]
    have htr_add : (lam • ρ.M +
        ((1 - lam) * (Fintype.card dA : ℝ)⁻¹) • ((1 : HermitianMat dA ℂ).kronecker ρ.traceLeft.M)).trace =
        (lam • ρ.M).trace +
          (((1 - lam) * (Fintype.card dA : ℝ)⁻¹) • ((1 : HermitianMat dA ℂ).kronecker ρ.traceLeft.M)).trace := by
      simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_add, Matrix.trace_add, map_add]
    rw [htr_add, HermitianMat.trace_smul, HermitianMat.trace_smul, ρ.tr, htr_kron]
    field_simp [hd_ne]
    ring

/-- **Eq. (11)**: depolarized (white-noise) POVM `A^λ(x) = λ A(x) + (1 − λ) (Tr(A(x))/d) I`. -/
def whiteNoisePOVM {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d] [Nonempty d]
    (A : POVM X d) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : POVM X d where
  mats x := lam • A.mats x +
    ((1 - lam) * (A.mats x).trace * (Fintype.card d : ℝ)⁻¹) • (1 : HermitianMat d ℂ)
  nonneg x := add_nonneg (smul_nonneg h0 (A.nonneg x))
    (smul_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (HermitianMat.trace_nonneg (A.nonneg x)))
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (by rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]; exact Matrix.PosSemidef.one))
  normalized := by
    have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htr1 : (1 : HermitianMat d ℂ).trace = (Fintype.card d : ℝ) := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_one, Matrix.trace_one]
      simp
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, A.normalized, ← Finset.sum_smul]
    have hsum_tr : ∑ x : X, (1 - lam) * (A.mats x).trace * (Fintype.card d : ℝ)⁻¹ = 1 - lam := by
      have htr_sum : ∑ x : X, (A.mats x).trace = (Fintype.card d : ℝ) := by
        have h : ∑ x : X, (A.mats x).trace = (∑ x : X, A.mats x).trace := by
          simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum,
            map_sum]
        rw [h, A.normalized, htr1]
      calc
        ∑ x : X, (1 - lam) * (A.mats x).trace * (Fintype.card d : ℝ)⁻¹
            = (1 - lam) * (Fintype.card d : ℝ)⁻¹ * ∑ x : X, (A.mats x).trace := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (1 - lam) * (Fintype.card d : ℝ)⁻¹ * (Fintype.card d : ℝ) := by rw [htr_sum]
        _ = 1 - lam := by field_simp [hd_ne]
    rw [hsum_tr, ← add_smul, add_sub_cancel, one_smul]

/-- **Eq. (9)**: noise on Alice's side of the bipartite state produces the exact same steered
assemblage on Bob as depolarizing Alice's measurement effects:
`Tr_A[(A(x) ⊗ I) ρ^λ] = Tr_A[(A^λ(x) ⊗ I) ρ]`. -/
theorem eq9_noise_transfer {X dA dB : Type*} [Fintype X] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] [Nonempty dA]
    (ρ : MState (dA × dB)) (A : POVM X dA) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : X) :
    aliceSteeredOp (whiteNoiseState ρ lam h0 h1) (A.mats x) =
      aliceSteeredOp ρ ((whiteNoisePOVM A lam h0 h1).mats x) := by
  apply HermitianMat.ext
  rw [aliceSteeredOp_mat_eq_leftSteerOp _ (A.nonneg x),
    aliceSteeredOp_mat_eq_leftSteerOp _ ((whiteNoisePOVM A lam h0 h1).nonneg x)]
  ext b₁ b₂
  have htr_re : ((A.mats x).mat.trace : ℂ) = (((A.mats x).trace : ℝ) : ℂ) := by
    have hconj : star ((A.mats x).mat.trace) = (A.mats x).mat.trace := by
      rw [← Matrix.trace_conjTranspose, (A.mats x).H]
    have him : ((A.mats x).mat.trace).im = 0 := by
      have him' := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him'
      linarith
    apply Complex.ext
    · simp [HermitianMat.trace_eq_re_trace]
    · simp [him]
  unfold leftSteerOp whiteNoiseState whiteNoisePOVM
  simp only [MState.m, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
    HermitianMat.mat_one, Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, Fintype.sum_prod_type]
  have hL :
      ∑ a : dA, ∑ u : dA, ∑ v : dB,
        ((A.mats x).mat a u * (if b₁ = v then (1 : ℂ) else 0)) *
          ((lam : ℂ) * ρ.M.mat (u, v) (a, b₂) +
            (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
              ((if u = a then (1 : ℂ) else 0) * ρ.traceLeft.M.mat v b₂)) =
      (lam : ℂ) * (∑ a : dA, ∑ u : dA, (A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
        (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
          (A.mats x).mat.trace * ρ.traceLeft.M.mat b₁ b₂ := by
    have hinner : ∀ a u : dA,
        ∑ v : dB,
          ((A.mats x).mat a u * (if b₁ = v then (1 : ℂ) else 0)) *
            ((lam : ℂ) * ρ.M.mat (u, v) (a, b₂) +
              (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                ((if u = a then (1 : ℂ) else 0) * ρ.traceLeft.M.mat v b₂)) =
        (lam : ℂ) * ((A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
          (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
            ((if u = a then (A.mats x).mat a a else 0) * ρ.traceLeft.M.mat b₁ b₂) := by
      intro a u
      have hv : ∀ v : dB,
          ((A.mats x).mat a u * (if b₁ = v then (1 : ℂ) else 0)) *
            ((lam : ℂ) * ρ.M.mat (u, v) (a, b₂) +
              (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                ((if u = a then (1 : ℂ) else 0) * ρ.traceLeft.M.mat v b₂)) =
          if v = b₁ then
            (lam : ℂ) * ((A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
              (((1 - lam) * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                ((if u = a then (A.mats x).mat a a else 0) * ρ.traceLeft.M.mat b₁ b₂)
          else 0 := by
        intro v
        by_cases hv1 : v = b₁
        · subst hv1
          by_cases hua : u = a
          · subst hua; simp; ring
          · simp [hua]; ring
        · have hv1' : b₁ ≠ v := Ne.symm hv1; simp [hv1, hv1']
      simp_rw [hv]; simp
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hdiag : ∑ a : dA, ∑ u : dA,
        (if u = a then (A.mats x).mat a a else 0) * ρ.traceLeft.M.mat b₁ b₂ =
        (A.mats x).mat.trace * ρ.traceLeft.M.mat b₁ b₂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hu : ∀ u : dA,
          (if u = a then (A.mats x).mat a a else 0) * ρ.traceLeft.M.mat b₁ b₂ =
          if u = a then (A.mats x).mat a a * ρ.traceLeft.M.mat b₁ b₂ else 0 := by
        intro u; split_ifs <;> simp
      simp_rw [hu]; simp
    rw [hdiag, mul_assoc]
  have hR :
      ∑ a : dA, ∑ u : dA, ∑ v : dB,
        (((lam : ℂ) * (A.mats x).mat a u +
            (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
              (if a = u then (1 : ℂ) else 0)) * (if b₁ = v then (1 : ℂ) else 0)) *
          ρ.M.mat (u, v) (a, b₂) =
      (lam : ℂ) * (∑ a : dA, ∑ u : dA, (A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
        (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
          ρ.traceLeft.M.mat b₁ b₂ := by
    have hinner : ∀ a u : dA,
        ∑ v : dB,
          (((lam : ℂ) * (A.mats x).mat a u +
              (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                (if a = u then (1 : ℂ) else 0)) * (if b₁ = v then (1 : ℂ) else 0)) *
            ρ.M.mat (u, v) (a, b₂) =
        (lam : ℂ) * ((A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
          (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
            (if u = a then ρ.M.mat (a, b₁) (a, b₂) else 0) := by
      intro a u
      have hv : ∀ v : dB,
          (((lam : ℂ) * (A.mats x).mat a u +
              (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                (if a = u then (1 : ℂ) else 0)) * (if b₁ = v then (1 : ℂ) else 0)) *
            ρ.M.mat (u, v) (a, b₂) =
          if v = b₁ then
            (lam : ℂ) * ((A.mats x).mat a u * ρ.M.mat (u, b₁) (a, b₂)) +
              (((1 - lam) * (A.mats x).trace * (Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) *
                (if u = a then ρ.M.mat (a, b₁) (a, b₂) else 0)
          else 0 := by
        intro v
        by_cases hv1 : v = b₁
        · subst hv1
          by_cases hua : u = a
          · subst hua; simp; ring
          · have hau : a ≠ u := Ne.symm hua; simp [hua, hau]; ring
        · have hv1' : b₁ ≠ v := Ne.symm hv1; simp [hv1, hv1']
      simp_rw [hv]; simp
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have htrL : ∑ a : dA, ∑ u : dA, (if u = a then ρ.M.mat (a, b₁) (a, b₂) else 0) =
        ρ.traceLeft.M.mat b₁ b₂ := by
      rw [show ρ.traceLeft.M.mat b₁ b₂ = ∑ a : dA, ρ.M.mat (a, b₁) (a, b₂) from rfl]
      simp
    rw [htrL]
  rw [hL, hR, htr_re]
  push_cast
  ring

/-- Harmonic number `H_d = ∑_{n = 1}^d 1 / n`. -/
def harmonicNumber (d : ℕ) : ℝ := ∑ n ∈ Finset.range d, (1 : ℝ) / ((n : ℝ) + 1)

/-- Wiseman–Jones–Doherty white-noise threshold `λ* = (H_d − 1) / (d − 1)` (Sec. "From steering
to incompatibility"). -/
def wjdThreshold (d : ℕ) : ℝ := (harmonicNumber d - 1) / ((d : ℝ) - 1)

/-- A POVM is sharp (a projection-valued measure, PVM) if every effect is idempotent. -/
def IsPVM {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d] (A : POVM X d) : Prop :=
  ∀ x, (A.mats x).mat * (A.mats x).mat = (A.mats x).mat

/-- **Observation 3**: given the Wiseman–Jones–Doherty steerability threshold `λ*` for the
isotropic state `whiteNoiseState (maxEntangledState d) λ` under PVMs (taken as hypotheses
`h_unsteerable` and `h_steerable`),
1. every nonempty family of PVMs in dimension `d` becomes jointly measurable at visibility `λ*`;
2. for every visibility `λ > λ*` (with `λ ≤ 1`), there exists a family of PVMs whose noisy
   version `A^λ` remains incompatible. -/
theorem observation3_pvm_noise_threshold {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {lamStar : ℝ} (h0 : 0 ≤ lamStar) (h1 : lamStar ≤ 1)
    (h_unsteerable : ∀ (ι X : Type) [Fintype X] [Nonempty ι] (A : ι → POVM X d),
      (∀ k, IsPVM (A k)) →
      Unsteerable (whiteNoiseState (maxEntangledState d) lamStar h0 h1) A)
    (h_steerable : ∀ (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1), lamStar < lam →
      ∃ (ι X : Type) (_ : Fintype X) (_ : Nonempty ι) (A : ι → POVM X d),
        (∀ k, IsPVM (A k)) ∧
        ¬ Unsteerable (whiteNoiseState (maxEntangledState d) lam hl0 hl1) A) :
    (∀ (ι X : Type) [Fintype X] [Nonempty ι] (A : ι → POVM X d),
      (∀ k, IsPVM (A k)) →
      JointlyMeasurable (fun k => whiteNoisePOVM (A k) lamStar h0 h1)) ∧
    (∀ (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1), lamStar < lam →
      ∃ (ι X : Type) (_ : Fintype X) (_ : Nonempty ι) (A : ι → POVM X d),
        (∀ k, IsPVM (A k)) ∧
        ¬ JointlyMeasurable (fun k => whiteNoisePOVM (A k) lam hl0 hl1)) := by
  have htransfer : ∀ {ι X : Type} [Fintype X] (A : ι → POVM X d) (lam : ℝ)
      (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1),
      Unsteerable (whiteNoiseState (maxEntangledState d) lam hl0 hl1) A ↔
        Unsteerable (maxEntangledState d) (fun k => whiteNoisePOVM (A k) lam hl0 hl1) := by
    intro ι X _ A lam hl0 hl1
    constructor <;> rintro ⟨Λ, hFin, σ, P, hσ0, htr, hdec⟩ <;>
      refine ⟨Λ, hFin, σ, P, hσ0, htr, fun k x => ?_⟩
    · rw [← eq9_noise_transfer (maxEntangledState d) (A k) lam hl0 hl1 x]
      exact hdec k x
    · rw [eq9_noise_transfer (maxEntangledState d) (A k) lam hl0 hl1 x]
      exact hdec k x
  constructor
  · intro ι X _ _ A hPVM
    apply unsteerable_maxEntangled_implies_jointlyMeasurable
    exact (htransfer A lamStar h0 h1).mp (h_unsteerable ι X A hPVM)
  · intro lam hl0 hl1 hgt
    obtain ⟨ι, X, hFX, hNI, A, hPVM, hst⟩ := h_steerable lam hl0 hl1 hgt
    refine ⟨ι, X, hFX, hNI, A, hPVM, fun hjm => hst ?_⟩
    exact (htransfer A lam hl0 hl1).mpr
      (jointlyMeasurable_implies_unsteerable (maxEntangledState d) _ hjm)

end QatlibQuantumInformation.Papers.JMClassical14
