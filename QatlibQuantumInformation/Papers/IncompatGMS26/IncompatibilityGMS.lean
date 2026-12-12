module

public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import QatlibQuantumInformation.Papers.MargSurgJM20.MarginalSurgeryJM

@[expose] public section

/-!
# Measurement Incompatibility and Genuine Multipartite Steering

This module formalizes L. E. A. Porto, L. Tendick, D. Cavalcanti, R. Uola, and M. T. Quintino,
*Can every set of incompatible measurements lead to genuine multipartite steering?*
(arXiv:2603.25345v1, 2026):

* **End Matter Lemmas 1–4**:
  - `lemma1_psd_sum_ker`: if `A = ∑ B_k` with `B_k ≥ 0` and `A v = 0`, then `B_k v = 0` for all `k`.
  - `lemma2_psd_sum_unitary_right_inv`: if `A = ∑ B_k` with `B_k ≥ 0`, `U` unitary, and `A U = A`,
    then `B_k U = B_k` and `U† B_k U = B_k` for all `k`.
  - `lemma3_full_schmidt_positive_left_inverse`: for any pure state `ψ` of full Schmidt rank `d₁`
    across `1 | 2…n`, the steering map `Γ_ψ(M) = Tr₁((M ⊗ I) |ψ⟩⟨ψ|)` admits an explicit positive
    linear left inverse `Λ_ψ(N) = B Nᵀ B†`.
  - `lemma4_perm_invariant_product_is_tensor_power`: any `n`-party (`n ≥ 2`) normalized matrix
    that factorizes across a nontrivial bipartition `K₁ ⊔ K₂` and is invariant under all party
    permutations is necessarily a symmetric tensor power `σ^{⊗ n}`.
* **Theorem 1 (One-sided DI equivalence)**:
  For any full-Schmidt-rank pure state `ψ` invariant under permutations of the `m ≥ 2` trusted
  parties (explicitly instantiated on `GHZ` and `W` states), a set of measurements `{A_{a|x}}` is
  jointly measurable if and only if the steered assemblage `Tr₁((A_{a|x} ⊗ I)|ψ⟩⟨ψ|)` does NOT
  exhibit genuine multipartite steering (Eq. (13)).
* **Theorem 2 (Multiple-sided DI separation)**:
  The noisy Pauli `X, Y` measurements `M_{±|x} = (I ± 2^{-1/4} σ_x) / 2` are provably incompatible
  (`¬ JointlyMeasurable`), yet admit the explicit `4 × 4` positive semidefinite decomposition
  Eqs. (14)–(16) (`G_{a₀,a₁,b|y} ≥ 0`, `H_{b₀,b₁,a|x} ≥ 0`) ensuring that for every tripartite
  (and hence every `n`-partite, `k ≥ 2` untrusted-party) state `ρ`, the steered assemblage never
  exhibits genuine multipartite steering.
* **Theorem 3 (Two-sided DI characterization)**:
  Two measurement sets `{A_{a|x}}` and `{B_{b|y}}` admit the operator decomposition Eq. (11) if
  and only if for every tripartite state `ρ_{ABC}` (and every `n`-partite state by merging parties
  `3…n`), the steered assemblage `Tr_{AB}((A_{a|x} ⊗ B_{b|y} ⊗ I) ρ)` does NOT exhibit genuine
  multipartite steering (Eq. (9)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.IncompatGMS26

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.MargSurgJM20

/-! ## Section 1: End Matter Lemmas 1–4 -/

/-- **End Matter Lemma 1 (Kernel inclusion for PSD sums)**:
If `A = ∑ k ∈ s, B k` where each `B k : Matrix d d ℂ` is positive semidefinite, and `A *ᵥ v = 0`,
then `B k *ᵥ v = 0` for every `k ∈ s`. -/
theorem lemma1_psd_sum_ker {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (B : ι → Matrix d d ℂ) (hB : ∀ k ∈ s, (B k).PosSemidef)
    (v : d → ℂ) (hAv : (∑ k ∈ s, B k) *ᵥ v = 0) :
    ∀ k ∈ s, B k *ᵥ v = 0 := by
  have hsum_quad : ∑ k ∈ s, star v ⬝ᵥ (B k *ᵥ v) = 0 := by
    have h1 : star v ⬝ᵥ ((∑ k ∈ s, B k) *ᵥ v) = 0 := by rw [hAv, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at h1
    exact h1
  have hre_nonneg : ∀ k ∈ s, 0 ≤ (star v ⬝ᵥ (B k *ᵥ v)).re := fun k hk =>
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB k hk)).2 v)).1
  have him_zero : ∀ k ∈ s, (star v ⬝ᵥ (B k *ᵥ v)).im = 0 := fun k hk =>
    ((Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB k hk)).2 v)).2).symm
  have hre_sum : ∑ k ∈ s, (star v ⬝ᵥ (B k *ᵥ v)).re = 0 := by
    have := congrArg Complex.re hsum_quad
    rwa [Complex.re_sum, Complex.zero_re] at this
  have hre_each : ∀ k ∈ s, (star v ⬝ᵥ (B k *ᵥ v)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hre_nonneg).mp hre_sum
  intro k hk
  have hquad0 : star v ⬝ᵥ (B k *ᵥ v) = 0 :=
    Complex.ext (by simp [hre_each k hk]) (by simp [him_zero k hk])
  -- Use HermitianMat square root `S = √(B k)`: `‖S v‖² = v† B_k v = 0 ⇒ S v = 0 ⇒ B_k v = S (S v) = 0`.
  let BH : HermitianMat d ℂ := ⟨B k, (hB k hk).isHermitian⟩
  have hBH_nn : 0 ≤ BH := HermitianMat.zero_le_iff.mpr (hB k hk)
  let S : Matrix d d ℂ := BH.sqrt.mat
  have hS_sq : S * S = B k := HermitianMat.sqrt_sq hBH_nn
  have hS_H : Sᴴ = S := BH.sqrt.H
  have hSv_sq : ∑ i : d, ‖(S *ᵥ v) i‖ ^ 2 = 0 := by
    have hdot : star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = 0 := by
      have h1 : star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = star v ⬝ᵥ ((Sᴴ * S) *ᵥ v) := by
        calc star (S *ᵥ v) ⬝ᵥ (S *ᵥ v)
            = (star v ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ v) := by rw [Matrix.star_mulVec]
          _ = star v ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
          _ = star v ⬝ᵥ ((Sᴴ * S) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      rw [h1, hS_H, hS_sq, hquad0]
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ i : d, (star ((S *ᵥ v) i) * (S *ᵥ v) i).re = ‖(S *ᵥ v) i‖ ^ 2 := by
      intro i
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm] at hre
    exact hre
  have hSv0 : S *ᵥ v = 0 := by
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(S *ᵥ v) i‖)).mp hSv_sq
    funext i
    have hi : ‖(S *ᵥ v) i‖ = 0 := sq_eq_zero_iff.mp (heach i (Finset.mem_univ i))
    exact norm_eq_zero.mp hi
  calc B k *ᵥ v = (S * S) *ᵥ v := by rw [hS_sq]
    _ = S *ᵥ (S *ᵥ v) := (Matrix.mulVec_mulVec v S S).symm
    _ = 0 := by rw [hSv0, Matrix.mulVec_zero]

/-- **End Matter Lemma 2 (Unitary right-invariance for PSD sums)**:
If `A = ∑ k ∈ s, B k` with `B k ≥ 0`, `U : Matrix d d ℂ`, and `A * U = A`, then `B k * U = B k`
(and if `U` is unitary, `Uᴴ * B k * U = B k`) for every `k ∈ s`. -/
theorem lemma2_psd_sum_unitary_right_inv {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (B : ι → Matrix d d ℂ) (hB : ∀ k ∈ s, (B k).PosSemidef)
    (U : Matrix.unitaryGroup d ℂ) (hAU : (∑ k ∈ s, B k) * U.1 = ∑ k ∈ s, B k) :
    ∀ k ∈ s, B k * U.1 = B k ∧ U.1ᴴ * B k * U.1 = B k := by
  intro k hk
  have hright : B k * U.1 = B k := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let e : d → ℂ := Pi.single j 1
    have hAv : (∑ l ∈ s, B l) *ᵥ (e - U.1 *ᵥ e) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAU, sub_self]
    have hBv := lemma1_psd_sum_ker s B hB (e - U.1 *ᵥ e) hAv k hk
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hBv
    exact hBv.symm
  have hU_left : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hleft : U.1ᴴ * B k = B k := by
    have h := congrArg Matrix.conjTranspose hright
    rw [Matrix.conjTranspose_mul, (hB k hk).isHermitian] at h
    -- `Uᴴ * B_k = B_k` follows by multiplying `h` on the left by `Uᴴ`? Wait:
    -- `h : Uᴴ * B_k = B_k` IS ALREADY `h`!
    exact h
  refine ⟨hright, ?_⟩
  rw [Matrix.mul_assoc, hright, hleft]

/-- Steering map `Γ_ψ(M) = Tr₁((M ⊗ I) |ψ⟩⟨ψ|)` for a bipartite pure state `ψ : d₁ × d₂ → ℂ`. -/
def steerMap {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (ψ : d₁ × d₂ → ℂ) (M : Matrix d₁ d₁ ℂ) : Matrix d₂ d₂ ℂ :=
  Matrix.of fun b₁ b₂ =>
    ∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * ψ (a₂, b₁) * star (ψ (a₁, b₂))

/-- Explicit left inverse `Λ_ψ(N) = B * Nᵀ * Bᴴ` for a full-Schmidt-rank pure state
`|ψ⟩ = ∑_i √(p_i) |φ_i⟩ ⊗ |ζ_i⟩` (End Matter Lemma 3). -/
def schmidtLeftInvMat {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (p : d₁ → ℝ) (φ : d₁ → d₁ → ℂ) (ζ : d₁ → d₂ → ℂ) : Matrix d₁ d₂ ℂ :=
  Matrix.of fun a b =>
    ∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i a * ζ i b

/-- Positive linear left inverse `Λ_ψ(N) = B * Nᵀ * Bᴴ` of `Γ_ψ` (End Matter Lemma 3). -/
def schmidtLeftInv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (p : d₁ → ℝ) (φ : d₁ → d₁ → ℂ) (ζ : d₁ → d₂ → ℂ) (N : Matrix d₂ d₂ ℂ) : Matrix d₁ d₁ ℂ :=
  let B := schmidtLeftInvMat p φ ζ
  B * N.transpose * Bᴴ

/-- Matrix transpose preserves positive semidefiniteness. -/
theorem posSemidef_transpose {d : Type*} [Fintype d] [DecidableEq d]
    {N : Matrix d d ℂ} (hN : N.PosSemidef) : N.transpose.PosSemidef := by
  let NH : HermitianMat d ℂ := ⟨N, hN.isHermitian⟩
  have hNH : 0 ≤ NH := HermitianMat.zero_le_iff.mpr hN
  exact HermitianMat.zero_le_iff.mp (transposeHerm_nonneg hNH)

/-- **End Matter Lemma 3 (Positive linear left inverse of full-Schmidt-rank steering map)**:
Let `|ψ⟩ = ∑_{i : d₁} √(p_i) |φ_i⟩ ⊗ |ζ_i⟩` have full Schmidt rank `d₁` (`p_i > 0`, orthonormal
basis `{φ_i}` of `ℂ^{d₁}`, orthonormal vectors `{ζ_i}` in `ℂ^{d₂}`). Then `Λ_ψ(N) = B Nᵀ Bᴴ`:
1. is positive (`N.PosSemidef → (Λ_ψ N).PosSemidef`);
2. is linear (`Λ_ψ (c₁ N₁ + c₂ N₂) = c₁ Λ_ψ N₁ + c₂ Λ_ψ N₂`);
3. is an exact left inverse of `Γ_ψ`: `Λ_ψ (Γ_ψ M) = M` for every `M : Matrix d₁ d₁ ℂ`. -/
theorem lemma3_full_schmidt_positive_left_inverse {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (p : d₁ → ℝ) (hp : ∀ i, 0 < p i)
    (φ : d₁ → d₁ → ℂ) (ζ : d₁ → d₂ → ℂ)
    (hφ_comp : ∀ a₁ a₂ : d₁, ∑ i : d₁, φ i a₁ * star (φ i a₂) = if a₁ = a₂ then 1 else 0)
    (hζ_orth : ∀ i j : d₁, ∑ b : d₂, star (ζ i b) * ζ j b = if i = j then 1 else 0) :
    let ψ : d₁ × d₂ → ℂ := fun ab => ∑ i : d₁, (Real.sqrt (p i) : ℂ) * φ i ab.1 * ζ i ab.2
    (∀ N : Matrix d₂ d₂ ℂ, N.PosSemidef → (schmidtLeftInv p φ ζ N).PosSemidef) ∧
    (∀ (c₁ c₂ : ℂ) (N₁ N₂ : Matrix d₂ d₂ ℂ),
      schmidtLeftInv p φ ζ (c₁ • N₁ + c₂ • N₂) =
        c₁ • schmidtLeftInv p φ ζ N₁ + c₂ • schmidtLeftInv p φ ζ N₂) ∧
    (∀ M : Matrix d₁ d₁ ℂ, schmidtLeftInv p φ ζ (steerMap ψ M) = M) := by
  intro ψ
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    unfold schmidtLeftInv
    exact (posSemidef_transpose hN).mul_mul_conjTranspose_same _
  · intro c₁ c₂ N₁ N₂
    unfold schmidtLeftInv
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · intro M
    unfold schmidtLeftInv schmidtLeftInvMat steerMap
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    -- Step 1: evaluate the inner sum over `b₂` using `hζ_orth`, collapsing `i₂` and `i₃`!
    -- More directly: compute `(B * (steerMap ψ M)ᵀ) x b₁` first? Even cleaner: expand `ψ` and
    -- factor the four independent sums `(b₁, b₂, a₁, a₂)`!
    have hB_steer_Bt : ∀ (b₁ b₂ : d₂),
        (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * ψ (a₂, b₁) * star (ψ (a₁, b₂))) =
        ∑ k : d₁, ∑ l : d₁,
          ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
          (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
          (ζ k b₁ * star (ζ l b₂)) := by
      intro b₁ b₂
      dsimp only [ψ]
      have hexp : ∀ a₁ a₂ : d₁,
          M a₁ a₂ * (∑ k : d₁, (Real.sqrt (p k) : ℂ) * φ k a₂ * ζ k b₁) *
            star (∑ l : d₁, (Real.sqrt (p l) : ℂ) * φ l a₁ * ζ l b₂) =
          ∑ k : d₁, ∑ l : d₁,
            ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
            (M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
            (ζ k b₁ * star (ζ l b₂)) := by
        intro a₁ a₂
        rw [Finset.mul_sum, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans (∑ a₂ : d₁, ∑ k : d₁, ∑ l : d₁, ∑ a₁ : d₁,
        ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
        (M a₁ a₂ * φ k a₂ * star (φ l a₁)) * (ζ k b₁ * star (ζ l b₂)))
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    -- Wait: in `B * Nᵀ * Bᴴ`, the entry is `∑ b₂, (∑ b₁, B x b₁ * N b₂ b₁) * star (B y b₂)`.
    -- Let's evaluate `∑ b₁, B x b₁ * (∑ b₂, N b₂ b₁ * star (B y b₂))` using `hζ_orth`!
    have hζ_conj : ∀ i j : d₁, ∑ b : d₂, ζ i b * star (ζ j b) = if i = j then 1 else 0 := by
      intro i j
      have h := hζ_orth j i
      have hcomm : ∑ b : d₂, ζ i b * star (ζ j b) = ∑ b : d₂, star (ζ j b) * ζ i b :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hcomm, h]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    -- Compute `∑ b₁, B x b₁ * (ζ k b₂ * star (ζ l b₁))` and `∑ b₂, star (B y b₂) * ζ k b₂`!
    have hsum_b1 : ∀ l : d₁,
        ∑ b₁ : d₂, (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) * star (ζ l b₁) =
        ((Real.sqrt (p l))⁻¹ : ℂ) * φ l x := by
      intro l
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i : d₁,
          ∑ b₁ : d₂, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁ * star (ζ l b₁) =
          if i = l then ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x else 0 := by
        intro i
        have h1 : ∀ b₁ : d₂, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁ * star (ζ l b₁) =
            (((Real.sqrt (p i))⁻¹ : ℂ) * φ i x) * (ζ i b₁ * star (ζ l b₁)) := fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum, hζ_conj i l]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    have hsum_b2 : ∀ k : d₁,
        ∑ b₂ : d₂, ζ k b₂ *
          (∑ j : d₁, star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂)) =
        ((Real.sqrt (p k))⁻¹ : ℂ) * star (φ k y) := by
      intro k
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : d₁,
          ∑ b₂ : d₂, ζ k b₂ * (star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂)) =
          if k = j then star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) else 0 := by
        intro j
        have h1 : ∀ b₂ : d₂,
            ζ k b₂ * (star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂)) =
            (ζ k b₂ * star (ζ j b₂)) * (star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y)) :=
          fun _ => by ring
        simp_rw [h1, ← Finset.sum_mul, hζ_conj k j]
        split_ifs <;> simp
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.star_def, map_inv₀,
        Complex.conj_ofReal]
    simp_rw [hB_steer_Bt]
    have hpull :
        ∑ b₂ : d₂,
          (∑ b₁ : d₂,
            (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
            (∑ k : d₁, ∑ l : d₁,
              ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
              (ζ k b₂ * star (ζ l b₁)))) *
          (∑ j : d₁, star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂)) =
        ∑ k : d₁, ∑ l : d₁,
          (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
          (φ l x * star (φ k y)) := by
      have hinner : ∀ b₂ : d₂,
          ∑ b₁ : d₂,
            (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
            (∑ k : d₁, ∑ l : d₁,
              ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
              (ζ k b₂ * star (ζ l b₁))) =
          ∑ k : d₁, ∑ l : d₁,
            ((Real.sqrt (p k) : ℂ) *
            (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
            φ l x) * ζ k b₂ := by
        intro b₂
        have hdist : ∀ b₁ : d₂,
            (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
            (∑ k : d₁, ∑ l : d₁,
              ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
              (ζ k b₂ * star (ζ l b₁))) =
            ∑ k : d₁, ∑ l : d₁,
              (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
              (((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
                (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
                (ζ k b₂ * star (ζ l b₁))) := by
          intro b₁
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl (fun b₁ _ => hdist b₁)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hfac : ∀ b₁ : d₂,
            (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
            (((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
              (ζ k b₂ * star (ζ l b₁))) =
            (((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * ζ k b₂) *
            ((∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) * star (ζ l b₁)) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun b₁ _ => hfac b₁), ← Finset.mul_sum, hsum_b1 l]
        have hpl_ne : (Real.sqrt (p l) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp l)).ne'
        have hcancel : (Real.sqrt (p l) : ℂ) * ((Real.sqrt (p l))⁻¹ : ℂ) = 1 :=
          mul_inv_cancel₀ hpl_ne
        calc
          ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
            (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * ζ k b₂ *
            (((Real.sqrt (p l))⁻¹ : ℂ) * φ l x)
            = ((Real.sqrt (p l) : ℂ) * ((Real.sqrt (p l))⁻¹ : ℂ)) *
              ((Real.sqrt (p k) : ℂ) *
                (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * φ l x * ζ k b₂) := by ring
          _ = (Real.sqrt (p k) : ℂ) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * φ l x * ζ k b₂ := by
              rw [hcancel, one_mul]
      have houter : ∀ b₂ : d₂,
          (∑ b₁ : d₂,
            (∑ i : d₁, ((Real.sqrt (p i))⁻¹ : ℂ) * φ i x * ζ i b₁) *
            (∑ k : d₁, ∑ l : d₁,
              ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p l) : ℂ)) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) *
              (ζ k b₂ * star (ζ l b₁)))) *
          (∑ j : d₁, star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂)) =
          ∑ k : d₁, ∑ l : d₁,
            ((Real.sqrt (p k) : ℂ) *
              (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * φ l x) *
            (ζ k b₂ * (∑ j : d₁, star ((Real.sqrt (p j))⁻¹ : ℂ) * star (φ j y) * star (ζ j b₂))) := by
        intro b₂
        rw [hinner b₂, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl (fun b₂ _ => houter b₂), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, hsum_b2 k]
      have hpk_ne : (Real.sqrt (p k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp k)).ne'
      have hcancel : (Real.sqrt (p k) : ℂ) * ((Real.sqrt (p k))⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ hpk_ne
      calc
        ((Real.sqrt (p k) : ℂ) *
          (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * φ l x) *
          (((Real.sqrt (p k))⁻¹ : ℂ) * star (φ k y))
          = ((Real.sqrt (p k) : ℂ) * ((Real.sqrt (p k))⁻¹ : ℂ)) *
            ((∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * (φ l x * star (φ k y))) := by
            ring
        _ = (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * (φ l x * star (φ k y)) := by
            rw [hcancel, one_mul]
    rw [hpull]
    -- Finally contract `k` and `l` via completeness `hφ_comp`!
    have hcontract :
        ∑ k : d₁, ∑ l : d₁,
          (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * (φ l x * star (φ k y)) =
        ∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ *
          (∑ k : d₁, φ k a₂ * star (φ k y)) * (∑ l : d₁, φ l x * star (φ l a₁)) := by
      have h1 : ∀ k l : d₁,
          (∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * φ k a₂ * star (φ l a₁)) * (φ l x * star (φ k y)) =
          ∑ a₁ : d₁, ∑ a₂ : d₁, M a₁ a₂ * (φ k a₂ * star (φ k y)) * (φ l x * star (φ l a₁)) := by
        intro k l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₂ _ => by ring
      simp_rw [h1]
      trans (∑ k : d₁, ∑ a₁ : d₁, ∑ a₂ : d₁, ∑ l : d₁,
        M a₁ a₂ * (φ k a₂ * star (φ k y)) * (φ l x * star (φ l a₁)))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hcontract]
    simp_rw [hφ_comp]
    simp

/-- Unitary permutation matrix `V_π` on `n`-party product space `(Fin n → d)` sending basis vector
`|x⟩ ↦ |x ∘ π⟩` (End Matter p. 8). -/
def permPartyUnitary {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (π : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n → d) ℂ :=
  ⟨Matrix.of fun x y => if x = y ∘ π then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ y : Fin n → d,
        (if x = y ∘ π then (1 : ℂ) else 0) * star (if z = y ∘ π then (1 : ℂ) else 0) =
        if y = x ∘ π.symm then (if x = z then 1 else 0) else 0 := by
      intro y
      have hiff : x = y ∘ π ↔ y = x ∘ π.symm := by
        constructor <;> intro h <;> funext i
        · have := congrFun h (π.symm i); simpa using this.symm
        · have := congrFun h (π i); simpa using this.symm
      by_cases hx : x = y ∘ π
      · have hy : y = x ∘ π.symm := hiff.mp hx
        have h1 : (if x = y ∘ π then (1 : ℂ) else 0) = 1 := by simp [hx]
        by_cases hxz : x = z
        · have hz : z = y ∘ π := hxz.symm.trans hx
          have h2 : (if z = y ∘ π then (1 : ℂ) else 0) = 1 := by simp [hz]
          have h3 : (if y = x ∘ π.symm then (if x = z then (1 : ℂ) else 0) else 0) = 1 := by
            simp [hy, hxz]
          rw [h1, h2, h3]; simp
        · have hz : z ≠ y ∘ π := fun h => hxz (hx.trans h.symm)
          have h2 : (if z = y ∘ π then (1 : ℂ) else 0) = 0 := by simp [hz]
          have h3 : (if y = x ∘ π.symm then (if x = z then (1 : ℂ) else 0) else 0) = 0 := by
            simp [hy, hxz]
          rw [h1, h2, h3]; simp
      · have hy : y ≠ x ∘ π.symm := fun h => hx (hiff.mpr h)
        have h1 : (if x = y ∘ π then (1 : ℂ) else 0) = 0 := by simp [hx]
        have h3 : (if y = x ∘ π.symm then (if x = z then (1 : ℂ) else 0) else 0) = 0 := by
          simp [hy]
        rw [h1, h3]; simp
    simp_rw [hterm]
    simp⟩

/-- Entrywise action of conjugation by `permPartyUnitary π`:
`(V_πᴴ * ρ * V_π) x y = ρ (x ∘ π) (y ∘ π)`. -/
theorem permPartyUnitary_conj_apply {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (π : Equiv.Perm (Fin n)) (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (x y : Fin n → d) :
    ((permPartyUnitary (d := d) π).1ᴴ * ρ * (permPartyUnitary (d := d) π).1) x y =
      ρ (x ∘ π) (y ∘ π) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permPartyUnitary, Matrix.of_apply]
  have h1 : ∀ z : Fin n → d,
      (∑ w : Fin n → d, star (if w = x ∘ π then (1 : ℂ) else 0) * ρ w z) *
        (if z = y ∘ π then (1 : ℂ) else 0) =
      if z = y ∘ π then ρ (x ∘ π) z else 0 := by
    intro z
    have hinner : ∑ w : Fin n → d, star (if w = x ∘ π then (1 : ℂ) else 0) * ρ w z =
        ρ (x ∘ π) z := by
      have hstep : ∀ w : Fin n → d,
          star (if w = x ∘ π then (1 : ℂ) else 0) * ρ w z =
          if w = x ∘ π then ρ (x ∘ π) z else 0 := by
        intro w; split_ifs with hw <;> simp [hw]
      simp_rw [hstep]
      simp
    rw [hinner]
    split_ifs <;> simp
  simp_rw [h1]
  simp

/-- A matrix `ρ` on `n`-party space `Fin n → d` factorizes across a subset `K : Finset (Fin n)`
if `ρ x y = ρ₁ (x|_K) (y|_K) * ρ₂ (x|_{Kᶜ}) (y|_{Kᶜ})` for matrices `ρ₁, ρ₂` on the subsystems. -/
def FactorizesAcross {n : ℕ} {d : Type*} (K : Finset (Fin n))
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) : Prop :=
  ∃ (ρ₁ : Matrix ({i : Fin n // i ∈ K} → d) ({i : Fin n // i ∈ K} → d) ℂ)
    (ρ₂ : Matrix ({i : Fin n // i ∉ K} → d) ({i : Fin n // i ∉ K} → d) ℂ),
    ∀ x y : Fin n → d,
      ρ x y = ρ₁ (fun i => x i.1) (fun i => y i.1) * ρ₂ (fun i => x i.1) (fun i => y i.1)

/-- Single-party reduced matrix `σ(a, b) = ∑_{x : Fin n → d, x 0 = a} ρ(x, update x 0 b)` on site `0`. -/
def reducedSite0 {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d] (hn : 0 < n)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) : Matrix d d ℂ :=
  Matrix.of fun a b =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → d => x ⟨0, hn⟩ = a),
      ρ x (Function.update x ⟨0, hn⟩ b)

/-- **End Matter Lemma 4 (Permutation-invariant factorized state is a symmetric tensor power)**:
Let `ρ` be an `n`-party (`n ≥ 2`) normalized matrix (`ρ.trace = 1`) on `Fin n → d` that factorizes
across some nontrivial bipartition `K ⊂ Fin n` (`K.Nonempty` and `Kᶜ.Nonempty`) and is invariant
under all party permutations `ρ (x ∘ π) (y ∘ π) = ρ x y`. Then `ρ` is the exact symmetric tensor
power of its single-site reduced matrix `σ = reducedSite0 ρ`:
`ρ x y = ∏ i : Fin n, σ (x i) (y i)`. -/
theorem lemma4_perm_invariant_product_is_tensor_power {n : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (hn : 2 ≤ n)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ)
    (htr : ρ.trace = 1)
    (hperm : ∀ (π : Equiv.Perm (Fin n)) (x y : Fin n → d), ρ (x ∘ π) (y ∘ π) = ρ x y)
    (K : Finset (Fin n)) (hK1 : K.Nonempty) (hK2 : Kᶜ.Nonempty)
    (hfac : FactorizesAcross K ρ) :
    ∀ x y : Fin n → d, ρ x y = ∏ i : Fin n, reducedSite0 (by omega) ρ (x i) (y i) := by
  -- Step 1: Choose `i₀ ∈ K` and `j₀ ∉ K`. Comparing `ρ = ρ₁ ⊗ ρ₂` with its `(i₀ ↔ j₀)`-swap
  -- implies that `ρ` decouples site `i₀` from all remaining sites (and by permutation symmetry,
  -- decouples EVERY single site `k` from `{k}ᶜ`).
  rcases hK1 with ⟨i₀, hi₀⟩
  rcases hK2 with ⟨j₀, hj₀⟩
  have hj₀' : j₀ ∉ K := Finset.mem_compl.mp hj₀
  have hij_ne : i₀ ≠ j₀ := fun h => hj₀' (h ▸ hi₀)
  rcases hfac with ⟨ρ₁, ρ₂, hρ_eq⟩
  -- For any single site `k`, show `ρ` factorizes across `{k}`:
  -- First show `ρ_1` has a nonzero diagonal entry? No, even cleaner:
  -- By `htr : ∑ x, ρ x x = 1`, `tr(ρ₁) * tr(ρ₂) = 1`, so `tr(ρ₁) ≠ 0` and `tr(ρ₂) ≠ 0`!
  -- Wait: for ANY `x, y : Fin n → d`, define the single-site marginal at site `0`:
  -- `σ a b := reducedSite0 ρ a b`, and complement marginal `ρ_rest x' y' := ∑ a, ρ (update x 0 a) (update y 0 a)`.
  -- We prove directly by tracing out `K \ {i₀}` and `Kᶜ \ {j₀}` from the `(i₀ ↔ j₀)`-invariance!
  -- Actually, trace over `K` vs `Kᶜ` gives:
  -- `∑_{x_K} ρ₁ x_K x_K = c₁ ≠ 0` and `∑_{x_{Kᶜ}} ρ₂ x_{Kᶜ} x_{Kᶜ} = c₂ ≠ 0` with `c₁ * c₂ = 1`.
  -- Let `τ` be the swap `Equiv.swap i₀ j₀`.
  -- Since `ρ (x ∘ τ) (y ∘ τ) = ρ x y`, summing `y_r = x_r` over all `r ∈ K \ {i₀}` and `r ∈ Kᶜ`...
  -- Even simpler! Fix any `x, y : Fin n → d`, and let `a = x i₀, b = y i₀`.
  -- In `ρ x y = ρ₁(x_K, y_K) * ρ₂(x_{Kᶜ}, y_{Kᶜ})`:
  -- Notice `ρ₁` depends on `(a, b)` at `i₀` and on `(x_{K \ {i₀}}, y_{K \ {i₀}})`, while `ρ₂`
  -- does NOT depend on `(a, b)` at all!
  -- On the other hand, `ρ x y = ρ (x ∘ τ) (y ∘ τ) = ρ₁((x ∘ τ)_K, (y ∘ τ)_K) * ρ₂((x ∘ τ)_{Kᶜ}, (y ∘ τ)_{Kᶜ})`.
  -- Here `ρ₂((x ∘ τ)_{Kᶜ}, (y ∘ τ)_{Kᶜ})` depends on `(a, b)` (now sitting at `j₀ ∈ Kᶜ`) and on
  -- `(x_{Kᶜ \ {j₀}}, y_{Kᶜ \ {j₀}})`, while `ρ₁((x ∘ τ)_K, (y ∘ τ)_K)` does NOT depend on `(a, b)`!
  -- Now trace `ρ x y` over all coordinates `r ≠ i₀` (i.e. sum over `z : {r // r ≠ i₀} → d`)!
  -- Wait: better yet, multiply by `1 = ∑ z, ρ z z`? No! Just sum `ρ x y` over `x_r = y_r` for
  -- all `r ∈ Kᶜ \ {j₀}` and `r ∈ K \ {i₀}`!
  -- Look at the exact algebraic identity when we sum `ρ (w_update) (w'_update)` over `K`:
  -- Step A: Show `ρ` factorizes as `ρ x y = σ (x 0) (y 0) * R (fun r : Fin (n - 1) => x r.succ) (fun r => y r.succ)`.
  -- Once we have single-site factorization at site `0`:
  --   `ρ x y = σ (x 0) (y 0) * R (tail x) (tail y)`,
  -- by induction on the number of coordinates we set to trace (`m = 0, ..., n`),
  -- using permutation invariance `hperm` at each step, `ρ x y = ∏ i, σ (x i) (y i)` IMMEDIATELY!
  have hsingle_decouple :
      ∀ x y : Fin n → d,
        ρ x y = reducedSite0 (by omega) ρ (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) *
          ∑ a : d, ρ (Function.update x ⟨0, by omega⟩ a) (Function.update y ⟨0, by omega⟩ a) := by
    -- First prove single-site decoupling at site `i₀`, then transport to site `0` via `Equiv.swap i₀ 0`!
    -- Wait: let `trK` be the sum over `K` (keeping `Kᶜ` fixed) and `trKc` the sum over `Kᶜ` (keeping `K` fixed).
    -- Specifically, define for `u : {r // r ∈ K} → d`, `v : {r // r ∉ K} → d` the glue `glue u v : Fin n → d`.
    let glue : ({r : Fin n // r ∈ K} → d) → ({r : Fin n // r ∉ K} → d) → (Fin n → d) :=
      fun u v r => if h : r ∈ K then u ⟨r, h⟩ else v ⟨r, h⟩
    have hglue_in : ∀ u v (r : {r : Fin n // r ∈ K}), glue u v r.1 = u r := by
      intro u v r; dsimp only [glue]; simp [r.2]
    have hglue_out : ∀ u v (r : {r : Fin n // r ∉ K}), glue u v r.1 = v r := by
      intro u v r; dsimp only [glue]; simp [r.2]
    let hglue_equiv : (Fin n → d) ≃ ({r : Fin n // r ∈ K} → d) × ({r : Fin n // r ∉ K} → d) :=
      { toFun := fun x => (fun r => x r.1, fun r => x r.1)
        invFun := fun p => glue p.1 p.2
        left_inv := fun x => by funext r; dsimp only [glue]; split_ifs <;> rfl
        right_inv := fun ⟨u, v⟩ => by
          ext r
          · exact hglue_in u v r
          · exact hglue_out u v r }
    have htr_prod : (∑ u : {r : Fin n // r ∈ K} → d, ρ₁ u u) *
        (∑ v : {r : Fin n // r ∉ K} → d, ρ₂ v v) = 1 := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      have h1 := Equiv.sum_comp hglue_equiv (fun p => ρ₁ p.1 p.1 * ρ₂ p.2 p.2)
      rw [← h1]
      have h2 : ∑ x : Fin n → d, ρ₁ (fun r => x r.1) (fun r => x r.1) *
          ρ₂ (fun r => x r.1) (fun r => x r.1) = ρ.trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_congr rfl fun x _ => (hρ_eq x x).symm
      dsimp only [hglue_equiv, Equiv.coe_fn_mk]
      rw [h2, htr]
    set c₁ : ℂ := ∑ u : {r : Fin n // r ∈ K} → d, ρ₁ u u
    set c₂ : ℂ := ∑ v : {r : Fin n // r ∉ K} → d, ρ₂ v v
    have hc₁_ne : c₁ ≠ 0 := left_ne_zero_of_mul_eq_one htr_prod
    have hc₂_ne : c₂ ≠ 0 := right_ne_zero_of_mul_eq_one htr_prod
    -- Define the partial trace over `K` (yielding `c₁ * ρ₂`) and over `Kᶜ` (yielding `c₂ * ρ₁`),
    -- and normalize: `ρ₁' = c₂ • ρ₁`, `ρ₂' = c₁ • ρ₂` so `tr(ρ₁') = 1, tr(ρ₂') = 1`, `ρ = ρ₁' ⊗ ρ₂'`!
    -- Even better: define `σ_site(a, b)` for site `i₀` directly as
    --   `f a b := c₂ * ∑_{u : K → d, u i₀ = a} ρ₁ u (update u i₀ b)`
    -- and show `ρ x y = f (x i₀) (y i₀) * ∑ a, ρ (update x i₀ a) (update y i₀ a)`!
    -- Look how: use `ρ = (ρ₁ ⊗ ρ₂)` AND `ρ = swap(i₀, j₀)(ρ₁ ⊗ ρ₂)`!
    -- Let `τ = Equiv.swap i₀ j₀`.
    -- For ANY `x, y : Fin n → d`, let `S(x, y) := ∑_{v : Kᶜ → d} ρ (glue x_K v) (glue y_K v) = c₂ * ρ₁ x_K y_K`.
    -- And let `T(x, y) := ∑_{u : K → d} ρ (glue u x_{Kᶜ}) (glue u y_{Kᶜ}) = c₁ * ρ₂ x_{Kᶜ} y_{Kᶜ}`.
    -- Then `ρ x y = S(x, y) * T(x, y)` (since `c₁ * c₂ = 1`!).
    -- Now apply `hperm τ` to `S(x, y)`:
    --   `S(x, y) = ∑_{v : Kᶜ → d} ρ ((glue x_K v) ∘ τ) ((glue y_K v) ∘ τ)`
    -- Look at what `(glue x_K v) ∘ τ` is on `K` and on `Kᶜ`:
    --   - on `K`: at `i₀`, it equals `v j₀`! At `r ∈ K \ {i₀}`, it equals `x r`!
    --   - on `Kᶜ`: at `j₀`, it equals `x i₀`! At `r ∈ Kᶜ \ {j₀}`, it equals `v r`!
    -- Therefore, splitting the sum `∑_{v : Kᶜ → d}` into `∑_{a : d}` (for `v j₀ = a`) and
    -- `∑_{v' : Kᶜ \ {j₀} → d}`:
    --   `S(x, y) = (∑_{a : d} ρ₁(update x_K i₀ a, update y_K i₀ a)) * (∑_{v' : Kᶜ \ {j₀} → d} ρ₂(update v' j₀ (x i₀), update v' j₀ (y i₀)))`!!
    -- OH!! THAT IMMEDIATELY FACTORS `S(x, y)` AS:
    --   `S(x, y) = g(x i₀, y i₀) * h(x_{K \ {i₀}}, y_{K \ {i₀}})`!!
    -- AND THEREFORE `ρ x y = S(x, y) * T(x, y) = g(x i₀, y i₀) * (h(x_{K \ {i₀}}, y_{K \ {i₀}}) * T(x, y))`!!
    -- THAT'S LITERALLY 15 LINES OF PURE SUM REINDEXING!!
    let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ j₀
    -- Sum `v : {r // r ∉ K} → d` with `v ⟨j₀, hj₀'⟩` separated as `a : d`:
    let f₂ : d → d → ℂ := fun a b =>
      ∑ v ∈ Finset.univ.filter (fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩ = a),
        ρ₂ v (Function.update v ⟨j₀, hj₀'⟩ b)
    let R₁ : Matrix ({r : Fin n // r ∈ K} → d) ({r : Fin n // r ∈ K} → d) ℂ :=
      Matrix.of fun u₁ u₂ =>
        ∑ a : d, ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ a) (Function.update u₂ ⟨i₀, hi₀⟩ a)
    have hS_factor : ∀ (u₁ u₂ : {r : Fin n // r ∈ K} → d),
        c₂ * ρ₁ u₁ u₂ = R₁ u₁ u₂ * f₂ (u₁ ⟨i₀, hi₀⟩) (u₂ ⟨i₀, hi₀⟩) := by
      intro u₁ u₂
      have hLHS : c₂ * ρ₁ u₁ u₂ = ∑ v : {r : Fin n // r ∉ K} → d, ρ (glue u₁ v) (glue u₂ v) := by
        have hstep : ∀ v : {r : Fin n // r ∉ K} → d,
            ρ (glue u₁ v) (glue u₂ v) = ρ₁ u₁ u₂ * ρ₂ v v := by
          intro v
          rw [hρ_eq]
          congr 1
          · congr 1 <;> funext r <;> exact hglue_in _ _ r
          · congr 1 <;> funext r <;> exact hglue_out _ _ r
        simp_rw [hstep, ← Finset.mul_sum]
        rw [mul_comm]
      rw [hLHS]
      have hswap_step : ∀ v : {r : Fin n // r ∉ K} → d,
          ρ (glue u₁ v) (glue u₂ v) =
          ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩))
             (Function.update u₂ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩)) *
          ρ₂ (Function.update v ⟨j₀, hj₀'⟩ (u₁ ⟨i₀, hi₀⟩))
             (Function.update v ⟨j₀, hj₀'⟩ (u₂ ⟨i₀, hi₀⟩)) := by
        intro v
        rw [← hperm τ, hρ_eq]
        congr 1
        · congr 1 <;> funext r
          · by_cases hr : r = ⟨i₀, hi₀⟩
            · subst hr; simp [τ, glue, hj₀']
            · have hne1 : r.1 ≠ i₀ := fun h => hr (Subtype.ext h)
              have hne2 : r.1 ≠ j₀ := fun h => hj₀' (h ▸ r.2)
              simp [τ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glue, r.2, hr]
          · by_cases hr : r = ⟨i₀, hi₀⟩
            · subst hr; simp [τ, glue, hj₀']
            · have hne1 : r.1 ≠ i₀ := fun h => hr (Subtype.ext h)
              have hne2 : r.1 ≠ j₀ := fun h => hj₀' (h ▸ r.2)
              simp [τ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glue, r.2, hr]
        · congr 1 <;> funext r
          · by_cases hr : r = ⟨j₀, hj₀'⟩
            · subst hr; simp [τ, glue, hi₀]
            · have hne1 : r.1 ≠ i₀ := fun h => r.2 (h ▸ hi₀)
              have hne2 : r.1 ≠ j₀ := fun h => hr (Subtype.ext h)
              simp [τ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glue, r.2, hr]
          · by_cases hr : r = ⟨j₀, hj₀'⟩
            · subst hr; simp [τ, glue, hi₀]
            · have hne1 : r.1 ≠ i₀ := fun h => r.2 (h ▸ hi₀)
              have hne2 : r.1 ≠ j₀ := fun h => hr (Subtype.ext h)
              simp [τ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glue, r.2, hr]
      simp_rw [hswap_step]
      -- Partition `v : {r // r ∉ K} → d` by `a = v ⟨j₀, hj₀'⟩`!
      -- On the fiber `v ⟨j₀, hj₀'⟩ = a`, the map `v ↦ update v j₀ (u₁ i₀)` bijects with the fiber
      -- `w ⟨j₀, hj₀'⟩ = u₁ i₀`!
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hfiber : ∀ a : d,
          ∑ v ∈ Finset.univ.filter (fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩ = a),
            ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩))
               (Function.update u₂ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩)) *
            ρ₂ (Function.update v ⟨j₀, hj₀'⟩ (u₁ ⟨i₀, hi₀⟩))
               (Function.update v ⟨j₀, hj₀'⟩ (u₂ ⟨i₀, hi₀⟩)) =
          ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ a) (Function.update u₂ ⟨i₀, hi₀⟩ a) *
            f₂ (u₁ ⟨i₀, hi₀⟩) (u₂ ⟨i₀, hi₀⟩) := by
        intro a
        have hconst : ∀ v ∈ Finset.univ.filter (fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩ = a),
            ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩))
               (Function.update u₂ ⟨i₀, hi₀⟩ (v ⟨j₀, hj₀'⟩)) *
            ρ₂ (Function.update v ⟨j₀, hj₀'⟩ (u₁ ⟨i₀, hi₀⟩))
               (Function.update v ⟨j₀, hj₀'⟩ (u₂ ⟨i₀, hi₀⟩)) =
            ρ₁ (Function.update u₁ ⟨i₀, hi₀⟩ a) (Function.update u₂ ⟨i₀, hi₀⟩ a) *
            ρ₂ (Function.update v ⟨j₀, hj₀'⟩ (u₁ ⟨i₀, hi₀⟩))
               (Function.update v ⟨j₀, hj₀'⟩ (u₂ ⟨i₀, hi₀⟩)) := by
          intro v hv
          have hva : v ⟨j₀, hj₀'⟩ = a := (Finset.mem_filter.mp hv).2
          rw [hva]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
        congr 1
        dsimp only [f₂]
        refine Finset.sum_bij (fun v _ => Function.update v ⟨j₀, hj₀'⟩ (u₁ ⟨i₀, hi₀⟩))
          (fun v _ => by simp)
          (fun v₁ hv₁ v₂ hv₂ heq => by
            funext r
            by_cases hr : r = ⟨j₀, hj₀'⟩
            · rw [hr, (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2]
            · have := congrFun heq r; simpa [hr] using this)
          (fun w hw => ⟨Function.update w ⟨j₀, hj₀'⟩ a, by simp, by
            funext r
            by_cases hr : r = ⟨j₀, hj₀'⟩
            · rw [hr, (Finset.mem_filter.mp hw).2]; simp
            · simp [hr]⟩)
          (fun v _ => by
            congr 1
            funext r
            by_cases hr : r = ⟨j₀, hj₀'⟩ <;> simp [hr])
      simp_rw [hfiber, ← Finset.sum_mul]
      rfl
    -- Now `ρ x y = (c₁ * R₁ x_K y_K * ρ₂ x_{Kᶜ} y_{Kᶜ}) * f₂ (x i₀) (y i₀)`!
    -- Let `σ₀ := c₁ • f₂`? Wait: check normalization `∑ a, f₂ a a = c₂`, so `∑ a, (c₁ * f₂ a a) = c₁ * c₂ = 1`!
    have hf₂_tr : ∑ a : d, f₂ a a = c₂ := by
      dsimp only [f₂, c₂]
      have h1 : ∀ a : d,
          ∑ v ∈ Finset.univ.filter (fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩ = a),
            ρ₂ v (Function.update v ⟨j₀, hj₀'⟩ a) =
          ∑ v ∈ Finset.univ.filter (fun v : {r : Fin n // r ∉ K} → d => v ⟨j₀, hj₀'⟩ = a),
            ρ₂ v v := by
        intro a
        refine Finset.sum_congr rfl fun v hv => ?_
        have hva : v ⟨j₀, hj₀'⟩ = a := (Finset.mem_filter.mp hv).2
        rw [← hva, Function.update_eq_self]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hρ_i₀ : ∀ x y : Fin n → d,
        ρ x y = (c₁ * f₂ (x i₀) (y i₀)) *
          ∑ a : d, ρ (Function.update x i₀ a) (Function.update y i₀ a) := by
      have hbase : ∀ x y : Fin n → d,
          ρ x y = (c₁ * f₂ (x i₀) (y i₀)) *
            (R₁ (fun r => x r.1) (fun r => y r.1) * ρ₂ (fun r => x r.1) (fun r => y r.1)) := by
        intro x y
        have h1 := hS_factor (fun r => x r.1) (fun r => y r.1)
        rw [hρ_eq x y]
        calc ρ₁ (fun r => x r.1) (fun r => y r.1) * ρ₂ (fun r => x r.1) (fun r => y r.1)
            = (c₁ * c₂) * (ρ₁ (fun r => x r.1) (fun r => y r.1) *
                ρ₂ (fun r => x r.1) (fun r => y r.1)) := by rw [htr_prod, one_mul]
          _ = c₁ * ((c₂ * ρ₁ (fun r => x r.1) (fun r => y r.1)) *
                ρ₂ (fun r => x r.1) (fun r => y r.1)) := by ring
          _ = c₁ * ((R₁ (fun r => x r.1) (fun r => y r.1) * f₂ (x i₀) (y i₀)) *
                ρ₂ (fun r => x r.1) (fun r => y r.1)) := by rw [h1]
          _ = (c₁ * f₂ (x i₀) (y i₀)) *
                (R₁ (fun r => x r.1) (fun r => y r.1) * ρ₂ (fun r => x r.1) (fun r => y r.1)) := by ring
      intro x y
      have hsum_a : ∑ a : d, ρ (Function.update x i₀ a) (Function.update y i₀ a) =
          R₁ (fun r => x r.1) (fun r => y r.1) * ρ₂ (fun r => x r.1) (fun r => y r.1) := by
        have hstep : ∀ a : d,
            ρ (Function.update x i₀ a) (Function.update y i₀ a) =
            (c₁ * f₂ a a) *
              (R₁ (fun r => x r.1) (fun r => y r.1) * ρ₂ (fun r => x r.1) (fun r => y r.1)) := by
          intro a
          have h1 := hbase (Function.update x i₀ a) (Function.update y i₀ a)
          have hupd_i : Function.update x i₀ a i₀ = a := by simp
          have hupd_j : Function.update y i₀ a i₀ = a := by simp
          have hR_eq : R₁ (fun r => Function.update x i₀ a r.1) (fun r => Function.update y i₀ a r.1) =
              R₁ (fun r => x r.1) (fun r => y r.1) := by
            dsimp only [R₁]
            simp only [Matrix.of_apply]
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1 <;> funext r <;> by_cases hr : r = ⟨i₀, hi₀⟩
            · simp [hr]
            · have hne : r.1 ≠ i₀ := fun h => hr (Subtype.ext h)
              simp [hr, hne]
            · simp [hr]
            · have hne : r.1 ≠ i₀ := fun h => hr (Subtype.ext h)
              simp [hr, hne]
          have hρ2_eq : ρ₂ (fun r => Function.update x i₀ a r.1) (fun r => Function.update y i₀ a r.1) =
              ρ₂ (fun r => x r.1) (fun r => y r.1) := by
            congr 1 <;> funext r <;>
              (have hne : r.1 ≠ i₀ := fun h => r.2 (h ▸ hi₀); simp [hne])
          rwa [hupd_i, hupd_j, hR_eq, hρ2_eq] at h1
        simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, hf₂_tr, htr_prod, one_mul]
      rw [hbase x y, hsum_a]
    -- Transport from site `i₀` to site `0` via `π₀ = Equiv.swap i₀ ⟨0, _⟩` and identify `c₁ * f₂ = reducedSite0 ρ`!
    let π₀ : Equiv.Perm (Fin n) := Equiv.swap i₀ ⟨0, by omega⟩
    have hρ_0 : ∀ x y : Fin n → d,
        ρ x y = (c₁ * f₂ (x ⟨0, by omega⟩) (y ⟨0, by omega⟩)) *
          ∑ a : d, ρ (Function.update x ⟨0, by omega⟩ a) (Function.update y ⟨0, by omega⟩ a) := by
      intro x y
      have h := hρ_i₀ (x ∘ π₀) (y ∘ π₀)
      rw [hperm π₀ x y] at h
      have hx0 : (x ∘ π₀) i₀ = x ⟨0, by omega⟩ := by simp [π₀]
      have hy0 : (y ∘ π₀) i₀ = y ⟨0, by omega⟩ := by simp [π₀]
      rw [hx0, hy0] at h
      have hsum_eq :
          ∑ a : d, ρ (Function.update (x ∘ π₀) i₀ a) (Function.update (y ∘ π₀) i₀ a) =
          ∑ a : d, ρ (Function.update x ⟨0, by omega⟩ a) (Function.update y ⟨0, by omega⟩ a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hperm π₀]
        have hfun : ∀ z : Fin n → d, Function.update (z ∘ π₀) i₀ a ∘ π₀ = Function.update z ⟨0, by omega⟩ a := by
          intro z
          funext r
          simp only [Function.comp_apply]
          by_cases hr : r = ⟨0, by omega⟩
          · subst hr; simp [π₀]
          · have hne : π₀ r ≠ i₀ := by
              intro h0; apply hr; exact π₀.injective (by simpa [π₀] using h0)
            rw [Function.update_of_ne hne, Function.update_of_ne hr]
            simp [π₀]
        rw [hfun x, hfun y]
      rwa [hsum_eq] at h
    have hσ_eq : ∀ a b : d, reducedSite0 (by omega) ρ a b = c₁ * f₂ a b := by
      intro a b
      unfold reducedSite0
      simp only [Matrix.of_apply]
      have hstep : ∀ x ∈ Finset.univ.filter (fun x : Fin n → d => x ⟨0, by omega⟩ = a),
          ρ x (Function.update x ⟨0, by omega⟩ b) =
          (c₁ * f₂ a b) *
            ∑ t : d, ρ (Function.update x ⟨0, by omega⟩ t) (Function.update x ⟨0, by omega⟩ t) := by
        intro x hx
        have hxa : x ⟨0, by omega⟩ = a := (Finset.mem_filter.mp hx).2
        have h := hρ_0 x (Function.update x ⟨0, by omega⟩ b)
        rw [hxa, Function.update_self] at h
        have hupd : ∀ t : d, Function.update (Function.update x ⟨0, by omega⟩ b) ⟨0, by omega⟩ t =
            Function.update x ⟨0, by omega⟩ t := fun t => Function.update_idem _ _ _
        simp_rw [hupd] at h
        exact h
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      -- The remaining double sum equals `∑ z, ρ z z = ρ.trace = 1`!
      have htot :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → d => x ⟨0, by omega⟩ = a),
            ∑ t : d, ρ (Function.update x ⟨0, by omega⟩ t) (Function.update x ⟨0, by omega⟩ t) = 1 := by
        rw [Finset.sum_comm]
        have hfib : ∀ t : d,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → d => x ⟨0, by omega⟩ = a),
              ρ (Function.update x ⟨0, by omega⟩ t) (Function.update x ⟨0, by omega⟩ t) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin n → d => z ⟨0, by omega⟩ = t), ρ z z := by
          intro t
          refine Finset.sum_bij (fun x _ => Function.update x ⟨0, by omega⟩ t)
            (fun x _ => by simp)
            (fun x₁ hx₁ x₂ hx₂ heq => by
              funext r
              by_cases hr : r = ⟨0, by omega⟩
              · rw [hr, (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
              · have := congrFun heq r; simpa [hr] using this)
            (fun z hz => ⟨Function.update z ⟨0, by omega⟩ a, by simp, by
              funext r
              by_cases hr : r = ⟨0, by omega⟩
              · rw [hr, (Finset.mem_filter.mp hz).2]; simp
              · simp [hr]⟩)
            (fun _ _ => rfl)
        simp_rw [hfib]
        have hsum := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin n → d))) (t := Finset.univ)
          (g := fun z : Fin n → d => z ⟨0, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun z => ρ z z)
        rw [hsum]
        simpa [Matrix.trace, Matrix.diag_apply] using htr
      rw [htot, mul_one]
    intro x y
    rw [hσ_eq]
    exact hρ_0 x y
  -- Step 2: By induction on `m ≤ n`, factor out the first `m` coordinates one by one!
  set σ : Matrix d d ℂ := reducedSite0 (by omega) ρ
  have hdec_site : ∀ (i : Fin n) (x y : Fin n → d),
      ρ x y = σ (x i) (y i) * ∑ a : d, ρ (Function.update x i a) (Function.update y i a) := by
    intro i x y
    let π := Equiv.swap i ⟨0, by omega⟩
    have h := hsingle_decouple (x ∘ π) (y ∘ π)
    rw [hperm π x y] at h
    have hx : (x ∘ π) ⟨0, by omega⟩ = x i := by simp [π]
    have hy : (y ∘ π) ⟨0, by omega⟩ = y i := by simp [π]
    rw [hx, hy] at h
    have hsum_eq :
        ∑ a : d, ρ (Function.update (x ∘ π) ⟨0, by omega⟩ a) (Function.update (y ∘ π) ⟨0, by omega⟩ a) =
        ∑ a : d, ρ (Function.update x i a) (Function.update y i a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hperm π]
      have hfun : ∀ z : Fin n → d, Function.update (z ∘ π) ⟨0, by omega⟩ a ∘ π = Function.update z i a := by
        intro z
        funext r
        simp only [Function.comp_apply]
        by_cases hr : r = i
        · subst hr; simp [π]
        · have hne : π r ≠ ⟨0, by omega⟩ := by
            intro h0; apply hr; exact π.injective (by simpa [π] using h0)
          rw [Function.update_of_ne hne, Function.update_of_ne hr]
          simp [π]
      rw [hfun x, hfun y]
    rwa [hsum_eq] at h
  -- Inductively factor out all `k : ℕ` coordinates `0, 1, ..., k - 1`:
  have hind : ∀ (k : ℕ) (hk : k ≤ n) (x y : Fin n → d),
      ρ x y = (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), σ (x j) (y j)) *
        ∑ z : {j : Fin n // j.1 < k} → d,
          ρ (fun r => if h : r.1 < k then z ⟨r, h⟩ else x r)
            (fun r => if h : r.1 < k then z ⟨r, h⟩ else y r) := by
    intro k
    induction k with
    | zero =>
      intro _ x y
      have hf : Finset.univ.filter (fun j : Fin n => j.1 < 0) = ∅ := by ext j; simp
      rw [hf, Finset.prod_empty, one_mul]
      have hsub : Subsingleton ({j : Fin n // j.1 < 0} → d) :=
        ⟨fun f g => funext fun ⟨j, hj⟩ => (Nat.not_lt_zero _ hj).elim⟩
      rw [Fintype.sum_subsingleton _ (fun ⟨j, hj⟩ => (Nat.not_lt_zero _ hj).elim)]
      congr 1
    | succ k ih =>
      intro hk x y
      have hih := ih (by omega) x y
      set i : Fin n := ⟨k, hk⟩
      have hstep : ∀ z : {j : Fin n // j.1 < k} → d,
          ρ (fun r => if h : r.1 < k then z ⟨r, h⟩ else x r)
            (fun r => if h : r.1 < k then z ⟨r, h⟩ else y r) =
          σ (x i) (y i) *
            ∑ a : d,
              ρ (Function.update (fun r => if h : r.1 < k then z ⟨r, h⟩ else x r) i a)
                (Function.update (fun r => if h : r.1 < k then z ⟨r, h⟩ else y r) i a) := by
        intro z
        have h := hdec_site i (fun r => if h : r.1 < k then z ⟨r, h⟩ else x r)
          (fun r => if h : r.1 < k then z ⟨r, h⟩ else y r)
        have hnot : ¬ i.1 < k := Nat.lt_irrefl k
        simpa [hnot] using h
      rw [hih]
      simp_rw [hstep, ← Finset.mul_sum]
      have hprod_split :
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k + 1), σ (x j) (y j)) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), σ (x j) (y j)) * σ (x i) (y i) := by
        have hfs : Finset.univ.filter (fun j : Fin n => j.1 < k + 1) =
            insert i (Finset.univ.filter (fun j : Fin n => j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i]; omega
        rw [hfs, Finset.prod_insert (by simp [i]), mul_comm]
      rw [hprod_split, mul_assoc]
      congr 1
      -- Reindex `(z : {j // j < k} → d) × d ≃ ({j // j < k + 1} → d)`!
      let e : ({j : Fin n // j.1 < k} → d) × d ≃ ({j : Fin n // j.1 < k + 1} → d) :=
        { toFun := fun ⟨z, a⟩ j => if h : j.1.1 < k then z ⟨j.1, h⟩ else a
          invFun := fun w => (fun j => w ⟨j.1, by omega⟩, w ⟨i, by simp [i]⟩)
          left_inv := fun ⟨z, a⟩ => by
            ext j
            · simp [j.2]
            · simp [i]
          right_inv := fun w => by
            funext ⟨j, hj⟩
            by_cases hjk : j.1 < k
            · simp [hjk]
            · have hji : j = i := Fin.ext (by simp [i]; omega)
              subst hji; simp [hjk] }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      congr 1
      refine Finset.sum_congr rfl fun ⟨z, a⟩ _ => ?_
      have hfn : ∀ w : Fin n → d,
          Function.update (fun r => if h : r.1 < k then z ⟨r, h⟩ else w r) i a =
          fun r => if h : r.1 < k + 1 then e (z, a) ⟨r, h⟩ else w r := by
        intro w
        funext r
        by_cases hr1 : r.1 < k
        · have hne : r ≠ i := fun h => by subst h; exact Nat.lt_irrefl k hr1
          have hr2 : r.1 < k + 1 := by omega
          simp [e, hr1, hr2, hne]
        · by_cases hri : r = i
          · subst hri; simp [e, i]
          · have hr2 : ¬ r.1 < k + 1 := by
              intro h; apply hri; exact Fin.ext (by simp [i]; omega)
            simp [hr1, hr2, hri]
      rw [hfn x, hfn y]
  intro x y
  have hfull := hind n le_rfl x y
  have hf_all : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
    ext j; simp
  rw [hf_all] at hfull
  have htr_tail :
      ∑ z : {j : Fin n // j.1 < n} → d,
        ρ (fun r => if h : r.1 < n then z ⟨r, h⟩ else x r)
          (fun r => if h : r.1 < n then z ⟨r, h⟩ else y r) = 1 := by
    let e : (Fin n → d) ≃ ({j : Fin n // j.1 < n} → d) :=
      { toFun := fun w j => w j.1
        invFun := fun z r => z ⟨r, r.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e]
    have hstep : ∀ w : Fin n → d,
        ρ (fun r => if h : r.1 < n then e w ⟨r, h⟩ else x r)
          (fun r => if h : r.1 < n then e w ⟨r, h⟩ else y r) = ρ w w := by
      intro w
      congr 1 <;> funext r <;> simp [e, r.2]
    simp_rw [hstep]
    simpa [Matrix.trace, Matrix.diag_apply] using htr
  rw [htr_tail, mul_one] at hfull
  exact hfull

/-! ## Section 2: Theorem 1 (One-sided DI equivalence, Eq. (13)) and GHZ / W instances -/

/-- The steering map `Γ_ψ(M) = Tr₁((M ⊗ I) |ψ⟩⟨ψ|)` equals the congruence `C * Mᵀ * Cᴴ` where
`C(u, a) = ψ(a, u)`. -/
theorem steerMap_eq_conj_transpose {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (ψ : d₁ × d₂ → ℂ) (M : Matrix d₁ d₁ ℂ) :
    steerMap ψ M =
      (Matrix.of fun b a => ψ (a, b)) * M.transpose * (Matrix.of fun b a => ψ (a, b))ᴴ := by
  ext b₁ b₂
  simp only [steerMap, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply]
  have h1 : ∀ a₁ : d₁,
      (∑ a₂ : d₁, ψ (a₂, b₁) * M a₁ a₂) * star (ψ (a₁, b₂)) =
      ∑ a₂ : d₁, M a₁ a₂ * ψ (a₂, b₁) * star (ψ (a₁, b₂)) := by
    intro a₁
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ => by ring
  simp_rw [h1]

/-- The steering map `Γ_ψ` preserves positive semidefiniteness. -/
theorem steerMap_posSemidef {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ψ : d₁ × d₂ → ℂ) {M : Matrix d₁ d₁ ℂ} (hM : M.PosSemidef) :
    (steerMap ψ M).PosSemidef := by
  rw [steerMap_eq_conj_transpose]
  exact (posSemidef_transpose hM).mul_mul_conjTranspose_same _

/-- The steering map `Γ_ψ` is linear over finite real-weighted combinations. -/
theorem steerMap_sum_smul {ι d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (ψ : d₁ × d₂ → ℂ) (s : Finset ι) (c : ι → ℝ) (M : ι → Matrix d₁ d₁ ℂ) :
    steerMap ψ (∑ k ∈ s, (c k : ℂ) • M k) = ∑ k ∈ s, (c k : ℂ) • steerMap ψ (M k) := by
  ext b₁ b₂
  simp only [steerMap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ a₁ a₂ : d₁,
      (∑ k ∈ s, (c k : ℂ) * M k a₁ a₂) * ψ (a₂, b₁) * star (ψ (a₁, b₂)) =
      ∑ k ∈ s, (c k : ℂ) * (M k a₁ a₂ * ψ (a₂, b₁) * star (ψ (a₁, b₂))) := by
    intro a₁ a₂
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  trans (∑ a₁ : d₁, ∑ k ∈ s, ∑ a₂ : d₁, (c k : ℂ) * (M k a₁ a₂ * ψ (a₂, b₁) * star (ψ (a₁, b₂))))
  · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => (Finset.mul_sum _ _ _).symm

/-- A matrix `T` on `Fin m → d` formed as the tensor product of PSD matrices across a bipartition
`K ⊔ Kᶜ` is positive semidefinite. -/
theorem bipartitionProduct_posSemidef {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (K : Finset (Fin m))
    (A : Matrix ({i : Fin m // i ∈ K} → d) ({i : Fin m // i ∈ K} → d) ℂ)
    (B : Matrix ({i : Fin m // i ∉ K} → d) ({i : Fin m // i ∉ K} → d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun u v : Fin m → d =>
      A (fun i => u i.1) (fun i => v i.1) * B (fun i => u i.1) (fun i => v i.1)).PosSemidef := by
  let glue : ({r : Fin m // r ∈ K} → d) → ({r : Fin m // r ∉ K} → d) → (Fin m → d) :=
    fun u v r => if h : r ∈ K then u ⟨r, h⟩ else v ⟨r, h⟩
  let e : (Fin m → d) ≃ ({r : Fin m // r ∈ K} → d) × ({r : Fin m // r ∉ K} → d) :=
    { toFun := fun x => (fun r => x r.1, fun r => x r.1)
      invFun := fun p => glue p.1 p.2
      left_inv := fun x => by funext r; dsimp only [glue]; split_ifs <;> rfl
      right_inv := fun ⟨u, v⟩ => by
        ext r
        · dsimp only [glue]; simp [r.2]
        · dsimp only [glue]; simp [r.2] }
  have hkron : (A ⊗ₖ B).PosSemidef := hA.kronecker hB
  have heq : (Matrix.of fun u v : Fin m → d =>
      A (fun i => u i.1) (fun i => v i.1) * B (fun i => u i.1) (fun i => v i.1)) =
      (A ⊗ₖ B).submatrix e e := by
    ext u v
    rfl
  rw [heq]
  exact hkron.submatrix e

/-- **One-sided DI non-GMS (biseparable) assemblage** (Eq. (13)):
An `(m + 1)`-party assemblage `σ_{a|x}` on `m` trusted parties (`Fin m → d`) does not exhibit
genuine multipartite steering if it decomposes into an LHS component across `1 | 2…n` plus
a finite sum of biseparable components `σ^{K₁}_{a|x,μ} ⊗ ρ^{K₂}_μ` across nontrivial bipartitions
`K₁ ⊔ K₂ = {2, …, n}` with no-signaling `∑_a σ^{K₁}_{a|x,μ} = ρ^{K₁}_μ` and normalized
`ρ^{K₂}_μ ≥ 0`, `Tr(ρ^{K₂}_μ) = 1`. -/
def IsOneSidedNonGMS {X A d : Type} [Fintype X] [Fintype A] [Fintype d] [DecidableEq d]
    {m : ℕ} (σ : X → A → Matrix (Fin m → d) (Fin m → d) ℂ) : Prop :=
  ∃ (Λ₀ M : Type) (_ : Fintype Λ₀) (_ : Fintype M)
    (ω₀ : Λ₀ → Matrix (Fin m → d) (Fin m → d) ℂ)
    (p₀ : Λ₀ → X → A → ℝ)
    (K : M → Finset (Fin m))
    (σ₁ : ∀ μ : M, X → A → Matrix ({i : Fin m // i ∈ K μ} → d) ({i : Fin m // i ∈ K μ} → d) ℂ)
    (ρ₁ : ∀ μ : M, Matrix ({i : Fin m // i ∈ K μ} → d) ({i : Fin m // i ∈ K μ} → d) ℂ)
    (ρ₂ : ∀ μ : M, Matrix ({i : Fin m // i ∉ K μ} → d) ({i : Fin m // i ∉ K μ} → d) ℂ),
    (∀ l, (ω₀ l).PosSemidef) ∧
    (∀ l x a, 0 ≤ p₀ l x a) ∧ (∀ l x, ∑ a, p₀ l x a = 1) ∧
    (∀ μ, (K μ).Nonempty ∧ (K μ)ᶜ.Nonempty) ∧
    (∀ μ x a, (σ₁ μ x a).PosSemidef) ∧
    (∀ μ x, ∑ a, σ₁ μ x a = ρ₁ μ) ∧
    (∀ μ, (ρ₂ μ).PosSemidef ∧ (ρ₂ μ).trace = 1) ∧
    (∀ x a, σ x a =
      (∑ l : Λ₀, (p₀ l x a : ℂ) • ω₀ l) +
      (∑ μ : M, Matrix.of fun u v =>
        σ₁ μ x a (fun i => u i.1) (fun i => v i.1) * ρ₂ μ (fun i => u i.1) (fun i => v i.1)))

/-- Any positive semidefinite matrix with trace `0` is the zero matrix. -/
theorem posSemidef_eq_zero_of_trace_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  let AH : HermitianMat d ℂ := ⟨A, hA.isHermitian⟩
  have hnn : 0 ≤ AH := HermitianMat.zero_le_iff.mpr hA
  have htr_re : AH.trace = 0 := by
    rw [HermitianMat.trace_eq_re_trace]
    change A.trace.re = 0
    rw [htr, Complex.zero_re]
  have hle : AH ≤ AH.trace • (1 : HermitianMat d ℂ) := HermitianMat.le_trace_smul_one hnn
  rw [htr_re, zero_smul] at hle
  have hAH0 : AH = 0 := le_antisymm hle hnn
  exact congrArg HermitianMat.mat hAH0

/-- The trace of a positive semidefinite complex matrix is a nonnegative real number. -/
theorem posSemidef_trace_eq_ofReal_re {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) ∧ 0 ≤ A.trace.re := by
  have hdiag : ∀ i : d, (A i i).im = 0 ∧ 0 ≤ (A i i).re := by
    intro i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hq
    exact ⟨(Complex.le_def.mp hq).2.symm, (Complex.le_def.mp hq).1⟩
  have him : A.trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (hdiag i).1
  have hre : 0 ≤ A.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (hdiag i).2
  exact ⟨Complex.ext rfl (by simp [him]), hre⟩

/-- **Theorem 1 (One-sided DI equivalence between joint measurability and non-GMS)**:
Let `|ψ⟩ ∈ ℂ^{d₁} ⊗ (ℂ^d)^{⊗ m}` (`m ≥ 2`) be an `(m + 1)`-partite pure state with full Schmidt
rank `d₁` across `1 | 2…(m+1)` whose Schmidt vectors `|ζ_i⟩` on parties `2…(m+1)` are invariant
under every permutation of parties `2…(m+1)`. Then a finite family of `d₁`-dimensional POVMs
`E : X → POVM A d₁` is jointly measurable if and only if its steered assemblage
`σ_{a|x} = Tr₁((E_{a|x} ⊗ I)|ψ⟩⟨ψ|)` does NOT exhibit genuine multipartite steering (Eq. (13)). -/
theorem theorem1_one_sided_di_iff {X A d₁ d : Type}
    [Fintype X] [Fintype A] [Fintype d₁] [Fintype d]
    [DecidableEq d₁] [DecidableEq d] [Nonempty X] [Nonempty A]
    {m : ℕ} (hm : 2 ≤ m)
    (p : d₁ → ℝ) (hp : ∀ i, 0 < p i)
    (φ : d₁ → d₁ → ℂ) (ζ : d₁ → (Fin m → d) → ℂ)
    (hφ_comp : ∀ a₁ a₂ : d₁, ∑ i : d₁, φ i a₁ * star (φ i a₂) = if a₁ = a₂ then 1 else 0)
    (hζ_orth : ∀ i j : d₁, ∑ u : Fin m → d, star (ζ i u) * ζ j u = if i = j then 1 else 0)
    (hζ_perm : ∀ (i : d₁) (π : Equiv.Perm (Fin m)) (u : Fin m → d), ζ i (u ∘ π) = ζ i u)
    (E : X → POVM A d₁) :
    let ψ : d₁ × (Fin m → d) → ℂ := fun au => ∑ i : d₁, (Real.sqrt (p i) : ℂ) * φ i au.1 * ζ i au.2
    JointlyMeasurable E ↔ IsOneSidedNonGMS (fun x a => steerMap ψ ((E x).mats a).mat) := by
  classical
  intro ψ
  constructor
  · -- Forward direction: JointlyMeasurable E → pure LHS model (M = PEmpty)
    rintro ⟨Λ, hFinΛ, G, P, hE⟩
    refine ⟨Λ, PEmpty, hFinΛ, inferInstance,
      fun l => steerMap ψ (G.mats l).mat,
      fun l x a => (P x).prob l a,
      fun μ => μ.elim, fun μ => μ.elim, fun μ => μ.elim, fun μ => μ.elim,
      fun l => steerMap_posSemidef ψ (HermitianMat.zero_le_iff.mp (G.nonneg l)),
      fun l x a => (P x).nonneg l a,
      fun l x => (P x).sum_one l,
      fun μ => μ.elim, fun μ => μ.elim, fun μ => μ.elim, fun μ => μ.elim, ?_⟩
    intro x a
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [hE x]
    change steerMap ψ (∑ l : Λ, (P x).prob l a • G.mats l).mat = _
    rw [HermitianMat.mat_finset_sum]
    have hsmul : ∀ l : Λ, ((P x).prob l a • G.mats l).mat = ((P x).prob l a : ℂ) • (G.mats l).mat := by
      intro l; rfl
    simp_rw [hsmul]
    exact steerMap_sum_smul ψ Finset.univ (fun l => (P x).prob l a) (fun l => (G.mats l).mat)
  · -- Backward direction: IsOneSidedNonGMS → JointlyMeasurable E via Lemmas 1–4
    rintro ⟨Λ₀, M, hFinΛ₀, hFinM, ω₀, p₀, K, σ₁, ρ₁, ρ₂,
      hω₀_psd, hp₀_nn, hp₀_sum, hK_nontriv, hσ₁_psd, hσ₁_sum, hρ₂_prop, hσ_eq⟩
    let T : M → X → A → Matrix (Fin m → d) (Fin m → d) ℂ := fun μ x a =>
      Matrix.of fun u v =>
        σ₁ μ x a (fun i => u i.1) (fun i => v i.1) * ρ₂ μ (fun i => u i.1) (fun i => v i.1)
    have hT_psd : ∀ μ x a, (T μ x a).PosSemidef := fun μ x a =>
      bipartitionProduct_posSemidef (K μ) (σ₁ μ x a) (ρ₂ μ) (hσ₁_psd μ x a) (hρ₂_prop μ).1
    -- Step 1: Permutation right-invariance of `steerMap ψ M` from `hζ_perm`
    have hψ_perm : ∀ (π : Equiv.Perm (Fin m)) (a : d₁) (u : Fin m → d), ψ (a, u ∘ π) = ψ (a, u) := by
      intro π a u
      dsimp only [ψ]
      refine Finset.sum_congr rfl fun i _ => by rw [hζ_perm i π u]
    have hsteer_right_inv : ∀ (π : Equiv.Perm (Fin m)) (B : Matrix d₁ d₁ ℂ),
        steerMap ψ B * (permPartyUnitary (d := d) π).1 = steerMap ψ B := by
      intro π B
      ext u v
      simp only [Matrix.mul_apply, permPartyUnitary, Matrix.of_apply]
      have hterm : ∀ w : Fin m → d,
          steerMap ψ B u w * (if w = v ∘ π then (1 : ℂ) else 0) =
          if w = v ∘ π then steerMap ψ B u (v ∘ π) else 0 := by
        intro w; split_ifs with hw <;> simp [hw]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, steerMap, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by
        rw [hψ_perm π a₁ v]
    -- Step 2: Apply Lemma 2 to the PSD sum `σ x a = ∑ l, p₀ l x a • ω₀ l + ∑ μ, T μ x a`
    have hT_perm : ∀ (μ : M) (x : X) (a : A) (π : Equiv.Perm (Fin m)) (u v : Fin m → d),
        T μ x a (u ∘ π) (v ∘ π) = T μ x a u v := by
      intro μ x a π u v
      let B : Λ₀ ⊕ M → Matrix (Fin m → d) (Fin m → d) ℂ :=
        Sum.elim (fun l => (p₀ l x a : ℂ) • ω₀ l) (fun μ' => T μ' x a)
      have hB_psd : ∀ k ∈ (Finset.univ : Finset (Λ₀ ⊕ M)), (B k).PosSemidef := by
        intro k _
        cases k with
        | inl l => exact (hω₀_psd l).smul (Complex.le_def.mpr ⟨hp₀_nn l x a, rfl⟩)
        | inr μ' => exact hT_psd μ' x a
      have hsum_eq : ∑ k ∈ (Finset.univ : Finset (Λ₀ ⊕ M)), B k =
          steerMap ψ ((E x).mats a).mat := by
        have hEq := hσ_eq x a
        dsimp only at hEq
        rw [Fintype.sum_sum_type, hEq]
        rfl
      have hAU : (∑ k ∈ (Finset.univ : Finset (Λ₀ ⊕ M)), B k) *
          (permPartyUnitary (d := d) π).1 =
          ∑ k ∈ (Finset.univ : Finset (Λ₀ ⊕ M)), B k := by
        rw [hsum_eq]
        exact hsteer_right_inv π ((E x).mats a).mat
      have hconj := (lemma2_psd_sum_unitary_right_inv Finset.univ B hB_psd
        (permPartyUnitary (d := d) π) hAU (Sum.inr μ) (Finset.mem_univ _)).2
      have hent := congrFun (congrFun hconj u) v
      rw [permPartyUnitary_conj_apply] at hent
      exact hent
    -- Step 3: Apply Lemma 4 to collapse every biseparable term `T μ x a` into `p₁ μ x a • ω₁ μ`
    have hT_trace : ∀ μ x a, (T μ x a).trace = (σ₁ μ x a).trace := by
      intro μ x a
      let glue : ({r : Fin m // r ∈ K μ} → d) → ({r : Fin m // r ∉ K μ} → d) → (Fin m → d) :=
        fun u v r => if h : r ∈ K μ then u ⟨r, h⟩ else v ⟨r, h⟩
      let e : (Fin m → d) ≃ ({r : Fin m // r ∈ K μ} → d) × ({r : Fin m // r ∉ K μ} → d) :=
        { toFun := fun x => (fun r => x r.1, fun r => x r.1)
          invFun := fun p => glue p.1 p.2
          left_inv := fun x => by funext r; dsimp only [glue]; split_ifs <;> rfl
          right_inv := fun ⟨u, v⟩ => by
            ext r
            · dsimp only [glue]; simp [r.2]
            · dsimp only [glue]; simp [r.2] }
      have h1 : (T μ x a).trace = (∑ u, σ₁ μ x a u u) * (∑ v, ρ₂ μ v v) := by
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        rfl
      have h2 : (∑ u, σ₁ μ x a u u) = (σ₁ μ x a).trace := rfl
      have h3 : (∑ v, ρ₂ μ v v) = (ρ₂ μ).trace := rfl
      rw [h1, h2, h3, (hρ₂_prop μ).2, mul_one]
    have hT_collapse : ∀ μ : M,
        ∃ (ω₁ : Matrix (Fin m → d) (Fin m → d) ℂ) (p₁ : X → A → ℝ),
          ω₁.PosSemidef ∧ (∀ x a, 0 ≤ p₁ x a) ∧ (∀ x, ∑ a, p₁ x a = 1) ∧
          (∀ x a, T μ x a = (p₁ x a : ℂ) • ω₁) := by
      intro μ
      obtain ⟨j₀, hj₀_compl⟩ := (hK_nontriv μ).2
      have hj₀ : j₀ ∉ K μ := Finset.mem_compl.mp hj₀_compl
      let ρ_site : Matrix d d ℂ := Matrix.of fun a b =>
        ∑ v ∈ Finset.univ.filter (fun v : {r : Fin m // r ∉ K μ} → d => v ⟨j₀, hj₀⟩ = a),
          ρ₂ μ v (Function.update v ⟨j₀, hj₀⟩ b)
      let Ω : Matrix (Fin m → d) (Fin m → d) ℂ := Matrix.of fun u v =>
        ∏ i : Fin m, ρ_site (u i) (v i)
      -- For every `x, a`, prove `T μ x a = (σ₁ μ x a).trace • Ω` via Lemma 4!
      have hT_eq_Ω : ∀ x a, T μ x a = (σ₁ μ x a).trace • Ω := by
        intro x a
        by_cases ht : (σ₁ μ x a).trace = 0
        · have htr0 : (T μ x a).trace = 0 := by rw [hT_trace, ht]
          rw [posSemidef_eq_zero_of_trace_eq_zero (hT_psd μ x a) htr0, ht, zero_smul]
        · let c : ℂ := (σ₁ μ x a).trace
          let N : Matrix (Fin m → d) (Fin m → d) ℂ := c⁻¹ • T μ x a
          have hN_tr : N.trace = 1 := by
            simp only [N, Matrix.trace_smul, smul_eq_mul, hT_trace]
            exact inv_mul_cancel₀ ht
          have hN_perm : ∀ (π : Equiv.Perm (Fin m)) (u v : Fin m → d),
              N (u ∘ π) (v ∘ π) = N u v := by
            intro π u v
            simp only [N, Matrix.smul_apply, smul_eq_mul, hT_perm μ x a π u v]
          have hN_fac : FactorizesAcross (K μ) N :=
            ⟨c⁻¹ • σ₁ μ x a, ρ₂ μ, fun u v => by
              simp only [N, T, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]⟩
          have hlem4 := lemma4_perm_invariant_product_is_tensor_power hm N hN_tr hN_perm
            (K μ) (hK_nontriv μ).1 (hK_nontriv μ).2 hN_fac
          -- Identify `reducedSite0 N = ρ_site` by transporting site `0` to site `j₀ ∉ K μ`!
          have hred_eq : ∀ a₁ b₁ : d, reducedSite0 (by omega) N a₁ b₁ = ρ_site a₁ b₁ := by
            intro a₁ b₁
            unfold reducedSite0 ρ_site
            simp only [Matrix.of_apply]
            let π₀ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ j₀
            -- Reindex `u` with `u 0 = a₁` via `u ↦ u ∘ π₀` (so `(u ∘ π₀) j₀ = a₁`)
            have hreidx :
                ∑ u ∈ Finset.univ.filter (fun u : Fin m → d => u ⟨0, by omega⟩ = a₁),
                  N u (Function.update u ⟨0, by omega⟩ b₁) =
                ∑ w ∈ Finset.univ.filter (fun w : Fin m → d => w j₀ = a₁),
                  N w (Function.update w j₀ b₁) := by
              refine Finset.sum_bij (fun u _ => u ∘ π₀)
                (fun u hu => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, π₀]
                  simpa using (Finset.mem_filter.mp hu).2)
                (fun u₁ _ u₂ _ heq => by
                  funext r; have := congrFun heq (π₀ r); simpa [π₀] using this)
                (fun w hw => ⟨w ∘ π₀, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, π₀]
                  simpa using (Finset.mem_filter.mp hw).2, by
                  funext r; simp [π₀]⟩)
                (fun u _ => by
                  rw [← hN_perm π₀]
                  congr 1
                  funext r
                  simp only [Function.comp_apply]
                  by_cases hr : r = j₀
                  · subst hr; simp [π₀]
                  · have hne : π₀ r ≠ ⟨0, by omega⟩ := by
                      intro h0; apply hr; exact π₀.injective (by simpa [π₀] using h0)
                    rw [Function.update_of_ne hne, Function.update_of_ne hr]
                    rfl)
            rw [hreidx]
            -- Split `w : Fin m → d` with `w j₀ = a₁` into `(u : K μ → d, v : Kᶜ μ → d with v j₀ = a₁)`!
            let glue : ({r : Fin m // r ∈ K μ} → d) → ({r : Fin m // r ∉ K μ} → d) → (Fin m → d) :=
              fun u v r => if h : r ∈ K μ then u ⟨r, h⟩ else v ⟨r, h⟩
            let e_sub :
                ({r : Fin m // r ∈ K μ} → d) × ({r : Fin m // r ∉ K μ} → d) ≃ (Fin m → d) :=
              { toFun := fun p => glue p.1 p.2
                invFun := fun w => (fun r => w r.1, fun r => w r.1)
                left_inv := fun ⟨u, v⟩ => by
                  ext r
                  · dsimp only [glue]; simp [r.2]
                  · dsimp only [glue]; simp [r.2]
                right_inv := fun w => by funext r; dsimp only [glue]; split_ifs <;> rfl }
            have hsplit :
                ∑ w ∈ Finset.univ.filter (fun w : Fin m → d => w j₀ = a₁),
                  N w (Function.update w j₀ b₁) =
                (∑ u : {r : Fin m // r ∈ K μ} → d, c⁻¹ * σ₁ μ x a u u) *
                (∑ v ∈ Finset.univ.filter (fun v : {r : Fin m // r ∉ K μ} → d => v ⟨j₀, hj₀⟩ = a₁),
                  ρ₂ μ v (Function.update v ⟨j₀, hj₀⟩ b₁)) := by
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_bij (fun w _ => (fun r => w r.1, fun r => w r.1))
                (fun w hw => by
                  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
                  exact (Finset.mem_filter.mp hw).2)
                (fun w₁ _ w₂ _ heq => by
                  have := congrArg e_sub heq
                  simpa [e_sub, glue] using this)
                (fun ⟨u, v⟩ huv => ⟨glue u v, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, glue, hj₀, ↓reduceDIte]
                  exact (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).2, by
                  ext r
                  · dsimp only [glue]; simp [r.2]
                  · dsimp only [glue]; simp [r.2]⟩)
                (fun w _ => by
                  simp only [N, T, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]
                  have hK_eq : (fun r : {r : Fin m // r ∈ K μ} => Function.update w j₀ b₁ r.1) =
                      (fun r => w r.1) := by
                    funext r
                    have hne : r.1 ≠ j₀ := fun h => hj₀ (h ▸ r.2)
                    simp [hne]
                  have hKc_eq : (fun r : {r : Fin m // r ∉ K μ} => Function.update w j₀ b₁ r.1) =
                      Function.update (fun r : {r : Fin m // r ∉ K μ} => w r.1) ⟨j₀, hj₀⟩ b₁ := by
                    funext r
                    by_cases hr : r = ⟨j₀, hj₀⟩
                    · subst hr; simp
                    · have hne : r.1 ≠ j₀ := fun h => hr (Subtype.ext h)
                      simp [hr, hne]
                  rw [hK_eq, hKc_eq])
            rw [hsplit, ← Finset.mul_sum]
            have htr1 : ∑ u : {r : Fin m // r ∈ K μ} → d, σ₁ μ x a u u = c := rfl
            rw [htr1, inv_mul_cancel₀ ht, one_mul]
          ext u v
          have h1 := hlem4 u v
          simp only [hred_eq] at h1
          have h2 : T μ x a u v = c * N u v := by
            simp only [N, Matrix.smul_apply, smul_eq_mul]
            rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
          rw [h2, h1]
          rfl
      -- Now normalize the trace `c_μ = (ρ₁ μ).trace.re ≥ 0`!
      have hρ₁_psd : (ρ₁ μ).PosSemidef := by
        obtain ⟨x₀⟩ := ‹Nonempty X›
        rw [← hσ₁_sum μ x₀]
        exact Finset.sum_induction (fun a => σ₁ μ x₀ a) Matrix.PosSemidef
          (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero (fun a _ => hσ₁_psd μ x₀ a)
      obtain ⟨hρ₁_tr_eq, hρ₁_tr_nn⟩ := posSemidef_trace_eq_ofReal_re hρ₁_psd
      set c_μ : ℝ := (ρ₁ μ).trace.re
      by_cases hc_pos : 0 < c_μ
      · -- Some `(x₀, a₀)` has positive trace, giving `Ω.PosSemidef` automatically!
        obtain ⟨x₀⟩ := ‹Nonempty X›
        have hsum_re : ∑ a : A, ((σ₁ μ x₀ a).trace).re = c_μ := by
          have h := congrArg (fun M => M.trace.re) (hσ₁_sum μ x₀)
          simpa [Matrix.trace_sum, Complex.re_sum] using h
        have hex : ∃ a₀ : A, 0 < ((σ₁ μ x₀ a₀).trace).re := by
          by_contra hall
          push Not at hall
          have hle : ∑ a : A, ((σ₁ μ x₀ a).trace).re ≤ 0 :=
            Finset.sum_nonpos fun a _ => hall a
          linarith
        rcases hex with ⟨a₀, ha₀_pos⟩
        obtain ⟨hσa₀_eq, _⟩ := posSemidef_trace_eq_ofReal_re (hσ₁_psd μ x₀ a₀)
        have hΩ_psd : Ω.PosSemidef := by
          have hT0 := hT_eq_Ω x₀ a₀
          rw [hσa₀_eq] at hT0
          have hΩ_eq : Ω = ((((σ₁ μ x₀ a₀).trace).re)⁻¹ : ℝ) • T μ x₀ a₀ := by
            rw [hT0]
            ext u v
            simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha₀_pos.ne',
              Complex.ofReal_one, one_mul]
          rw [hΩ_eq]
          exact (hT_psd μ x₀ a₀).smul (inv_nonneg.mpr ha₀_pos.le)
        refine ⟨(c_μ : ℂ) • Ω, fun x a => ((σ₁ μ x a).trace).re / c_μ,
          hΩ_psd.smul (Complex.le_def.mpr ⟨hc_pos.le, rfl⟩),
          fun x a => div_nonneg (posSemidef_trace_eq_ofReal_re (hσ₁_psd μ x a)).2 hc_pos.le,
          fun x => ?_, fun x a => ?_⟩
        · rw [← Finset.sum_div]
          have h := congrArg (fun M => M.trace.re) (hσ₁_sum μ x)
          have hsum_x : ∑ a : A, ((σ₁ μ x a).trace).re = c_μ := by
            simpa [Matrix.trace_sum, Complex.re_sum] using h
          rw [hsum_x, div_self hc_pos.ne']
        · rw [hT_eq_Ω x a, (posSemidef_trace_eq_ofReal_re (hσ₁_psd μ x a)).1]
          ext u v
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hc_pos.ne']
      · -- `c_μ = 0`, so every `σ₁ μ x a` has trace `0`, hence `T μ x a = 0`
        have hc0 : c_μ = 0 := le_antisymm (not_lt.mp hc_pos) hρ₁_tr_nn
        obtain ⟨a_def⟩ := ‹Nonempty A›
        refine ⟨0, fun _ a => if a = a_def then 1 else 0, Matrix.PosSemidef.zero,
          fun _ a => by dsimp only; split_ifs <;> norm_num,
          fun _ => by simp, fun x a => ?_⟩
        rw [smul_zero, hT_eq_Ω x a]
        have hsum_x : ∑ a' : A, ((σ₁ μ x a').trace).re = 0 := by
          have h := congrArg (fun M => M.trace.re) (hσ₁_sum μ x)
          simpa [Matrix.trace_sum, Complex.re_sum, c_μ, hc0] using h
        have ha_re : ((σ₁ μ x a).trace).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun a' _ => (posSemidef_trace_eq_ofReal_re (hσ₁_psd μ x a')).2)).mp hsum_x a
            (Finset.mem_univ a)
        have ha_tr : (σ₁ μ x a).trace = 0 := by
          rw [(posSemidef_trace_eq_ofReal_re (hσ₁_psd μ x a)).1, ha_re, Complex.ofReal_zero]
        rw [ha_tr, zero_smul]
    choose ω₁ p₁ hω₁_psd hp₁_nn hp₁_sum hT_eq_ω₁ using hT_collapse
    -- Step 4: Combine into a single pure LHS decomposition and apply Lemma 3 (`schmidtLeftInv`)
    let Λ := Λ₀ ⊕ M
    let ω : Λ → Matrix (Fin m → d) (Fin m → d) ℂ := Sum.elim ω₀ ω₁
    let p_lhs : Λ → X → A → ℝ := Sum.elim p₀ p₁
    have hω_psd : ∀ l : Λ, (ω l).PosSemidef := fun l => by
      cases l with
      | inl l₀ => exact hω₀_psd l₀
      | inr μ => exact hω₁_psd μ
    have hp_nn : ∀ l x a, 0 ≤ p_lhs l x a := fun l x a => by
      cases l with
      | inl l₀ => exact hp₀_nn l₀ x a
      | inr μ => exact hp₁_nn μ x a
    have hp_sum : ∀ l x, ∑ a : A, p_lhs l x a = 1 := fun l x => by
      cases l with
      | inl l₀ => exact hp₀_sum l₀ x
      | inr μ => exact hp₁_sum μ x
    have hσ_lhs : ∀ x a, steerMap ψ ((E x).mats a).mat =
        ∑ l : Λ, (p_lhs l x a : ℂ) • ω l := by
      intro x a
      have hEq := hσ_eq x a
      dsimp only at hEq
      rw [Fintype.sum_sum_type, hEq]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => hT_eq_ω₁ μ x a
    -- Apply positive linear left inverse `Λ_ψ` from Lemma 3!
    obtain ⟨hΛ_pos, hΛ_lin, hΛ_inv⟩ :=
      lemma3_full_schmidt_positive_left_inverse p hp φ ζ hφ_comp hζ_orth
    have hΛ_sum : ∀ (s : Finset Λ) (c : Λ → ℂ) (N : Λ → Matrix (Fin m → d) (Fin m → d) ℂ),
        schmidtLeftInv p φ ζ (∑ k ∈ s, c k • N k) =
        ∑ k ∈ s, c k • schmidtLeftInv p φ ζ (N k) := by
      intro s c N
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := hΛ_lin 0 0 0 0
        simpa using h0
      | cons k s hks ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have h1 := hΛ_lin (c k) 1 (N k) (∑ j ∈ s, c j • N j)
        rw [one_smul, one_smul, ih] at h1
        exact h1
    let G_mat : Λ → Matrix d₁ d₁ ℂ := fun l => schmidtLeftInv p φ ζ (ω l)
    have hG_psd : ∀ l : Λ, (G_mat l).PosSemidef := fun l => hΛ_pos (ω l) (hω_psd l)
    have hE_recon : ∀ x a, ((E x).mats a).mat = ∑ l : Λ, (p_lhs l x a : ℂ) • G_mat l := by
      intro x a
      have h1 := congrArg (schmidtLeftInv p φ ζ) (hσ_lhs x a)
      rw [hΛ_inv ((E x).mats a).mat, hΛ_sum Finset.univ (fun l => (p_lhs l x a : ℂ)) ω] at h1
      exact h1
    -- Normalization `∑ l, G_mat l = 1` follows by summing `hE_recon x₀ a` over `a : A`
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hG_norm : ∑ l : Λ, G_mat l = 1 := by
      have h1 : ∑ a : A, ((E x₀).mats a).mat = (1 : Matrix d₁ d₁ ℂ) := by
        have h := congrArg HermitianMat.mat (E x₀).normalized
        rwa [HermitianMat.mat_finset_sum] at h
      rw [← h1]
      simp_rw [hE_recon x₀]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul]
      have hsum1 : (∑ a : A, (p_lhs l x₀ a : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hp_sum l x₀, Complex.ofReal_one]
      rw [hsum1, one_smul]
    let G_hm : Λ → HermitianMat d₁ ℂ := fun l => ⟨G_mat l, (hG_psd l).isHermitian⟩
    let G : POVM Λ d₁ :=
      { mats := G_hm
        nonneg := fun l => HermitianMat.zero_le_iff.mpr (hG_psd l)
        normalized := by
          apply HermitianMat.ext
          rw [HermitianMat.mat_finset_sum]
          exact hG_norm }
    let P : X → PostProcessing Λ A := fun x =>
      { prob := fun l a => p_lhs l x a
        nonneg := fun l a => hp_nn l x a
        sum_one := fun l => hp_sum l x }
    refine ⟨Λ, inferInstance, G, P, fun x => ?_⟩
    apply povm_ext
    intro a
    apply HermitianMat.ext
    change ((E x).mats a).mat = (∑ l : Λ, (P x).prob l a • G.mats l).mat
    rw [HermitianMat.mat_finset_sum]
    exact hE_recon x a

/-- Contrapositive form of **Theorem 1**: for any full-Schmidt-rank pure state invariant under
permutations of the `m ≥ 2` trusted parties, a measurement set is incompatible if and only if
its steered assemblage exhibits genuine multipartite steering (`¬ IsOneSidedNonGMS`). -/
theorem theorem1_incompat_iff_gms {X A d₁ d : Type}
    [Fintype X] [Fintype A] [Fintype d₁] [Fintype d]
    [DecidableEq d₁] [DecidableEq d] [Nonempty X] [Nonempty A]
    {m : ℕ} (hm : 2 ≤ m)
    (p : d₁ → ℝ) (hp : ∀ i, 0 < p i)
    (φ : d₁ → d₁ → ℂ) (ζ : d₁ → (Fin m → d) → ℂ)
    (hφ_comp : ∀ a₁ a₂ : d₁, ∑ i : d₁, φ i a₁ * star (φ i a₂) = if a₁ = a₂ then 1 else 0)
    (hζ_orth : ∀ i j : d₁, ∑ u : Fin m → d, star (ζ i u) * ζ j u = if i = j then 1 else 0)
    (hζ_perm : ∀ (i : d₁) (π : Equiv.Perm (Fin m)) (u : Fin m → d), ζ i (u ∘ π) = ζ i u)
    (E : X → POVM A d₁) :
    let ψ : d₁ × (Fin m → d) → ℂ := fun au => ∑ i : d₁, (Real.sqrt (p i) : ℂ) * φ i au.1 * ζ i au.2
    ¬ JointlyMeasurable E ↔ ¬ IsOneSidedNonGMS (fun x a => steerMap ψ ((E x).mats a).mat) :=
  not_congr (theorem1_one_sided_di_iff hm p hp φ ζ hφ_comp hζ_orth hζ_perm E)

/-- `(m + 1)`-qubit GHZ state `|GHZ_{m+1}⟩ = (|0⟩⊗|0…0⟩ + |1⟩⊗|1…1⟩) / √2`. -/
def ghzState (m : ℕ) : Fin 2 × (Fin m → Fin 2) → ℂ :=
  fun au =>
    ∑ i : Fin 2, (Real.sqrt (1 / 2 : ℝ) : ℂ) *
      (if au.1 = i then 1 else 0) *
      (if au.2 = fun _ => i then 1 else 0)

/-- **Theorem 1 instantiated on the `(m + 1)`-qubit GHZ state** (p. 4):
for every `m ≥ 2`, a set of qubit POVMs `E` is incompatible if and only if steering `|GHZ_{m+1}⟩`
exhibits genuine multipartite steering. -/
theorem theorem1_ghz {X A : Type} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    {m : ℕ} (hm : 2 ≤ m) (E : X → POVM A (Fin 2)) :
    ¬ JointlyMeasurable E ↔
      ¬ IsOneSidedNonGMS (fun x a => steerMap (ghzState m) ((E x).mats a).mat) := by
  refine theorem1_incompat_iff_gms hm
    (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num)
    (fun i a => if a = i then 1 else 0)
    (fun i u => if u = fun _ => i then 1 else 0)
    (fun a₁ a₂ => by fin_cases a₁ <;> fin_cases a₂ <;> simp)
    (fun i j => by
      have hterm : ∀ u : Fin m → Fin 2,
          star (if u = fun _ => i then (1 : ℂ) else 0) * (if u = fun _ => j then (1 : ℂ) else 0) =
          if u = fun _ => i then (if i = j then 1 else 0) else 0 := by
        intro u
        by_cases hui : u = fun _ => i
        · subst hui
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (fun _ : Fin m => i) ≠ (fun _ : Fin m => j) := by
              intro h; exact hij (congrFun h ⟨0, by omega⟩)
            simp [hij, hne]
        · simp [hui]
      simp_rw [hterm]
      simp)
    (fun i π u => by
      have hiff : u ∘ π = (fun _ => i) ↔ u = (fun _ => i) := by
        constructor <;> intro h <;> funext r
        · have := congrFun h (π.symm r); simpa using this
        · have := congrFun h (π r); simpa using this
      by_cases hu : u = fun _ => i
      · have h1 : u ∘ π = fun _ => i := hiff.mpr hu
        have ha : (if u ∘ π = fun _ => i then (1 : ℂ) else 0) = 1 := by simp [h1]
        have hb : (if u = fun _ => i then (1 : ℂ) else 0) = 1 := by simp [hu]
        rw [ha, hb]
      · have h1 : u ∘ π ≠ fun _ => i := fun h => hu (hiff.mp h)
        have ha : (if u ∘ π = fun _ => i then (1 : ℂ) else 0) = 0 := by simp [h1]
        have hb : (if u = fun _ => i then (1 : ℂ) else 0) = 0 := by simp [hu]
        rw [ha, hb])
    E

/-- Hamming weight of a bitstring `u : Fin m → Fin 2`. -/
def bitWeight {m : ℕ} (u : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => u r = 1)).card

/-- `(m + 1)`-qubit W state `|W_{m+1}⟩ = √(m/(m+1)) |0⟩⊗|W_m⟩ + √(1/(m+1)) |1⟩⊗|0…0⟩`. -/
def wState (m : ℕ) : Fin 2 × (Fin m → Fin 2) → ℂ :=
  let p : Fin 2 → ℝ := ![((m : ℝ) / ((m : ℝ) + 1)), (1 / ((m : ℝ) + 1))]
  let ζ : Fin 2 → (Fin m → Fin 2) → ℂ := fun i u =>
    if i = 0 then (if bitWeight u = 1 then ((Real.sqrt m)⁻¹ : ℂ) else 0)
    else (if bitWeight u = 0 then 1 else 0)
  fun au => ∑ i : Fin 2, (Real.sqrt (p i) : ℂ) * (if au.1 = i then 1 else 0) * ζ i au.2

/-- **Theorem 1 instantiated on the `(m + 1)`-qubit W state** (p. 4):
for every `m ≥ 2`, a set of qubit POVMs `E` is incompatible if and only if steering `|W_{m+1}⟩`
exhibits genuine multipartite steering. -/
theorem theorem1_w_state {X A : Type} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    {m : ℕ} (hm : 2 ≤ m) (E : X → POVM A (Fin 2)) :
    ¬ JointlyMeasurable E ↔
      ¬ IsOneSidedNonGMS (fun x a => steerMap (wState m) ((E x).mats a).mat) := by
  let p : Fin 2 → ℝ := ![((m : ℝ) / ((m : ℝ) + 1)), (1 / ((m : ℝ) + 1))]
  let ζ : Fin 2 → (Fin m → Fin 2) → ℂ := fun i u =>
    if i = 0 then (if bitWeight u = 1 then ((Real.sqrt m)⁻¹ : ℂ) else 0)
    else (if bitWeight u = 0 then 1 else 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hp : ∀ i : Fin 2, 0 < p i := by
    intro i; fin_cases i <;> simp [p] <;> positivity
  have hwt_perm : ∀ (π : Equiv.Perm (Fin m)) (u : Fin m → Fin 2),
      bitWeight (u ∘ π) = bitWeight u := by
    intro π u
    unfold bitWeight
    refine Finset.card_bij (fun r _ => π r)
      (fun r hr => by simpa using hr)
      (fun r₁ _ r₂ _ h => π.injective h)
      (fun r hr => ⟨π.symm r, by simpa using hr, by simp⟩)
  have hcard1 : (Finset.univ.filter (fun u : Fin m → Fin 2 => bitWeight u = 1)).card = m := by
    trans (Finset.univ : Finset (Fin m)).card
    · symm
      refine Finset.card_bij (fun (r : Fin m) _ => fun k : Fin m => if k = r then (1 : Fin 2) else 0)
        (fun r _ => by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold bitWeight
          have hf : Finset.univ.filter (fun k : Fin m => (if k = r then (1 : Fin 2) else 0) = 1) =
              {r} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            split_ifs with hkr <;> simp [hkr]
          rw [hf, Finset.card_singleton])
        (fun r₁ _ r₂ _ heq => by
          have h := congrFun heq r₁
          by_contra hne
          simp [hne] at h)
        (fun u hu => by
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hu).2
          refine ⟨r, Finset.mem_univ r, ?_⟩
          funext k
          have hmem : k ∈ Finset.univ.filter (fun k : Fin m => u k = 1) ↔ k = r := by
            rw [hr, Finset.mem_singleton]
          have hu1 : u k = 1 ↔ k = r := by simpa using hmem
          by_cases hkr : k = r
          · subst hkr
            simp only [↓reduceIte]
            exact (hu1.mpr rfl).symm
          · have hne : u k ≠ 1 := fun h => hkr (hu1.mp h)
            have h0 : u k = 0 := by
              generalize u k = x at hne ⊢
              fin_cases x
              · rfl
              · exact (hne rfl).elim
            simp [hkr, h0])
    · exact Finset.card_fin m
  have hcard0 : (Finset.univ.filter (fun u : Fin m → Fin 2 => bitWeight u = 0)).card = 1 := by
    have hf : Finset.univ.filter (fun u : Fin m → Fin 2 => bitWeight u = 0) = {fun _ => 0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bitWeight,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h; funext r
        have hne : u r ≠ 1 := h (x := r) trivial
        generalize u r = x at hne ⊢
        fin_cases x
        · rfl
        · exact (hne rfl).elim
      · intro h r _; subst h; simp
    rw [hf, Finset.card_singleton]
  refine theorem1_incompat_iff_gms hm p hp
    (fun i a => if a = i then 1 else 0) ζ
    (fun a₁ a₂ => by fin_cases a₁ <;> fin_cases a₂ <;> simp)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> dsimp only [ζ]
      · simp only [Fin.zero_eta, ↓reduceIte]
        have hterm : ∀ u : Fin m → Fin 2,
            star (if bitWeight u = 1 then ((Real.sqrt m)⁻¹ : ℂ) else 0) *
              (if bitWeight u = 1 then ((Real.sqrt m)⁻¹ : ℂ) else 0) =
            if bitWeight u = 1 then (((m : ℝ) : ℂ)⁻¹) else 0 := by
          intro u
          split_ifs with hu
          · rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
              ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le]
          · simp
        rw [Finset.sum_congr rfl fun u _ => hterm u]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard1, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm_pos.ne')
      · simp only [Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq]
        refine Finset.sum_eq_zero fun u _ => ?_
        split_ifs with h1 h0 <;> simp_all
      · simp only [Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte, Fin.zero_eta, Fin.mk_one]
        refine Finset.sum_eq_zero fun u _ => ?_
        split_ifs with h0 h1 <;> simp_all
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, h10, ↓reduceIte]
        have hterm : ∀ u : Fin m → Fin 2,
            star (if bitWeight u = 0 then (1 : ℂ) else 0) *
              (if bitWeight u = 0 then (1 : ℂ) else 0) =
            if bitWeight u = 0 then 1 else 0 := by
          intro u; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun u _ => hterm u]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard0]
        simp)
    (fun i π u => by
      dsimp only [ζ]
      rw [hwt_perm π u])
    E

/-! ## Section 3: Theorem 2 (Noisy Pauli X, Y separation, Eqs. (10), (14)–(16)) -/

/-- Sign convention matching `binaryQubitPOVM`: `false ↦ +1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Pauli `X` and `Y` unit Bloch vectors indexed by `Fin 2`: `0 ↦ (1,0,0)`, `1 ↦ (0,1,0)`. -/
def pauliXYVec : Fin 2 → Bloch3 := ![ ![1, 0, 0], ![0, 1, 0] ]

/-- Visibility parameter `η = 2^{-1/4}` in Theorem 2. -/
def etaThm2 : ℝ := (Real.sqrt (Real.sqrt 2))⁻¹

/-- Coefficient `α = (√2 - 1) / (2 · 2^{1/4})` in Eqs. (14)–(15). -/
def alphaThm2 : ℝ := (Real.sqrt 2 - 1) / (2 * Real.sqrt (Real.sqrt 2))

/-- Coefficient `β = 1 / (2 · 2^{1/4}) - α = (2 - √2) / (2 · 2^{1/4})` in Eqs. (14)–(15). -/
def betaThm2 : ℝ := 1 / (2 * Real.sqrt (Real.sqrt 2)) - alphaThm2

/-- Basic positivity and bounds on `η = 2^{-1/4}`: `0 < 1/√2 < η ≤ 1`. -/
theorem etaThm2_bounds :
    0 < etaThm2 ∧ etaThm2 ≤ 1 ∧ (Real.sqrt 2)⁻¹ < etaThm2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs4_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hs2_pos
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs4_gt1 : 1 < Real.sqrt (Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num), one_pow]; exact hs2_gt1
  have hs4_lt_s2 : Real.sqrt (Real.sqrt 2) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt hs2_pos.le]
  refine ⟨inv_pos.mpr hs4_pos, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ hs4_gt1.le
  · exact inv_strictAnti₀ hs4_pos hs4_lt_s2

/-- Noisy Pauli `X` measurement `M_{±|0} = (I ± 2^{-1/4} σ_X) / 2`. -/
def noisyPauliX : POVM Bool (Fin 2) :=
  unbiasedQubitPOVM etaThm2 (eqUnitVec 0)
    etaThm2_bounds.1.le etaThm2_bounds.2.1 (blochNorm_eqUnitVec 0)

/-- Noisy Pauli `Y` measurement `M_{±|1} = (I ± 2^{-1/4} σ_Y) / 2`. -/
def noisyPauliY : POVM Bool (Fin 2) :=
  unbiasedQubitPOVM etaThm2 (eqUnitVec (Real.pi / 2))
    etaThm2_bounds.1.le etaThm2_bounds.2.1 (blochNorm_eqUnitVec (Real.pi / 2))

/-- Pair of noisy Pauli `X, Y` measurements in Theorem 2, indexed by `Fin 2`. -/
def noisyPauliFamily : Fin 2 → POVM Bool (Fin 2) := ![noisyPauliX, noisyPauliY]

/-- **Theorem 2 (Part 1 — Incompatibility of the noisy Pauli `X, Y` measurements)**:
Because `η = 2^{-1/4} > 1/√2`, the pair `{M_{±|0}, M_{±|1}}` is NOT jointly measurable. -/
theorem theorem2_noisyPauli_incompatible :
    ¬ JointlyMeasurablePair noisyPauliX noisyPauliY ∧ ¬ JointlyMeasurable noisyPauliFamily := by
  have hpair : ¬ JointlyMeasurablePair noisyPauliX noisyPauliY := by
    rw [noisyPauliX, noisyPauliY, corollary1_two_unbiased_iff
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2 - 0)
      (by linarith [Real.pi_pos] : Real.pi / 2 - 0 ≤ Real.pi)
      etaThm2_bounds.1.le etaThm2_bounds.2.1]
    have htrig : Real.sin ((Real.pi / 2 - 0) / 2) + Real.cos ((Real.pi / 2 - 0) / 2) =
        Real.sqrt 2 := by
      have harg : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
      rw [harg, Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    rw [htrig]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hgt : 1 < etaThm2 * Real.sqrt 2 := by
      have h1 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 < etaThm2 * Real.sqrt 2 :=
        mul_lt_mul_of_pos_right etaThm2_bounds.2.2 hs2_pos
      rwa [inv_mul_cancel₀ hs2_pos.ne'] at h1
    linarith
  refine ⟨hpair, fun hfam => hpair ?_⟩
  rcases hfam with ⟨Λ, hFinΛ, G, P, hP⟩
  exact ⟨Λ, hFinΛ, G, P 0, P 1, hP 0, hP 1⟩

/-- Explicit operator `G_{a₀, a₁, b|y}` from Eq. (14) on `Fin 2 × Fin 2`. -/
def thm2G (a₀ a₁ : Bool) (y : Fin 2) (b : Bool) : HermitianMat (Fin 2 × Fin 2) ℂ :=
  (blochEffect (1 / 4) ![alphaThm2 * boolSign a₀, alphaThm2 * boolSign a₁, 0]).kronecker
    ((1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)) +
  (blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign a₀,
    (1 / (4 * Real.sqrt 2)) * boolSign a₁, 0]).kronecker
    ((boolSign b / 4) • pauliDot (pauliXYVec y))

/-- Explicit operator `H_{b₀, b₁, a|x}` from Eq. (15) on `Fin 2 × Fin 2`. -/
def thm2H (b₀ b₁ : Bool) (x : Fin 2) (a : Bool) : HermitianMat (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)).kronecker
    (blochEffect (1 / 4) ![alphaThm2 * boolSign b₀, alphaThm2 * boolSign b₁, 0]) +
  ((boolSign a / 4) • pauliDot (pauliXYVec x)).kronecker
    (blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign b₀,
      (1 / (4 * Real.sqrt 2)) * boolSign b₁, 0])

/-- Exact algebraic identities linking `α`, `β`, `η`, and `1/(4√2)` in Theorem 2. -/
theorem thm2_coeff_identities :
    alphaThm2 + betaThm2 = etaThm2 / 2 ∧
    0 < 1 / (4 * Real.sqrt 2) - alphaThm2 ∧
    1 / 4 + betaThm2 = Real.sqrt 2 * (alphaThm2 + 1 / (4 * Real.sqrt 2)) ∧
    1 / 4 - betaThm2 = Real.sqrt 2 * (1 / (4 * Real.sqrt 2) - alphaThm2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs4_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4_sq : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt hs2_pos.le
  have h1 : alphaThm2 + betaThm2 = etaThm2 / 2 := by
    unfold betaThm2 alphaThm2 etaThm2
    field_simp [hs4_pos.ne']
    ring
  have h4_gt : 0 < 4 - 2 * Real.sqrt 2 := by nlinarith
  have hs4_gt : 4 - 2 * Real.sqrt 2 < Real.sqrt (Real.sqrt 2) := by
    have hsq_lt : (4 - 2 * Real.sqrt 2) ^ 2 < Real.sqrt (Real.sqrt 2) ^ 2 := by
      have h17 : 24 < 17 * Real.sqrt 2 := by nlinarith
      nlinarith
    nlinarith
  have h2 : 0 < 1 / (4 * Real.sqrt 2) - alphaThm2 := by
    unfold alphaThm2
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1 / 4 + betaThm2 = Real.sqrt 2 * (alphaThm2 + 1 / (4 * Real.sqrt 2)) := by
    unfold betaThm2 alphaThm2
    field_simp [hs2_pos.ne', hs4_pos.ne']
    nlinarith
  have h4 : 1 / 4 - betaThm2 = Real.sqrt 2 * (1 / (4 * Real.sqrt 2) - alphaThm2) := by
    unfold betaThm2 alphaThm2
    field_simp [hs2_pos.ne', hs4_pos.ne']
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

private lemma kronecker_add_left_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A B : HermitianMat d₁ ℂ) (C : HermitianMat d₂ ℂ) :
    (A + B).kronecker C = A.kronecker C + B.kronecker C := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_add, Matrix.add_apply,
    Matrix.kroneckerMap_apply, add_mul]

private lemma kronecker_add_right_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B C : HermitianMat d₂ ℂ) :
    A.kronecker (B + C) = A.kronecker B + A.kronecker C := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_add, Matrix.add_apply,
    Matrix.kroneckerMap_apply, mul_add]

private lemma kronecker_smul_left_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (c : ℝ) (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (c • A).kronecker B = c • (A.kronecker B) := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]

private lemma kronecker_smul_right_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (c : ℝ) (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    A.kronecker (c • B) = c • (A.kronecker B) := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Complex.real_smul, mul_left_comm]

private lemma kronecker_sub_right_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B C : HermitianMat d₂ ℂ) :
    A.kronecker (B - C) = A.kronecker B - A.kronecker C := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_sub, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, mul_sub]

private lemma kronecker_sub_left_hm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A B : HermitianMat d₁ ℂ) (C : HermitianMat d₂ ℂ) :
    (A - B).kronecker C = A.kronecker C - B.kronecker C := by
  apply HermitianMat.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_sub, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, sub_mul]

private lemma thm2_A_pm_nonneg (s₀ s₁ : Bool) :
    let A₁ := blochEffect (1 / 4) ![alphaThm2 * boolSign s₀, alphaThm2 * boolSign s₁, 0]
    let A₂ := blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign s₀,
      (1 / (4 * Real.sqrt 2)) * boolSign s₁, 0]
    0 ≤ A₁ + A₂ ∧ 0 ≤ A₁ - A₂ := by
  obtain ⟨_, hdiff_pos, hadd_eq, hsub_eq⟩ := thm2_coeff_identities
  have hs0_sq : boolSign s₀ ^ 2 = 1 := by cases s₀ <;> simp [boolSign]
  have hs1_sq : boolSign s₁ ^ 2 = 1 := by cases s₁ <;> simp [boolSign]
  have hα_pos : 0 < alphaThm2 := by
    unfold alphaThm2
    have hs2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs4_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
    exact div_pos (by linarith) (by linarith)
  have hsum_pos : 0 ≤ alphaThm2 + 1 / (4 * Real.sqrt 2) := by positivity
  have hnorm_formula : ∀ c : ℝ,
      blochNorm ![c * boolSign s₀, c * boolSign s₁, 0] = |c| * Real.sqrt 2 := by
    intro c
    unfold blochNorm blochNormSq
    have hsq : (c * boolSign s₀) ^ 2 + (c * boolSign s₁) ^ 2 + 0 ^ 2 = c ^ 2 * 2 := by
      have : (c * boolSign s₀) ^ 2 = c ^ 2 * boolSign s₀ ^ 2 := by ring
      have : (c * boolSign s₁) ^ 2 = c ^ 2 * boolSign s₁ ^ 2 := by ring
      nlinarith [hs0_sq, hs1_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  constructor
  · have heq :
        blochEffect (1 / 4) ![alphaThm2 * boolSign s₀, alphaThm2 * boolSign s₁, 0] +
        blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign s₀,
          (1 / (4 * Real.sqrt 2)) * boolSign s₁, 0] =
        blochEffect (1 / 4 + betaThm2)
          ![(alphaThm2 + 1 / (4 * Real.sqrt 2)) * boolSign s₀,
            (alphaThm2 + 1 / (4 * Real.sqrt 2)) * boolSign s₁, 0] := by
      apply HermitianMat.ext
      unfold blochEffect pauliDot
      ext i j
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_zero, zero_mul, add_zero]
      ring
    rw [heq, blochEffect_nonneg_iff, hnorm_formula, abs_of_nonneg hsum_pos, hadd_eq, mul_comm]
  · have heq :
        blochEffect (1 / 4) ![alphaThm2 * boolSign s₀, alphaThm2 * boolSign s₁, 0] -
        blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign s₀,
          (1 / (4 * Real.sqrt 2)) * boolSign s₁, 0] =
        blochEffect (1 / 4 - betaThm2)
          ![(alphaThm2 - 1 / (4 * Real.sqrt 2)) * boolSign s₀,
            (alphaThm2 - 1 / (4 * Real.sqrt 2)) * boolSign s₁, 0] := by
      apply HermitianMat.ext
      unfold blochEffect pauliDot
      ext i j
      simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero, zero_mul,
        add_zero]
      ring
    rw [heq, blochEffect_nonneg_iff, hnorm_formula]
    have habs : |alphaThm2 - 1 / (4 * Real.sqrt 2)| = 1 / (4 * Real.sqrt 2) - alphaThm2 := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs, hsub_eq, mul_comm]

private lemma thm2_P_pm_nonneg (y : Fin 2) (b : Bool) :
    0 ≤ (1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + (boolSign b / 4) • pauliDot (pauliXYVec y) ∧
    0 ≤ (1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) - (boolSign b / 4) • pauliDot (pauliXYVec y) := by
  have hy_norm : blochNorm (pauliXYVec y) = 1 := by
    fin_cases y <;> simp [pauliXYVec, blochNorm, blochNormSq]
  have hb_abs : |boolSign b| = 1 := by cases b <;> simp [boolSign]
  have h1 : (1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
      (boolSign b / 4) • pauliDot (pauliXYVec y) =
      blochEffect (1 / 4) ((boolSign b / 4) • pauliXYVec y) := by
    unfold blochEffect pauliDot
    apply HermitianMat.ext; ext i j
    simp only [HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have h2 : (1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) -
      (boolSign b / 4) • pauliDot (pauliXYVec y) =
      blochEffect (1 / 4) ((-(boolSign b / 4)) • pauliXYVec y) := by
    unfold blochEffect pauliDot
    apply HermitianMat.ext; ext i j
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast; ring
  constructor
  · rw [h1, blochEffect_nonneg_iff, blochNorm_smul, hy_norm, mul_one, abs_div, hb_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [h2, blochEffect_nonneg_iff, blochNorm_smul, hy_norm, mul_one, abs_neg, abs_div, hb_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]

/-- **Positivity of Eq. (14) operators**: `G_{a₀, a₁, b|y} ≥ 0` for all `a₀, a₁, y, b`. -/
theorem thm2G_nonneg (a₀ a₁ : Bool) (y : Fin 2) (b : Bool) : 0 ≤ thm2G a₀ a₁ y b := by
  let A₁ := blochEffect (1 / 4) ![alphaThm2 * boolSign a₀, alphaThm2 * boolSign a₁, 0]
  let A₂ := blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign a₀,
    (1 / (4 * Real.sqrt 2)) * boolSign a₁, 0]
  let B₁ : HermitianMat (Fin 2) ℂ := (1 / 4 : ℝ) • 1
  let B₂ : HermitianMat (Fin 2) ℂ := (boolSign b / 4) • pauliDot (pauliXYVec y)
  have hA := thm2_A_pm_nonneg a₀ a₁
  have hB := thm2_P_pm_nonneg y b
  have hdecomp : thm2G a₀ a₁ y b =
      (1 / 2 : ℝ) • ((A₁ + A₂).kronecker (B₁ + B₂) + (A₁ - A₂).kronecker (B₁ - B₂)) := by
    rw [kronecker_add_left_hm, kronecker_add_right_hm, kronecker_add_right_hm,
      kronecker_sub_left_hm, kronecker_sub_right_hm, kronecker_sub_right_hm]
    apply HermitianMat.ext; ext i j
    simp only [thm2G, A₁, A₂, B₁, B₂, HermitianMat.mat_add, HermitianMat.mat_sub,
      HermitianMat.mat_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast
    ring
  rw [hdecomp]
  exact smul_nonneg (by norm_num)
    (add_nonneg (HermitianMat.kronecker_nonneg hA.1 hB.1) (HermitianMat.kronecker_nonneg hA.2 hB.2))

/-- **Positivity of Eq. (15) operators**: `H_{b₀, b₁, a|x} ≥ 0` for all `b₀, b₁, x, a`. -/
theorem thm2H_nonneg (b₀ b₁ : Bool) (x : Fin 2) (a : Bool) : 0 ≤ thm2H b₀ b₁ x a := by
  let A₁ := blochEffect (1 / 4) ![alphaThm2 * boolSign b₀, alphaThm2 * boolSign b₁, 0]
  let A₂ := blochEffect betaThm2 ![(1 / (4 * Real.sqrt 2)) * boolSign b₀,
    (1 / (4 * Real.sqrt 2)) * boolSign b₁, 0]
  let B₁ : HermitianMat (Fin 2) ℂ := (1 / 4 : ℝ) • 1
  let B₂ : HermitianMat (Fin 2) ℂ := (boolSign a / 4) • pauliDot (pauliXYVec x)
  have hA := thm2_A_pm_nonneg b₀ b₁
  have hB := thm2_P_pm_nonneg x a
  have hdecomp : thm2H b₀ b₁ x a =
      (1 / 2 : ℝ) • ((B₁ + B₂).kronecker (A₁ + A₂) + (B₁ - B₂).kronecker (A₁ - A₂)) := by
    rw [kronecker_add_left_hm, kronecker_add_right_hm, kronecker_add_right_hm,
      kronecker_sub_left_hm, kronecker_sub_right_hm, kronecker_sub_right_hm]
    apply HermitianMat.ext; ext i j
    simp only [thm2H, A₁, A₂, B₁, B₂, HermitianMat.mat_add, HermitianMat.mat_sub,
      HermitianMat.mat_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast
    ring
  rw [hdecomp]
  exact smul_nonneg (by norm_num)
    (add_nonneg (HermitianMat.kronecker_nonneg hB.1 hA.1) (HermitianMat.kronecker_nonneg hB.2 hA.2))

/-- **No-signaling marginal of `G_{a₀, a₁, b|y}`**: `∑_b G_{a₀, a₁, b|y}` is independent of `y`. -/
theorem thm2G_sum_b (a₀ a₁ : Bool) (y : Fin 2) :
    ∑ b : Bool, thm2G a₀ a₁ y b =
      (blochEffect (1 / 4) ![alphaThm2 * boolSign a₀, alphaThm2 * boolSign a₁, 0]).kronecker
        ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)) := by
  rw [Fintype.sum_bool]
  apply HermitianMat.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [thm2G, boolSign, ↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- **No-signaling marginal of `H_{b₀, b₁, a|x}`**: `∑_a H_{b₀, b₁, a|x}` is independent of `x`. -/
theorem thm2H_sum_a (b₀ b₁ : Bool) (x : Fin 2) :
    ∑ a : Bool, thm2H b₀ b₁ x a =
      ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)).kronecker
        (blochEffect (1 / 4) ![alphaThm2 * boolSign b₀, alphaThm2 * boolSign b₁, 0]) := by
  rw [Fintype.sum_bool]
  apply HermitianMat.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [thm2H, boolSign, ↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- **Eq. (10) bipartite operator decomposition** for two measurement sets `A, B`. -/
def AdmitsEq10Decomp {X Y OutA OutB dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (A : X → POVM OutA dA) (B : Y → POVM OutB dB) : Prop :=
  ∃ (Λ M : Type) (_ : Fintype Λ) (_ : Fintype M)
    (pA : Λ → X → OutA → ℝ)
    (G : Λ → Y → OutB → HermitianMat (dA × dB) ℂ) (G_marg : Λ → HermitianMat (dA × dB) ℂ)
    (pB : M → Y → OutB → ℝ)
    (H : M → X → OutA → HermitianMat (dA × dB) ℂ) (H_marg : M → HermitianMat (dA × dB) ℂ),
    (∀ l x a, 0 ≤ pA l x a) ∧ (∀ l x, ∑ a, pA l x a = 1) ∧
    (∀ l y b, 0 ≤ G l y b) ∧ (∀ l y, ∑ b, G l y b = G_marg l) ∧
    (∀ μ y b, 0 ≤ pB μ y b) ∧ (∀ μ y, ∑ b, pB μ y b = 1) ∧
    (∀ μ x a, 0 ≤ H μ x a) ∧ (∀ μ x, ∑ a, H μ x a = H_marg μ) ∧
    (∀ x y a b, ((A x).mats a).kronecker ((B y).mats b) =
      (∑ l : Λ, pA l x a • G l y b) + (∑ μ : M, pB μ y b • H μ x a))

private lemma noisyPauliFamily_mats_eq (x : Fin 2) (a : Bool) :
    (noisyPauliFamily x).mats a =
      (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
      ((boolSign a * etaThm2) / 2) • pauliDot (pauliXYVec x) := by
  fin_cases x <;> cases a <;>
  · simp only [noisyPauliFamily, noisyPauliX, noisyPauliY, unbiasedQubitPOVM, binaryQubitPOVM,
      blochEffect, pauliDot, eqUnitVec, pauliXYVec, boolSign, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, ↓reduceIte, Bool.false_eq_true,
      zero_add, add_zero, sub_zero, mul_zero, mul_one, zero_smul, smul_smul, neg_mul, one_mul]
    congr 1
    congr 1
    ring

/-- **Theorem 2 (Part 2 — Exact Eq. (16) / Eq. (10) decomposition of noisy Pauli `X, Y`)**:
The explicit PSD operators `thm2G` and `thm2H` satisfy
`M_{a|x} ⊗ M_{b|y} = ∑_{a_{x⊕1}} G_{a₀, a₁, b|y} + ∑_{b_{y⊕1}} H_{b₀, b₁, a|x}`
for all `x, y ∈ {0, 1}` and `a, b ∈ Bool`. -/
theorem theorem2_eq16_decomp (x y : Fin 2) (a b : Bool) :
    ((noisyPauliFamily x).mats a).kronecker ((noisyPauliFamily y).mats b) =
      (∑ p : Bool × Bool,
        (if (if x = 0 then p.1 else p.2) = a then (1 : ℝ) else 0) • thm2G p.1 p.2 y b) +
      (∑ q : Bool × Bool,
        (if (if y = 0 then q.1 else q.2) = b then (1 : ℝ) else 0) • thm2H q.1 q.2 x a) := by
  have hab : alphaThm2 + betaThm2 = etaThm2 / 2 := thm2_coeff_identities.1
  have heta_sq : etaThm2 ^ 2 = (Real.sqrt 2)⁻¹ := by
    unfold etaThm2
    rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]
  rw [noisyPauliFamily_mats_eq x a, noisyPauliFamily_mats_eq y b]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply HermitianMat.ext
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h10 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
  fin_cases x <;> fin_cases y <;> cases a <;> cases b <;>
  · simp only [Fin.zero_eta, h10, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      zero_smul, one_smul, add_zero, zero_add,
      thm2G, thm2H, blochEffect, pauliDot, pauliXYVec, boolSign,
      HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.real_smul]
    have hαβ : (alphaThm2 : ℂ) + (betaThm2 : ℂ) = (etaThm2 : ℂ) / 2 := by
      exact_mod_cast hab
    have hη2 : (etaThm2 : ℂ) ^ 2 = ((Real.sqrt 2 : ℂ))⁻¹ := by
      exact_mod_cast heta_sq
    have hβ : (betaThm2 : ℂ) = (etaThm2 : ℂ) / 2 - (alphaThm2 : ℂ) := by
      linear_combination hαβ
    push_cast
    rw [hβ]
    ring_nf
    rw [hη2]
    ring

/-- The noisy Pauli `X, Y` measurements admit the Eq. (10) decomposition. -/
theorem theorem2_admits_eq10 : AdmitsEq10Decomp noisyPauliFamily noisyPauliFamily := by
  refine ⟨Bool × Bool, Bool × Bool, inferInstance, inferInstance,
    fun p x a => if (if x = 0 then p.1 else p.2) = a then 1 else 0,
    fun p y b => thm2G p.1 p.2 y b,
    fun p => (blochEffect (1 / 4) ![alphaThm2 * boolSign p.1, alphaThm2 * boolSign p.2, 0]).kronecker
      ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)),
    fun q y b => if (if y = 0 then q.1 else q.2) = b then 1 else 0,
    fun q x a => thm2H q.1 q.2 x a,
    fun q => ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)).kronecker
      (blochEffect (1 / 4) ![alphaThm2 * boolSign q.1, alphaThm2 * boolSign q.2, 0]),
    fun p x a => by dsimp only; split_ifs <;> norm_num,
    fun p x => by simp,
    fun p y b => thm2G_nonneg p.1 p.2 y b,
    fun p y => thm2G_sum_b p.1 p.2 y,
    fun q y b => by dsimp only; split_ifs <;> norm_num,
    fun q y => by simp,
    fun q x a => thm2H_nonneg q.1 q.2 x a,
    fun q x => thm2H_sum_a q.1 q.2 x,
    fun x y a b => theorem2_eq16_decomp x y a b⟩

/-! ## Section 4: Theorem 3 (Two-sided DI characterization, Eqs. (9) & (11)) and Multipartite Non-GMS -/

/-- Left-subsystem steering map `σ_E = Tr_{AB}((E ⊗ I_C) ρ)` on a bipartite/tripartite state
`ρ : MState (dAB × dC)`. -/
def leftSteerOp {dAB dC : Type*} [Fintype dAB] [Fintype dC] [DecidableEq dAB] [DecidableEq dC]
    (ρ : MState (dAB × dC)) (E : Matrix dAB dAB ℂ) : Matrix dC dC ℂ :=
  ((E ⊗ₖ (1 : Matrix dC dC ℂ)) * ρ.m).traceLeft

private lemma traceLeft_kronecker_one_mul_posSemidef {dL dR : Type*}
    [Fintype dL] [Fintype dR] [DecidableEq dL] [DecidableEq dR]
    {E : Matrix dL dL ℂ} (hE : E.PosSemidef)
    {M : Matrix (dL × dR) (dL × dR) ℂ} (hM : M.PosSemidef) :
    (((E ⊗ₖ (1 : Matrix dR dR ℂ)) * M).traceLeft).PosSemidef := by
  let EH : HermitianMat dL ℂ := ⟨E, hE.isHermitian⟩
  have hEH : 0 ≤ EH := HermitianMat.zero_le_iff.mpr hE
  let S : Matrix dL dL ℂ := EH.sqrt.mat
  have hS_eq : Sᴴ * S = E := by rw [EH.sqrt.H, HermitianMat.sqrt_sq hEH]; rfl
  have hmat : ((E ⊗ₖ (1 : Matrix dR dR ℂ)) * M).traceLeft =
      ((S ⊗ₖ (1 : Matrix dR dR ℂ)) * M * (S ⊗ₖ (1 : Matrix dR dR ℂ))ᴴ).traceLeft := by
    ext c₁ c₂
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    have hL :
        ∑ a : dL, ∑ x : dL, ∑ y : dR,
          (E a x * (if c₁ = y then (1 : ℂ) else 0)) * M (x, y) (a, c₂) =
        ∑ a : dL, ∑ x : dL, E a x * M (x, c₁) (a, c₂) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      have ht : ∀ y : dR,
          (E a x * (if c₁ = y then (1 : ℂ) else 0)) * M (x, y) (a, c₂) =
          if y = c₁ then E a x * M (x, c₁) (a, c₂) else 0 := by
        intro y; by_cases hy : y = c₁
        · subst hy; simp
        · have hy' : c₁ ≠ y := Ne.symm hy; simp [hy, hy']
      simp_rw [ht]; simp
    have hR :
        ∑ k : dL, ∑ a : dL, ∑ y₂ : dR,
          (∑ x : dL, ∑ y₁ : dR,
            (S k x * (if c₁ = y₁ then (1 : ℂ) else 0)) * M (x, y₁) (a, y₂)) *
            star (S k a * (if c₂ = y₂ then (1 : ℂ) else 0)) =
        ∑ k : dL, ∑ a : dL, ∑ x : dL, S k x * star (S k a) * M (x, c₁) (a, c₂) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      have ht2 : ∀ y₂ : dR,
          (∑ x : dL, ∑ y₁ : dR,
            (S k x * (if c₁ = y₁ then (1 : ℂ) else 0)) * M (x, y₁) (a, y₂)) *
            star (S k a * (if c₂ = y₂ then (1 : ℂ) else 0)) =
          if y₂ = c₂ then (∑ x : dL, S k x * M (x, c₁) (a, c₂)) * star (S k a) else 0 := by
        intro y₂; by_cases hy2 : y₂ = c₂
        · subst hy2
          simp only [↓reduceIte, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          have ht1 : ∀ y₁ : dR,
              (S k x * (if c₁ = y₁ then (1 : ℂ) else 0)) * M (x, y₁) (a, y₂) =
              if y₁ = c₁ then S k x * M (x, c₁) (a, y₂) else 0 := by
            intro y₁; by_cases hy1 : y₁ = c₁
            · subst hy1; simp
            · have hy1' : c₁ ≠ y₁ := Ne.symm hy1; simp [hy1, hy1']
          simp_rw [ht1]; simp
        · have hy2' : c₂ ≠ y₂ := Ne.symm hy2; simp [hy2, hy2']
      simp_rw [ht2]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hL, hR]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hEax : E a x = (Sᴴ * S) a x := by rw [hS_eq]
    rw [hEax, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => by
      simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hmat]
  exact (hM.mul_mul_conjTranspose_same _).traceLeft

/-- `leftSteerOp ρ` preserves positive semidefiniteness. -/
theorem leftSteerOp_posSemidef {dAB dC : Type*} [Fintype dAB] [Fintype dC]
    [DecidableEq dAB] [DecidableEq dC]
    (ρ : MState (dAB × dC)) {E : Matrix dAB dAB ℂ} (hE : E.PosSemidef) :
    (leftSteerOp ρ E).PosSemidef :=
  traceLeft_kronecker_one_mul_posSemidef hE (HermitianMat.zero_le_iff.mp ρ.nonneg)

/-- `leftSteerOp ρ` is additive. -/
theorem leftSteerOp_add {dAB dC : Type*} [Fintype dAB] [Fintype dC]
    [DecidableEq dAB] [DecidableEq dC]
    (ρ : MState (dAB × dC)) (E₁ E₂ : Matrix dAB dAB ℂ) :
    leftSteerOp ρ (E₁ + E₂) = leftSteerOp ρ E₁ + leftSteerOp ρ E₂ := by
  ext c₁ c₂
  unfold leftSteerOp
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, add_mul, Finset.sum_add_distrib]

/-- `leftSteerOp ρ` commutes with scalar multiplication. -/
theorem leftSteerOp_smul {dAB dC : Type*} [Fintype dAB] [Fintype dC]
    [DecidableEq dAB] [DecidableEq dC]
    (ρ : MState (dAB × dC)) (c : ℂ) (E : Matrix dAB dAB ℂ) :
    leftSteerOp ρ (c • E) = c • leftSteerOp ρ E := by
  ext c₁ c₂
  unfold leftSteerOp
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `leftSteerOp ρ` commutes with finite sums. -/
theorem leftSteerOp_sum {ι dAB dC : Type*} [Fintype dAB] [Fintype dC]
    [DecidableEq dAB] [DecidableEq dC]
    (ρ : MState (dAB × dC)) (s : Finset ι) (E : ι → Matrix dAB dAB ℂ) :
    leftSteerOp ρ (∑ k ∈ s, E k) = ∑ k ∈ s, leftSteerOp ρ (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext c₁ c₂; simp [leftSteerOp, Matrix.traceLeft]
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.sum_insert hks, leftSteerOp_add, ih]

/-- A bipartite correlation `q(a, b | x, y)` is quantum if it arises from local POVMs on a
finite-dimensional bipartite quantum state `ρ`. -/
def IsQuantumCorrelation {X Y OutA OutB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    (q : X → Y → OutA → OutB → ℝ) : Prop :=
  ∃ (d₁ d₂ : Type) (_ : Fintype d₁) (_ : Fintype d₂)
    (_ : DecidableEq d₁) (_ : DecidableEq d₂)
    (ρ : MState (d₁ × d₂)) (E₁ : X → POVM OutA d₁) (E₂ : Y → POVM OutB d₂),
    ∀ x y a b, q x y a b = bipartiteJointProb ρ (E₁ x) (E₂ y) a b

/-- **Two-sided DI non-GMS (biseparable) assemblage** (Eq. (9)):
A steered assemblage `σ_{ab|xy}` on Charlie (`dC`) does not exhibit genuine multipartite steering
if it decomposes into three biseparable components corresponding to `A | BC`, `B | AC`, and
`AB | C` (with quantum correlation `q_ν(a, b | x, y)`). -/
def IsTwoSidedNonGMS {X Y OutA OutB dC : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dC] [DecidableEq dC]
    (σ : X → Y → OutA → OutB → Matrix dC dC ℂ) : Prop :=
  ∃ (Λ M N : Type) (_ : Fintype Λ) (_ : Fintype M) (_ : Fintype N)
    (pA : Λ → X → OutA → ℝ)
    (σB : Λ → Y → OutB → Matrix dC dC ℂ) (ρB : Λ → Matrix dC dC ℂ)
    (pB : M → Y → OutB → ℝ)
    (σA : M → X → OutA → Matrix dC dC ℂ) (ρA : M → Matrix dC dC ℂ)
    (q : N → X → Y → OutA → OutB → ℝ) (ρC : N → Matrix dC dC ℂ),
    (∀ l x a, 0 ≤ pA l x a) ∧ (∀ l x, ∑ a, pA l x a = 1) ∧
    (∀ l y b, (σB l y b).PosSemidef) ∧ (∀ l y, ∑ b, σB l y b = ρB l) ∧
    (∀ μ y b, 0 ≤ pB μ y b) ∧ (∀ μ y, ∑ b, pB μ y b = 1) ∧
    (∀ μ x a, (σA μ x a).PosSemidef) ∧ (∀ μ x, ∑ a, σA μ x a = ρA μ) ∧
    (∀ ν, IsQuantumCorrelation (q ν)) ∧ (∀ ν, (ρC ν).PosSemidef) ∧
    (∀ x y a b, σ x y a b =
      (∑ l : Λ, (pA l x a : ℂ) • σB l y b) +
      (∑ μ : M, (pB μ y b : ℂ) • σA μ x a) +
      (∑ ν : N, (q ν x y a b : ℂ) • ρC ν))

/-- **Eq. (11) generalized bipartite operator decomposition** for two measurement sets `A, B`. -/
def AdmitsEq11Decomp {X Y OutA OutB dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (A : X → POVM OutA dA) (B : Y → POVM OutB dB) : Prop :=
  ∃ (Λ M N : Type) (_ : Fintype Λ) (_ : Fintype M) (_ : Fintype N)
    (pA : Λ → X → OutA → ℝ)
    (G : Λ → Y → OutB → Matrix (dA × dB) (dA × dB) ℂ) (G_marg : Λ → Matrix (dA × dB) (dA × dB) ℂ)
    (pB : M → Y → OutB → ℝ)
    (H : M → X → OutA → Matrix (dA × dB) (dA × dB) ℂ) (H_marg : M → Matrix (dA × dB) (dA × dB) ℂ)
    (q : N → X → Y → OutA → OutB → ℝ) (F : N → Matrix (dA × dB) (dA × dB) ℂ),
    (∀ l x a, 0 ≤ pA l x a) ∧ (∀ l x, ∑ a, pA l x a = 1) ∧
    (∀ l y b, (G l y b).PosSemidef) ∧ (∀ l y, ∑ b, G l y b = G_marg l) ∧
    (∀ μ y b, 0 ≤ pB μ y b) ∧ (∀ μ y, ∑ b, pB μ y b = 1) ∧
    (∀ μ x a, (H μ x a).PosSemidef) ∧ (∀ μ x, ∑ a, H μ x a = H_marg μ) ∧
    (∀ ν, IsQuantumCorrelation (q ν)) ∧ (∀ ν, (F ν).PosSemidef) ∧
    (∀ x y a b, (((A x).mats a).kronecker ((B y).mats b)).mat =
      (∑ l : Λ, (pA l x a : ℂ) • G l y b) +
      (∑ μ : M, (pB μ y b : ℂ) • H μ x a) +
      (∑ ν : N, (q ν x y a b : ℂ) • F ν))

/-- Every Eq. (10) decomposition is a special case of Eq. (11) (taking `N = PEmpty`). -/
theorem eq10_implies_eq11 {X Y OutA OutB dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    {A : X → POVM OutA dA} {B : Y → POVM OutB dB}
    (h : AdmitsEq10Decomp A B) : AdmitsEq11Decomp A B := by
  rcases h with ⟨Λ, M, hFinΛ, hFinM, pA, G, Gm, pB, H, Hm,
    hpA0, hpA1, hG0, hGm, hpB0, hpB1, hH0, hHm, hdecomp⟩
  refine ⟨Λ, M, PEmpty, hFinΛ, hFinM, inferInstance,
    pA, fun l y b => (G l y b).mat, fun l => (Gm l).mat,
    pB, fun μ x a => (H μ x a).mat, fun μ => (Hm μ).mat,
    fun ν => ν.elim, fun ν => ν.elim,
    hpA0, hpA1,
    fun l y b => HermitianMat.zero_le_iff.mp (hG0 l y b),
    fun l y => by rw [← HermitianMat.mat_finset_sum, hGm l y],
    hpB0, hpB1,
    fun μ x a => HermitianMat.zero_le_iff.mp (hH0 μ x a),
    fun μ x => by rw [← HermitianMat.mat_finset_sum, hHm μ x],
    fun ν => ν.elim, fun ν => ν.elim,
    fun x y a b => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have hd := congrArg HermitianMat.mat (hdecomp x y a b)
  rw [HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum] at hd
  exact hd

/-- Underlying Hermitian matrix of the maximally entangled state `|Φ⁺⟩⟨Φ⁺|` on `d × d`. -/
def maxEntangledHerm (d : Type*) [Fintype d] [DecidableEq d] : HermitianMat (d × d) ℂ :=
  ⟨Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0, by
    ext p q
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases h1 : p.1 = p.2 ∧ q.1 = q.2
    · simp [h1]
    · have h2 : ¬ (q.1 = q.2 ∧ p.1 = p.2) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]⟩

/-- Maximally entangled density matrix `|Φ⁺⟩⟨Φ⁺|` on `d × d` where
`|Φ⁺⟩ = (Fintype.card d)^{-1/2} ∑_{i : d} |i⟩ ⊗ |i⟩`. -/
def maxEntangledState (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    MState (d × d) where
  M := maxEntangledHerm d
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    let N : ℝ := (Fintype.card d : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    let v : d × d → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt N)⁻¹ : ℂ) else 0
    have heq : (maxEntangledHerm d).mat = Matrix.vecMulVec v (star v) := by
      ext p q
      change (if p.1 = p.2 ∧ q.1 = q.2 then (N⁻¹ : ℂ) else 0) = v p * star (v q)
      dsimp only [v]
      by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
      · simp only [hp, hq, and_self, ↓reduceIte]
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
          ← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le]
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (∑ p : d × d, if p.1 = p.2 ∧ p.1 = p.2 then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0).re = 1
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : d,
        (∑ b : d, if a = b ∧ a = b then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0) =
        ((Fintype.card d : ℝ)⁻¹ : ℂ) := by
      intro a
      have ht : ∀ b : d, (if a = b ∧ a = b then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0) =
          if b = a then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0 := by
        intro b
        by_cases h : b = a
        · subst h; simp
        · have h' : a ≠ b := Ne.symm h; simp [h, h']
      simp_rw [ht]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hcard_ne, Complex.ofReal_one, Complex.one_re]

/-- Steering the maximally entangled state `|Φ⁺⟩⟨Φ⁺|` reproduces `(1/d) • Eᵀ` (End Matter Lemma 3
applied to `|Φ⁺⟩` in the proof of Theorem 3). -/
theorem leftSteerOp_maxEntangled {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : Matrix d d ℂ) :
    leftSteerOp (maxEntangledState d) E = ((Fintype.card d : ℝ)⁻¹ : ℂ) • E.transpose := by
  have hm : (maxEntangledState d).m =
      Matrix.of fun p q : d × d =>
        if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0 := rfl
  ext c₁ c₂
  unfold leftSteerOp
  rw [hm]
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hstep : ∀ a : d,
      (∑ x : d, ∑ y : d,
        (E a x * (if c₁ = y then (1 : ℂ) else 0)) *
          (if x = y ∧ a = c₂ then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0)) =
      if a = c₂ then ((Fintype.card d : ℝ)⁻¹ : ℂ) * E c₂ c₁ else 0 := by
    intro a
    by_cases ha : a = c₂
    · subst ha
      simp only [↓reduceIte, and_true]
      have hx : ∀ x : d,
          (∑ y : d, (E a x * (if c₁ = y then (1 : ℂ) else 0)) *
            (if x = y then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0)) =
          if x = c₁ then ((Fintype.card d : ℝ)⁻¹ : ℂ) * E a c₁ else 0 := by
        intro x
        have hy : ∀ y : d,
            (E a x * (if c₁ = y then (1 : ℂ) else 0)) *
              (if x = y then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0) =
            if y = c₁ then (if x = c₁ then ((Fintype.card d : ℝ)⁻¹ : ℂ) * E a c₁ else 0) else 0 := by
          intro y
          by_cases h1 : y = c₁
          · subst h1
            by_cases h2 : x = y
            · subst h2; simp [mul_comm]
            · simp [h2]
          · have h1' : c₁ ≠ y := Ne.symm h1
            simp [h1, h1']
        simp_rw [hy]; simp
      simp_rw [hx]; simp
    · simp only [ha, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hstep]; simp

/-- **Theorem 3 (Two-sided DI characterization, Eq. (11) ↔ Non-GMS for all states)**:
Two measurement sets `{A_{a|x}}` and `{B_{b|y}}` admit the generalized bipartite decomposition
Eq. (11) if and only if for every tripartite (and hence every `n`-partite) quantum state `ρ`,
the steered assemblage `Tr_{AB}((A_{a|x} ⊗ B_{b|y} ⊗ I) ρ)` does NOT exhibit genuine multipartite
steering (Eq. (9)). -/
theorem theorem3_two_sided_di_iff {X Y OutA OutB dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB]
    (A : X → POVM OutA dA) (B : Y → POVM OutB dB) :
    AdmitsEq11Decomp A B ↔
      ∀ (dC : Type) [Fintype dC] [DecidableEq dC] (ρ : MState ((dA × dB) × dC)),
        IsTwoSidedNonGMS (fun x y a b =>
          leftSteerOp ρ (((A x).mats a).kronecker ((B y).mats b)).mat) := by
  constructor
  · -- Forward: Eq. (11) → Eq. (9) for every state `ρ`
    rintro ⟨Λ, M, N, hFinΛ, hFinM, hFinN, pA, G, Gm, pB, H, Hm, q, F,
      hpA0, hpA1, hG0, hGm, hpB0, hpB1, hH0, hHm, hq, hF0, hdecomp⟩ dC _ _ ρ
    refine ⟨Λ, M, N, hFinΛ, hFinM, hFinN,
      pA, fun l y b => leftSteerOp ρ (G l y b), fun l => leftSteerOp ρ (Gm l),
      pB, fun μ x a => leftSteerOp ρ (H μ x a), fun μ => leftSteerOp ρ (Hm μ),
      q, fun ν => leftSteerOp ρ (F ν),
      hpA0, hpA1,
      fun l y b => leftSteerOp_posSemidef ρ (hG0 l y b),
      fun l y => by rw [← leftSteerOp_sum, hGm l y],
      hpB0, hpB1,
      fun μ x a => leftSteerOp_posSemidef ρ (hH0 μ x a),
      fun μ x => by rw [← leftSteerOp_sum, hHm μ x],
      hq,
      fun ν => leftSteerOp_posSemidef ρ (hF0 ν),
      fun x y a b => ?_⟩
    dsimp only
    rw [hdecomp x y a b, leftSteerOp_add, leftSteerOp_add,
      leftSteerOp_sum, leftSteerOp_sum, leftSteerOp_sum]
    simp_rw [leftSteerOp_smul]
  · -- Backward: Non-GMS for `|Φ⁺⟩⟨Φ⁺|` on `(dA × dB) × (dA × dB)` → Eq. (11) via `N ↦ d · Nᵀ`
    intro hall
    specialize hall (dA × dB) (maxEntangledState (dA × dB))
    rcases hall with ⟨Λ, M, N, hFinΛ, hFinM, hFinN, pA, σB, ρB, pB, σA, ρA, q, ρC,
      hpA0, hpA1, hσB0, hσB_sum, hpB0, hpB1, hσA0, hσA_sum, hq, hρC0, hσ_eq⟩
    set D : ℝ := (Fintype.card (dA × dB) : ℝ)
    have hD_pos : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
    have hD_nn : (0 : ℂ) ≤ (D : ℂ) := Complex.le_def.mpr ⟨hD_pos.le, rfl⟩
    refine ⟨Λ, M, N, hFinΛ, hFinM, hFinN,
      pA, fun l y b => (D : ℂ) • (σB l y b).transpose, fun l => (D : ℂ) • (ρB l).transpose,
      pB, fun μ x a => (D : ℂ) • (σA μ x a).transpose, fun μ => (D : ℂ) • (ρA μ).transpose,
      q, fun ν => (D : ℂ) • (ρC ν).transpose,
      hpA0, hpA1,
      fun l y b => (posSemidef_transpose (hσB0 l y b)).smul hD_nn,
      fun l y => by rw [← Finset.smul_sum, ← Matrix.transpose_sum, hσB_sum l y],
      hpB0, hpB1,
      fun μ x a => (posSemidef_transpose (hσA0 μ x a)).smul hD_nn,
      fun μ x => by rw [← Finset.smul_sum, ← Matrix.transpose_sum, hσA_sum μ x],
      hq,
      fun ν => (posSemidef_transpose (hρC0 ν)).smul hD_nn,
      fun x y a b => ?_⟩
    have hEq := hσ_eq x y a b
    dsimp only at hEq
    rw [leftSteerOp_maxEntangled] at hEq
    have htr := congrArg (fun M => (D : ℂ) • M.transpose) hEq
    simp only [Matrix.transpose_smul, Matrix.transpose_transpose, smul_smul,
      Matrix.transpose_add, Matrix.transpose_sum, smul_add, Finset.smul_sum] at htr
    have hD_cancel : (D : ℂ) * ((D : ℝ)⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hD_pos.ne',
        Complex.ofReal_one]
    rw [hD_cancel, one_smul] at htr
    rw [htr]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun l _ => by dsimp only; rw [smul_smul, mul_comm]
      · refine Finset.sum_congr rfl fun μ _ => by dsimp only; rw [smul_smul, mul_comm]
    · refine Finset.sum_congr rfl fun ν _ => by dsimp only; rw [smul_smul, mul_comm]

/-- **Theorem 2 (Part 3 — Universal non-GMS for any tripartite / `n`-partite state)**:
The incompatible noisy Pauli `X, Y` measurements NEVER produce genuine multipartite steering on
any state `ρ : MState ((Fin 2 × Fin 2) × dC)` (covering arbitrary `n`-partite states by taking
`dC` to be the composite Hilbert space of parties `3, …, n`). -/
theorem theorem2_noisyPauli_no_gms {dC : Type} [Fintype dC] [DecidableEq dC]
    (ρ : MState ((Fin 2 × Fin 2) × dC)) :
    IsTwoSidedNonGMS (fun x y a b =>
      leftSteerOp ρ (((noisyPauliFamily x).mats a).kronecker ((noisyPauliFamily y).mats b)).mat) :=
  (theorem3_two_sided_di_iff noisyPauliFamily noisyPauliFamily).mp
    (eq10_implies_eq11 theorem2_admits_eq10) dC ρ

/-- **Extra local measurements preserve non-GMS (End Matter Theorem 2 for any `k ≥ 2` untrusted
parties)**: if parties `1, 2` generate a non-GMS assemblage `σ_{a,b|x,y}` on the composite space
`dE × dRest`, then performing any additional local POVM `E_extra` on subsystem `dE` (parties
`3, …, k`) yields a non-GMS assemblage `Tr_{dE}((E_extra ⊗ I_{dRest}) σ_{a,b|x,y})` on `dRest`. -/
theorem extra_measurements_preserve_nonGMS {X Y OutA OutB dE dRest : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dE] [Fintype dRest] [DecidableEq dE] [DecidableEq dRest]
    (σ : X → Y → OutA → OutB → Matrix (dE × dRest) (dE × dRest) ℂ)
    (hnonGMS : IsTwoSidedNonGMS σ)
    (E : Matrix dE dE ℂ) (hE : E.PosSemidef) :
    IsTwoSidedNonGMS (fun x y a b =>
      ((E ⊗ₖ (1 : Matrix dRest dRest ℂ)) * σ x y a b).traceLeft) := by
  let Φ : Matrix (dE × dRest) (dE × dRest) ℂ → Matrix dRest dRest ℂ :=
    fun M => ((E ⊗ₖ (1 : Matrix dRest dRest ℂ)) * M).traceLeft
  have hΦ_psd : ∀ M : Matrix (dE × dRest) (dE × dRest) ℂ, M.PosSemidef → (Φ M).PosSemidef :=
    fun _ hM => traceLeft_kronecker_one_mul_posSemidef hE hM
  have hΦ_add : ∀ M₁ M₂, Φ (M₁ + M₂) = Φ M₁ + Φ M₂ := fun M₁ M₂ => by
    ext c₁ c₂
    simp only [Φ, Matrix.traceLeft, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, mul_add, Finset.sum_add_distrib]
  have hΦ_smul : ∀ (c : ℂ) M, Φ (c • M) = c • Φ M := fun c M => by
    ext c₁ c₂
    simp only [Φ, Matrix.traceLeft, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
  have hΦ_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (dE × dRest) (dE × dRest) ℂ),
      Φ (∑ k ∈ s, f k) = ∑ k ∈ s, Φ (f k) := by
    classical
    intro ι s f
    induction s using Finset.induction_on with
    | empty => ext c₁ c₂; simp [Φ, Matrix.traceLeft]
    | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, hΦ_add, ih]
  rcases hnonGMS with ⟨Λ, M, N, hFinΛ, hFinM, hFinN, pA, σB, ρB, pB, σA, ρA, q, ρC,
    hpA0, hpA1, hσB0, hσB_sum, hpB0, hpB1, hσA0, hσA_sum, hq, hρC0, hσ_eq⟩
  refine ⟨Λ, M, N, hFinΛ, hFinM, hFinN,
    pA, fun l y b => Φ (σB l y b), fun l => Φ (ρB l),
    pB, fun μ x a => Φ (σA μ x a), fun μ => Φ (ρA μ),
    q, fun ν => Φ (ρC ν),
    hpA0, hpA1,
    fun l y b => hΦ_psd _ (hσB0 l y b),
    fun l y => by rw [← hΦ_sum, hσB_sum l y],
    hpB0, hpB1,
    fun μ x a => hΦ_psd _ (hσA0 μ x a),
    fun μ x => by rw [← hΦ_sum, hσA_sum μ x],
    hq,
    fun ν => hΦ_psd _ (hρC0 ν),
    fun x y a b => ?_⟩
  change Φ (σ x y a b) = _
  rw [hσ_eq x y a b, hΦ_add, hΦ_add, hΦ_sum, hΦ_sum, hΦ_sum]
  simp_rw [hΦ_smul]

end QatlibQuantumInformation.Papers.IncompatGMS26
