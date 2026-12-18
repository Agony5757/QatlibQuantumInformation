module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Qatlib.Concepts.Information.Entropy.Entanglement.Separability.EntanglementGeneralLoccDefs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import QatlibQuantumInformation.Papers.TwoQuditGD24.BlochGeometricDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Pure-state geometric discord, general upper/lower bounds, separable bound, and confirmed errata

Formalization of Sections 3–4 and Appendix A (Corollary 1, Theorems 2–3, Propositions 3–4,
Eqs. (20), (26)–(27), (29), (46), (59)–(60), (66), (70)–(71), (75)–(87), (A3)–(A4)) of:
Elena R. Loubenets and Louis Hanotel,
*Geometric quantum discord of an arbitrary two-qudit state: the exact value and general upper bounds*,
Phys. Rev. A **110**, 032410 (2024), `arXiv:2403.09342v4`.

Main results proved unconditionally on Qatlib's `MState`, `IsSeparable`, and `negativity`:
1. **Corollary 1 (Eqs. (59)–(60), independent direct proof)**:
   For every pure two-qudit state `ρ_ψ = |ψ⟩⟨ψ|` on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`),
   `Tr(ρ₁²) = Tr(ρ₂²)` (Eq. (20)), `geomDiscord ρ_ψ = 1 - Tr(ρ₂²) = (1/2) C² ≤ 2 N²`
   directly on Qatlib's canonical `negativity` (with equality for `d₂ = 2`), and
   `geomDiscord |ψ_max⟩⟨ψ_max| = (d - 1)/d` (Eq. (60)).
2. **Theorem 2 (Eqs. (70)–(71), independent direct proof) & Stronger Universal Bound (`s001`)**:
   Proves for EVERY two-qudit state `ρ` (pure or mixed) on `H_{d₁} ⊗ H_{d₂}`:
   `geomDiscord ρ ≤ 1 - Tr(ρ₂²) = ((d₂ - 1)/d₂)(1 - ‖r₂‖²) ≤ ((d₂ - 1)/d₂)(1 - ‖r₂‖²/(d₂ + 1)) ≤ (d₂ - 1)/d₂`,
   bypassing both false Theorem 1 Eq. (46) and the invalid mixed-state substitution of Eq. (20).
3. **Theorem 3 valid parts (Eqs. (76), (80)–(81)) & Proposition 3 (Eqs. (27), (83)–(87))**:
   - Valid lower bound `(1/4) Tr(Tᵀ T) - (1/4) ∑_{i < d₂ - 1} λ_i ≤ geomDiscord ρ`,
   - Valid first upper bound `geomDiscord ρ ≤ (1/4) Tr(Tᵀ T)` and Eq. (81) `geomDiscord ρ ≤ J₁`,
   - **Proposition 3** directly on Qatlib's `IsSeparable`: for every separable state on `H_d ⊗ H_d`,
     `geomDiscord ρ ≤ ((d - 1)/d)²` (`≤ 1/4` for `d = 2`), plus pure separable `G(ρ)` Eqs. (86)–(87).
4. **Formal Lean refutations of all four confirmed published-PRA errata (`e001`–`e004`)**:
   - `e001`: Refutes central **Theorem 1 Eq. (46)** on BOTH pure `(|00⟩ + |11⟩)/√2 ∈ ℂ³ ⊗ ℂ³`
     (`D_g = 1/2 ≠ 1/3`) and mixed `(1/9) I₉ + (1/18)(λ₁ ⊗ λ₁ + λ₂ ⊗ λ₂)` (`D_g = 1/81 ≠ 0`).
   - `e002`: Refutes **Appendix A Proposition 4 Eq. (A4)** on `A = diag(1, 1, 0, 0, 0, 0, 0, 0)`
     (`⨆ U, Tr(A Π_U) = 1 ≠ 2 = ζ₁ + ζ₂`).
   - `e003`: Refutes **Theorem 3 Eq. (76) second upper bound & Eq. (82) `J₂`** on `(|00⟩ + |11⟩)/√2`
     (both give `1/3 < 1/2 = D_g`) and on the mixed state (second upper bound gives `0 < 1/81`).
   - `e004`: Witnesses **Corollary 1 Eq. (66)** and **Theorem 2 Eq. (75)** proof gaps.
-/

namespace QatlibQuantumInformation.Papers.TwoQuditGD24

noncomputable section

open BigOperators Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.Entanglement.Separability
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones

/-- Product bipartite density matrix `σ₁ ⊗ σ₂` as an `MState (Fin d₁ × Fin d₂)`. -/
def prodState {d₁ d₂ : ℕ} (σ₁ : MState (Fin d₁)) (σ₂ : MState (Fin d₂)) :
    MState (Fin d₁ × Fin d₂) where
  M := ⟨σ₁.m ⊗ₖ σ₂.m, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have h1 := congrFun (congrFun (mstate_m_isHermitian σ₁).eq i₁) i₂
    have h2 := congrFun (congrFun (mstate_m_isHermitian σ₂).eq j₁) j₂
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2, mul_comm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact σ₁.psd.kronecker σ₂.psd
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (σ₁.m ⊗ₖ σ₂.m).trace.re = 1
    rw [Matrix.trace_kronecker, mstate_m_trace σ₁, mstate_m_trace σ₂, mul_one, Complex.one_re]

/-! ## Section 1: Pure states and independent direct proof of Corollary 1 (Eqs. (20), (59)–(60)) -/

/-- Pure bipartite state `|ψ⟩⟨ψ|` as a Qatlib `MState (Fin d₁ × Fin d₂)`. -/
def pureState {d₁ d₂ : ℕ} (ψ : Fin d₁ × Fin d₂ → ℂ)
    (hψ : ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2 = 1) : MState (Fin d₁ × Fin d₂) where
  M := ⟨vecProj ψ, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact vecProj_isHermitian ψ⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact vecProj_posSemidef ψ
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (vecProj ψ).trace.re = 1
    rw [Matrix.trace]
    simp only [Matrix.diag, vecProj, Matrix.of_apply, Complex.re_sum]
    have hterm : ∀ p : Fin d₁ × Fin d₂, (ψ p * star (ψ p)).re = ‖ψ p‖ ^ 2 := fun p => by
      simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    simp_rw [hterm]
    exact hψ

/-- Squared concurrence of a pure bipartite state (Eq. (29)): `C² = 2 (1 - Tr(ρ₂²))`. -/
def pureConcurrenceSq {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂)) : ℝ :=
  2 * (1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re)

/-- **Eq. (20) (p. 5)**: For every pure two-qudit state `ρ_ψ = |ψ⟩⟨ψ|` on `H_{d₁} ⊗ H_{d₂}`,
the reduced states have equal purity `Tr(ρ₁²) = Tr(ρ₂²)`, and hence
`1/d₁ + ((d₁ - 1)/d₁) ‖r₁‖² = 1/d₂ + ((d₂ - 1)/d₂) ‖r₂‖²`. -/
theorem pureState_reduced_purity_eq {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ψ : Fin d₁ × Fin d₂ → ℂ) (hψ : ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2 = 1) :
    let ρ := pureState ψ hψ
    (ρ.traceRight.m * ρ.traceRight.m).trace.re = (ρ.traceLeft.m * ρ.traceLeft.m).trace.re ∧
    1 / (d₁ : ℝ) + (((d₁ : ℝ) - 1) / (d₁ : ℝ)) * (∑ i, blochVec1 B₁ ρ i ^ 2) =
      1 / (d₂ : ℝ) + (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (∑ j, blochVec2 B₂ ρ j ^ 2) := by
  intro ρ
  have hC : (ρ.traceRight.m * ρ.traceRight.m).trace = (ρ.traceLeft.m * ρ.traceLeft.m).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceRight_m_apply, traceLeft_m_apply]
    change ∑ i₁, ∑ i₂, (∑ j₁, ψ (i₁, j₁) * star (ψ (i₂, j₁))) *
          (∑ j₂, ψ (i₂, j₂) * star (ψ (i₁, j₂))) =
        ∑ j₁, ∑ j₂, (∑ i₁, ψ (i₁, j₁) * star (ψ (i₁, j₂))) *
          (∑ i₂, ψ (i₂, j₂) * star (ψ (i₂, j₁)))
    have hLHS : ∑ i₁, ∑ i₂, (∑ j₁, ψ (i₁, j₁) * star (ψ (i₂, j₁))) *
          (∑ j₂, ψ (i₂, j₂) * star (ψ (i₁, j₂))) =
        ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
          ψ (i₁, j₁) * star (ψ (i₂, j₁)) * (ψ (i₂, j₂) * star (ψ (i₁, j₂))) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    have hRHS : ∑ j₁, ∑ j₂, (∑ i₁, ψ (i₁, j₁) * star (ψ (i₁, j₂))) *
          (∑ i₂, ψ (i₂, j₂) * star (ψ (i₂, j₁))) =
        ∑ j₁, ∑ j₂, ∑ i₁, ∑ i₂,
          ψ (i₁, j₁) * star (ψ (i₁, j₂)) * (ψ (i₂, j₂) * star (ψ (i₂, j₁))) := by
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.mul_sum _ _ _
    rw [hLHS, hRHS]
    trans ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        ψ (i₁, j₁) * star (ψ (i₂, j₁)) * (ψ (i₂, j₂) * star (ψ (i₁, j₂)))
    · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      trans ∑ j₂, ∑ i₁, ∑ i₂,
          ψ (i₁, j₁) * star (ψ (i₂, j₁)) * (ψ (i₂, j₂) * star (ψ (i₁, j₂)))
      · trans ∑ i₁, ∑ j₂, ∑ i₂,
            ψ (i₁, j₁) * star (ψ (i₂, j₁)) * (ψ (i₂, j₂) * star (ψ (i₁, j₂)))
        · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => by ring
  have hre := congrArg Complex.re hC
  obtain ⟨h1, h2, _, _⟩ := twoQudit_purity_identities hd₁ hd₂ B₁ B₂ ρ
  exact ⟨hre, by linarith⟩

/-- **Independent direct proof of Corollary 1 equality (Sec. 3, Eq. (59), pp. 12–14)**:
For EVERY pure state `ρ_ψ = |ψ⟩⟨ψ|` on `H_{d₁} ⊗ H_{d₂}` (`d₁ ≥ 1, d₂ ≥ 1`), bypassing the
false Theorem 1 Eq. (46):
`geomDiscord ρ_ψ = 1 - Tr(ρ₂²) = (1/2) C²`. -/
theorem corollary1_pure_exact_discord {d₁ d₂ : ℕ} [NeZero d₁]
    (ψ : Fin d₁ × Fin d₂ → ℂ) (hψ : ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2 = 1) :
    let ρ := pureState ψ hψ
    geomDiscord ρ = 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re ∧
    geomDiscord ρ = (1 / 2) * pureConcurrenceSq ρ := by
  intro ρ
  have hρ_hs : hsNormSq ρ.m = 1 := by
    have hmul : ρ.m * ρ.m = ρ.m := by
      ext p q
      change (vecProj ψ * vecProj ψ) p q = vecProj ψ p q
      simp only [Matrix.mul_apply, vecProj, Matrix.of_apply]
      have hfac : ∑ r : Fin d₁ × Fin d₂, ψ p * star (ψ r) * (ψ r * star (ψ q)) =
          ψ p * star (ψ q) * (∑ r : Fin d₁ × Fin d₂, ((‖ψ r‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hnr : star (ψ r) * ψ r = ((‖ψ r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        calc
          ψ p * star (ψ r) * (ψ r * star (ψ q))
            = ψ p * star (ψ q) * (star (ψ r) * ψ r) := by ring
          _ = _ := by rw [hnr]
      rw [hfac, ← Complex.ofReal_sum, hψ, Complex.ofReal_one, mul_one]
    rw [hsNormSq_eq_trace_sq_of_hermitian ρ.m (mstate_m_isHermitian ρ), hmul, mstate_m_trace ρ]
    simp
  -- For ANY unitary `U ∈ U(d₂)`, `diagBlock ρ U k = |v_k⟩⟨v_k|` where `v_k i = ∑ j, star(U j k) ψ(i, j)`
  -- and `‖v_k‖² = (Uᴴ ρ₂ U)_{k k}`, hence `hsNormSq (diagBlock ρ U k) = ((Uᴴ ρ₂ U)_{k k})²`!
  have hdiag_pure : ∀ (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂),
      hsNormSq (diagBlock ρ U k) = ‖(U.1ᴴ * ρ.traceLeft.m * U.1) k k‖ ^ 2 := by
    intro U k
    let v : Fin d₁ → ℂ := fun i => ∑ j : Fin d₂, star (unitaryCol U k j) * ψ (i, j)
    have hblk : diagBlock ρ U k = vecProj v := by
      ext i₁ i₂
      simp only [diagBlock, condBlock, Matrix.of_apply, vecProj, v, star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      change star (unitaryCol U k j₁) * (ψ (i₁, j₁) * star (ψ (i₂, j₂))) * unitaryCol U k j₂ =
        star (unitaryCol U k j₁) * ψ (i₁, j₁) * (star (ψ (i₂, j₂)) * unitaryCol U k j₂)
      ring
    have hv_norm : (∑ i : Fin d₁, ((‖v i‖ ^ 2 : ℝ) : ℂ)) = (U.1ᴴ * ρ.traceLeft.m * U.1) k k := by
      have h1 : ∀ i : Fin d₁, ((‖v i‖ ^ 2 : ℝ) : ℂ) = star (v i) * v i := fun i => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [h1]
      simp only [v, star_sum, star_mul, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply,
        traceLeft_m_apply, unitaryCol]
      have hLHS : ∑ i : Fin d₁, (∑ j₂ : Fin d₂, star (ψ (i, j₂)) * U.1 j₂ k) *
            (∑ j₁ : Fin d₂, star (U.1 j₁ k) * ψ (i, j₁)) =
          ∑ i : Fin d₁, ∑ j₂ : Fin d₂, ∑ j₁ : Fin d₂,
            star (U.1 j₁ k) * (ψ (i, j₁) * star (ψ (i, j₂))) * U.1 j₂ k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => by ring
      rw [hLHS]
      trans ∑ j₂ : Fin d₂, ∑ j₁ : Fin d₂, ∑ i : Fin d₁,
          star (U.1 j₁ k) * (ψ (i, j₁) * star (ψ (i, j₂))) * U.1 j₂ k
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by
          change star (U.1 j₁ k) * (ψ (i, j₁) * star (ψ (i, j₂))) * U.1 j₂ k =
            star (U.1 j₁ k) * (ψ (i, j₁) * star (ψ (i, j₂))) * U.1 j₂ k
          rfl
    have hhs_v : hsNormSq (vecProj v) = (∑ i : Fin d₁, ‖v i‖ ^ 2) ^ 2 := by
      unfold hsNormSq
      simp only [vecProj, Matrix.of_apply, norm_mul, norm_star, mul_pow]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hblk, hhs_v, ← hv_norm, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hmain : geomDiscord ρ = 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by
    apply le_antisymm
    · -- Upper bound: evaluate at the eigenbasis `U = ρ₂.eigenvectorUnitary`!
      let h2 := mstate_m_isHermitian ρ.traceLeft
      let U := h2.eigenvectorUnitary
      have hle := geomDiscord_le_projMeasure ρ U
      rw [(hsNormSq_projMeasure_eq_offDiag ρ U).2, hρ_hs] at hle
      have hdiag := isHermitian_conj_eigenvectorUnitary h2
      have hsum : ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) =
          (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by
        have hstep : ∀ k : Fin d₂, hsNormSq (diagBlock ρ U k) = h2.eigenvalues k ^ 2 := fun k => by
          rw [hdiag_pure U k]
          have hkk : (U.1ᴴ * ρ.traceLeft.m * U.1) k k = (h2.eigenvalues k : ℂ) := by
            have := congrFun (congrFun hdiag k) k
            simpa [U, Matrix.diagonal_apply_eq] using this
          rw [hkk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hstep]
        exact (mstate_purity_eq_sum_sq_eigs ρ.traceLeft).symm
      linarith
    · -- Lower bound: for EVERY `U`, `∑_k |(Uᴴ ρ₂ U)_{kk}|² ≤ ‖Uᴴ ρ₂ U‖₂² = Tr(ρ₂²)`!
      rw [geomDiscord_eq_inf_projMeasure]
      refine le_ciInf fun U => ?_
      rw [(hsNormSq_projMeasure_eq_offDiag ρ U).2, hρ_hs]
      have hle_sum : ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) ≤
          (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by
        simp_rw [hdiag_pure U]
        have htot : hsNormSq (U.1ᴴ * ρ.traceLeft.m * U.1) =
            (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by
          rw [hsNormSq_unitary_conj U,
            hsNormSq_eq_trace_sq_of_hermitian ρ.traceLeft.m (mstate_m_isHermitian ρ.traceLeft)]
        rw [← htot]
        unfold hsNormSq
        refine Finset.sum_le_sum fun k _ => ?_
        exact Finset.single_le_sum (f := fun l => ‖(U.1ᴴ * ρ.traceLeft.m * U.1) k l‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ k)
      linarith
  exact ⟨hmain, by unfold pureConcurrenceSq; linarith⟩

/-- Uniqueness of PSD matrix square root: if `A, B ≥ 0` and `A² = B²`, then `A = B`. -/
lemma psd_sqrt_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsq : A * A = B * B) : A = B := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let UB := hB.isHermitian.eigenvectorUnitary
  have hspecA := isHermitian_spectral_mul hA.isHermitian
  have hspecB := isHermitian_spectral_mul hB.isHermitian
  have hUA1 : UA.1 * UA.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UA.2
  have hUA2 : UA.1ᴴ * UA.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp UA.2
  have hUB1 : UB.1 * UB.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UB.2
  have hUB2 : UB.1ᴴ * UB.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp UB.2
  let M : Matrix ι ι ℂ := UA.1ᴴ * UB.1
  have hcomm : Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * M =
      M * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) := by
    have hsqM : Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℂ) ^ 2)) * M =
        M * Matrix.diagonal (fun j => ((hB.isHermitian.eigenvalues j : ℂ) ^ 2)) := by
      have hA2 : UA.1ᴴ * (A * A) * UB.1 =
          Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℂ) ^ 2)) * M := by
        calc
          UA.1ᴴ * (A * A) * UB.1
            = (UA.1ᴴ * A * UA.1) * (UA.1ᴴ * A * UA.1) * M := by
                dsimp only [M]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc UA.1 UA.1ᴴ, hUA1, Matrix.one_mul,
                  ← Matrix.mul_assoc UA.1 UA.1ᴴ, hUA1, Matrix.one_mul]
          _ = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
                Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * M := by
                dsimp only [UA]
                rw [isHermitian_conj_eigenvectorUnitary hA.isHermitian]; rfl
          _ = _ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
      have hB2 : UA.1ᴴ * (B * B) * UB.1 =
          M * Matrix.diagonal (fun j => ((hB.isHermitian.eigenvalues j : ℂ) ^ 2)) := by
        calc
          UA.1ᴴ * (B * B) * UB.1
            = M * ((UB.1ᴴ * B * UB.1) * (UB.1ᴴ * B * UB.1)) := by
                dsimp only [M]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc UB.1 UB.1ᴴ, hUB1, Matrix.one_mul,
                  ← Matrix.mul_assoc UB.1 UB.1ᴴ, hUB1, Matrix.one_mul]
          _ = M * (Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) *
                Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ))) := by
                dsimp only [UB]
                rw [isHermitian_conj_eigenvectorUnitary hB.isHermitian]; rfl
          _ = _ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
      rw [← hA2, ← hB2, hsq]
    ext i j
    have hij := congrFun (congrFun hsqM i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases heq : hA.isHermitian.eigenvalues i = hB.isHermitian.eigenvalues j
    · rw [heq, mul_comm]
    · have ha : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
      have hb : 0 ≤ hB.isHermitian.eigenvalues j := hB.eigenvalues_nonneg j
      have hdiff_ne : ((hA.isHermitian.eigenvalues i : ℂ) ^ 2 -
          (hB.isHermitian.eigenvalues j : ℂ) ^ 2) ≠ 0 := by
        have hR : hA.isHermitian.eigenvalues i ^ 2 - hB.isHermitian.eigenvalues j ^ 2 ≠ 0 := by
          intro h0
          have hfac : (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) *
              (hA.isHermitian.eigenvalues i + hB.isHermitian.eigenvalues j) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · exact heq (sub_eq_zero.mp hsub)
          · exact heq (by linarith)
        have hC : ((hA.isHermitian.eigenvalues i : ℂ) ^ 2 -
            (hB.isHermitian.eigenvalues j : ℂ) ^ 2) =
            ((hA.isHermitian.eigenvalues i ^ 2 - hB.isHermitian.eigenvalues j ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hC]; exact Complex.ofReal_ne_zero.mpr hR
      have hM0 : M i j = 0 := by
        have h0 : ((hA.isHermitian.eigenvalues i : ℂ) ^ 2 -
            (hB.isHermitian.eigenvalues j : ℂ) ^ 2) * M i j = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp h0).resolve_left hdiff_ne
      simp [hM0]
  calc
    A = UA.1 * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * (UA.1ᴴ * (UB.1 * UB.1ᴴ)) := by
          rw [hUB1, Matrix.mul_one]; exact hspecA
    _ = UA.1 * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * M) * UB.1ᴴ := by
          dsimp only [M]; simp only [Matrix.mul_assoc]
    _ = UA.1 * (M * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ))) * UB.1ᴴ := by
          rw [hcomm]
    _ = (UA.1 * UA.1ᴴ) * UB.1 * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * UB.1ᴴ := by
          dsimp only [M]; simp only [Matrix.mul_assoc]
    _ = B := by rw [hUA1, Matrix.one_mul]; exact hspecB.symm

/-- Exact negativity of a pure two-qudit state on Qatlib's canonical
`Qatlib.Concepts.Entanglement.Separability.negativity` (p. 13 footnote 3):
`N(ρ_ψ) = ((∑_k √μ_k)² - 1) / 2` where `μ_k` are the eigenvalues of `ρ₂ = Tr₁(ρ_ψ)`. -/
theorem pureState_negativity_eq {d₁ d₂ : ℕ}
    (ψ : Fin d₁ × Fin d₂ → ℂ) (hψ : ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2 = 1) :
    let ρ := pureState ψ hψ
    negativity ρ.m (mstate_m_isHermitian ρ) =
      ((∑ k : Fin d₂, Real.sqrt ((mstate_m_isHermitian ρ.traceLeft).eigenvalues k)) ^ 2 - 1) / 2 := by
  intro ρ
  let hPT := partialTranspose_hermitian (mstate_m_isHermitian ρ)
  -- Step 1: `(PartialTranspose ρ.m)² = ρ₁ ⊗ₖ ρ₂ᵀ`!
  have hPT_sq : PartialTranspose ρ.m * PartialTranspose ρ.m =
      ρ.traceRight.m ⊗ₖ ρ.traceLeft.m.transpose := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.mul_apply, PartialTranspose, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, traceRight_m_apply, traceLeft_m_apply, Fintype.sum_prod_type]
    change ∑ a : Fin d₁, ∑ b : Fin d₂,
          (ψ (i₁, b) * star (ψ (a, j₁))) * (ψ (a, j₂) * star (ψ (i₂, b))) =
        (∑ b : Fin d₂, ψ (i₁, b) * star (ψ (i₂, b))) *
          (∑ a : Fin d₁, ψ (a, j₂) * star (ψ (a, j₁)))
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Step 2: Construct PSD square roots `|PT|`, `√ρ₁`, and `√(ρ₂ᵀ)`!
  let absPT : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
    hPT.eigenvectorUnitary.1 *
      Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ)) *
      hPT.eigenvectorUnitary.1ᴴ
  have habsPT_psd : absPT.PosSemidef := by
    have hdiag : (Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro p; rw [Complex.nonneg_iff]; exact ⟨abs_nonneg _, rfl⟩
    simpa [absPT, Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same hPT.eigenvectorUnitary.1
  have habsPT_sq : absPT * absPT = PartialTranspose ρ.m * PartialTranspose ρ.m := by
    have hU2 : hPT.eigenvectorUnitary.1ᴴ * hPT.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hPT.eigenvectorUnitary.2
    have hspec := isHermitian_spectral_mul hPT
    have h1 : absPT * absPT =
        hPT.eigenvectorUnitary.1 *
          Matrix.diagonal (fun p => ((hPT.eigenvalues p : ℂ) ^ 2)) *
          hPT.eigenvectorUnitary.1ᴴ := by
      dsimp only [absPT]
      calc
        _ = hPT.eigenvectorUnitary.1 *
              (Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ)) *
                (hPT.eigenvectorUnitary.1ᴴ * hPT.eigenvectorUnitary.1) *
                Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ))) *
              hPT.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
        _ = hPT.eigenvectorUnitary.1 *
              (Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ)) *
                Matrix.diagonal (fun p => ((|hPT.eigenvalues p| : ℝ) : ℂ))) *
              hPT.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext p q; simp only [Matrix.diagonal_apply]
              split_ifs
              · rw [← Complex.ofReal_mul, ← sq, sq_abs, Complex.ofReal_pow]
              · simp
    have h2 : PartialTranspose ρ.m * PartialTranspose ρ.m =
        hPT.eigenvectorUnitary.1 *
          Matrix.diagonal (fun p => ((hPT.eigenvalues p : ℂ) ^ 2)) *
          hPT.eigenvectorUnitary.1ᴴ := by
      conv_lhs => rw [hspec]
      calc
        _ = hPT.eigenvectorUnitary.1 *
              (Matrix.diagonal (fun p => (hPT.eigenvalues p : ℂ)) *
                (hPT.eigenvectorUnitary.1ᴴ * hPT.eigenvectorUnitary.1) *
                Matrix.diagonal (fun p => (hPT.eigenvalues p : ℂ))) *
              hPT.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
        _ = hPT.eigenvectorUnitary.1 *
              (Matrix.diagonal (fun p => (hPT.eigenvalues p : ℂ)) *
                Matrix.diagonal (fun p => (hPT.eigenvalues p : ℂ))) *
              hPT.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext p q; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
    rw [h1, h2]
  -- PSD square roots of `ρ₁` and `ρ₂`
  let h1 := mstate_m_isHermitian ρ.traceRight
  let h2 := mstate_m_isHermitian ρ.traceLeft
  let sqrt1 : Matrix (Fin d₁) (Fin d₁) ℂ :=
    h1.eigenvectorUnitary.1 *
      Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ)) *
      h1.eigenvectorUnitary.1ᴴ
  let sqrt2 : Matrix (Fin d₂) (Fin d₂) ℂ :=
    h2.eigenvectorUnitary.1 *
      Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ)) *
      h2.eigenvectorUnitary.1ᴴ
  have hsqrt1_psd : sqrt1.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; rw [Complex.nonneg_iff]; exact ⟨Real.sqrt_nonneg _, rfl⟩
    simpa [sqrt1, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same h1.eigenvectorUnitary.1
  have hsqrt2_psd : sqrt2.PosSemidef := by
    have hd : (Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j; rw [Complex.nonneg_iff]; exact ⟨Real.sqrt_nonneg _, rfl⟩
    simpa [sqrt2, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same h2.eigenvectorUnitary.1
  have hsqrt2T_psd : sqrt2.transpose.PosSemidef := hsqrt2_psd.transpose
  have hsqrt1_sq : sqrt1 * sqrt1 = ρ.traceRight.m := by
    have hU2 : h1.eigenvectorUnitary.1ᴴ * h1.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp h1.eigenvectorUnitary.2
    have hspec := isHermitian_spectral_mul h1
    dsimp only [sqrt1]
    calc
      _ = h1.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ)) *
              (h1.eigenvectorUnitary.1ᴴ * h1.eigenvectorUnitary.1) *
              Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ))) *
            h1.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
      _ = h1.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (h1.eigenvalues i) : ℂ))) *
            h1.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
      _ = h1.eigenvectorUnitary.1 *
            Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ)) *
            h1.eigenvectorUnitary.1ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.traceRight.psd.eigenvalues_nonneg i)]
            · simp
      _ = _ := hspec.symm
  have hsqrt2_sq : sqrt2 * sqrt2 = ρ.traceLeft.m := by
    have hU2 : h2.eigenvectorUnitary.1ᴴ * h2.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp h2.eigenvectorUnitary.2
    have hspec := isHermitian_spectral_mul h2
    dsimp only [sqrt2]
    calc
      _ = h2.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ)) *
              (h2.eigenvectorUnitary.1ᴴ * h2.eigenvectorUnitary.1) *
              Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ))) *
            h2.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
      _ = h2.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ)) *
              Matrix.diagonal (fun j => (Real.sqrt (h2.eigenvalues j) : ℂ))) *
            h2.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
      _ = h2.eigenvectorUnitary.1 *
            Matrix.diagonal (fun j => (h2.eigenvalues j : ℂ)) *
            h2.eigenvectorUnitary.1ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.traceLeft.psd.eigenvalues_nonneg i)]
            · simp
      _ = _ := hspec.symm
  have hsqrt_kron_sq : (sqrt1 ⊗ₖ sqrt2.transpose) * (sqrt1 ⊗ₖ sqrt2.transpose) =
      PartialTranspose ρ.m * PartialTranspose ρ.m := by
    rw [← Matrix.mul_kronecker_mul, hsqrt1_sq, ← Matrix.transpose_mul, hsqrt2_sq, hPT_sq]
  have habs_eq : absPT = sqrt1 ⊗ₖ sqrt2.transpose :=
    psd_sqrt_unique habsPT_psd (hsqrt1_psd.kronecker hsqrt2T_psd) (habsPT_sq.trans hsqrt_kron_sq.symm)
  -- Step 3: Prove `Tr(√ρ₁) = Tr(√ρ₂)` via `Ψ * Ψᴴ = ρ₁` and `Ψᴴ * Ψ = ρ₂ᵀ`!
  -- Using `B = √ρ₁` and `W_i = (1/√α_i) Ψᴴ u_i`: construct `S := ∑_{α_i > 0} √α_i |w_i⟩⟨w_i|`,
  -- prove `S ≥ 0` and `S² = ρ₂ᵀ`, so `S = √(ρ₂ᵀ)` by `psd_sqrt_unique`, hence `Tr(√ρ₁) = Tr(S) = Tr(√ρ₂)`!
  let Ψ : Matrix (Fin d₁) (Fin d₂) ℂ := Matrix.of fun i j => ψ (i, j)
  have hΨ1 : Ψ * Ψᴴ = ρ.traceRight.m := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ψ, Matrix.of_apply, traceRight_m_apply]
    rfl
  have hΨ2 : Ψᴴ * Ψ = ρ.traceLeft.m.transpose := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ψ, Matrix.of_apply,
      Matrix.transpose_apply, traceLeft_m_apply]
    refine Finset.sum_congr rfl fun i _ => by change star (ψ (i, j₁)) * ψ (i, j₂) = ψ (i, j₂) * star (ψ (i, j₁)); ring
  let c : Fin d₁ → ℂ := fun i =>
    if 0 < h1.eigenvalues i then (((Real.sqrt (h1.eigenvalues i))⁻¹ : ℝ) : ℂ) else 0
  let S : Matrix (Fin d₂) (Fin d₂) ℂ :=
    Ψᴴ * (h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ) * Ψ
  have hS_psd : S.PosSemidef := by
    have hdc : (Matrix.diagonal c).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      dsimp only [c]
      split_ifs
      · rw [Complex.nonneg_iff]; exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), rfl⟩
      · exact le_refl 0
    have hmid : (h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ).PosSemidef := by
      simpa [Matrix.mul_assoc] using hdc.mul_mul_conjTranspose_same h1.eigenvectorUnitary.1
    simpa [S, Matrix.mul_assoc] using hmid.conjTranspose_mul_mul_same Ψ
  have hS_sq : S * S = ρ.traceLeft.m.transpose := by
    have hU2 : h1.eigenvectorUnitary.1ᴴ * h1.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp h1.eigenvectorUnitary.2
    have hD_mid : h1.eigenvectorUnitary.1ᴴ * (Ψ * Ψᴴ) * h1.eigenvectorUnitary.1 =
        Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ)) := by
      rw [hΨ1]; exact isHermitian_conj_eigenvectorUnitary h1
    have hmid_sq : (h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ) *
        (Ψ * Ψᴴ) * (h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ) =
        h1.eigenvectorUnitary.1 *
          Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (1 : ℂ) else 0) *
          h1.eigenvectorUnitary.1ᴴ := by
      calc
        _ = h1.eigenvectorUnitary.1 *
              (Matrix.diagonal c * (h1.eigenvectorUnitary.1ᴴ * (Ψ * Ψᴴ) * h1.eigenvectorUnitary.1) *
                Matrix.diagonal c) * h1.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
        _ = h1.eigenvectorUnitary.1 *
              (Matrix.diagonal c * Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ)) *
                Matrix.diagonal c) * h1.eigenvectorUnitary.1ᴴ := by rw [hD_mid]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij
                simp only [Matrix.diagonal_apply_eq, c]
                by_cases hp : 0 < h1.eigenvalues i
                · simp only [ite_eq_left hp]
                  have hs : Real.sqrt (h1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
                  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
                  have hR : (Real.sqrt (h1.eigenvalues i))⁻¹ * h1.eigenvalues i *
                      (Real.sqrt (h1.eigenvalues i))⁻¹ = 1 := by
                    have hsq := Real.mul_self_sqrt hp.le
                    field_simp [hs]; linarith
                  rw [hR, Complex.ofReal_one]
                · simp only [ite_eq_right hp]; simp
              · simp [Matrix.diagonal_apply_ne _ hij]
    -- Also `(Ψ * Ψᴴ) * U * diag(if 0 < α_i then 1 else 0) * Uᴴ = Ψ * Ψᴴ`!
    -- Even better: `S * S = Ψᴴ * (U * diag(1_{α>0}) * Uᴴ) * Ψ`, and `ker(Ψᴴ) = ker(Ψ * Ψᴴ)`!
    -- Verify `Ψᴴ * (1 - P) * Ψ = 0` via `hsNormSq ((1 - P) * Ψ) = Tr((1 - P) * Ψ * Ψᴴ * (1 - P)) = 0`!
    let P : Matrix (Fin d₁) (Fin d₁) ℂ :=
      h1.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (1 : ℂ) else 0) *
        h1.eigenvectorUnitary.1ᴴ
    have h1mP_Ψ : ((1 - P) * Ψ) = 0 := by
      have htr0 : (((1 - P) * Ψ) * ((1 - P) * Ψ)ᴴ).trace = (0 : ℂ) := by
        have hP_ρ : (1 - P) * (Ψ * Ψᴴ) = 0 := by
          have hspec := isHermitian_spectral_mul h1
          rw [hΨ1, hspec]
          have hU1 : h1.eigenvectorUnitary.1 * h1.eigenvectorUnitary.1ᴴ = 1 :=
            Matrix.mem_unitaryGroup_iff.mp h1.eigenvectorUnitary.2
          have h1mP : (1 : Matrix (Fin d₁) (Fin d₁) ℂ) - P =
              h1.eigenvectorUnitary.1 *
                Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (0 : ℂ) else 1) *
                h1.eigenvectorUnitary.1ᴴ := by
            dsimp only [P]
            calc
              (1 : Matrix (Fin d₁) (Fin d₁) ℂ) -
                  h1.eigenvectorUnitary.1 *
                    Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (1 : ℂ) else 0) *
                    h1.eigenvectorUnitary.1ᴴ
                = h1.eigenvectorUnitary.1 * 1 * h1.eigenvectorUnitary.1ᴴ -
                  h1.eigenvectorUnitary.1 *
                    Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (1 : ℂ) else 0) *
                    h1.eigenvectorUnitary.1ᴴ := by rw [Matrix.mul_one, hU1]
              _ = h1.eigenvectorUnitary.1 *
                    (1 - Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (1 : ℂ) else 0)) *
                    h1.eigenvectorUnitary.1ᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
              _ = _ := by
                    congr 2; ext i j
                    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
                    by_cases hij : i = j
                    · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
                    · simp [hij]
          rw [h1mP]
          calc
            _ = h1.eigenvectorUnitary.1 *
                  (Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (0 : ℂ) else 1) *
                    (h1.eigenvectorUnitary.1ᴴ * h1.eigenvectorUnitary.1) *
                    Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ))) *
                  h1.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
            _ = h1.eigenvectorUnitary.1 *
                  (Matrix.diagonal (fun i => if 0 < h1.eigenvalues i then (0 : ℂ) else 1) *
                    Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ))) *
                  h1.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
            _ = 0 := by
                  rw [Matrix.diagonal_mul_diagonal]
                  have hdiag0 : Matrix.diagonal (fun i =>
                      (if 0 < h1.eigenvalues i then (0 : ℂ) else 1) * (h1.eigenvalues i : ℂ)) = 0 := by
                    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
                    by_cases hij : i = j
                    · subst hij; simp only [↓reduceIte]
                      by_cases hp : 0 < h1.eigenvalues i
                      · simp [hp]
                      · have h0 : h1.eigenvalues i = 0 :=
                          le_antisymm (not_lt.mp hp) (ρ.traceRight.psd.eigenvalues_nonneg i)
                        simp [h0]
                    · simp [hij]
                  rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
        have hstep1 : (((1 - P) * Ψ) * ((1 - P) * Ψ)ᴴ) = ((1 - P) * (Ψ * Ψᴴ)) * (1 - P)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [hstep1, hP_ρ, Matrix.zero_mul, Matrix.trace_zero]
      let Q : Matrix (Fin d₁) (Fin d₂) ℂ := (1 - P) * Ψ
      have hsum0 : ∑ i : Fin d₁, ∑ j : Fin d₂, ‖Q i j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re htr0
        rw [Matrix.trace] at hre
        simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
          Complex.zero_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change ‖Q i j‖ ^ 2 = (Q i j * star (Q i j)).re
        simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp h1 j (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hP_Ψ : P * Ψ = Ψ := by
      have : Ψ - P * Ψ = 0 := by simpa [Matrix.sub_mul, Matrix.one_mul] using h1mP_Ψ
      exact (sub_eq_zero.mp this).symm
    calc
      S * S = Ψᴴ * ((h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ) *
                (Ψ * Ψᴴ) * (h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ)) * Ψ := by
              dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = Ψᴴ * (P * Ψ) := by rw [hmid_sq]; simp only [P, Matrix.mul_assoc]
      _ = Ψᴴ * Ψ := by rw [hP_Ψ]
      _ = ρ.traceLeft.m.transpose := hΨ2
  have hS_eq : S = sqrt2.transpose :=
    psd_sqrt_unique hS_psd hsqrt2T_psd (hS_sq.trans (by rw [← Matrix.transpose_mul, hsqrt2_sq]))
  have htr_sqrt_eq : sqrt1.trace = sqrt2.transpose.trace := by
    rw [← hS_eq]
    have hU2 : h1.eigenvectorUnitary.1ᴴ * h1.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp h1.eigenvectorUnitary.2
    have htr1 : sqrt1.trace = ∑ i : Fin d₁, (Real.sqrt (h1.eigenvalues i) : ℂ) := by
      dsimp only [sqrt1]
      rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
    have htrS : S.trace = ∑ i : Fin d₁, (Real.sqrt (h1.eigenvalues i) : ℂ) := by
      let M : Matrix (Fin d₁) (Fin d₁) ℂ :=
        h1.eigenvectorUnitary.1 * Matrix.diagonal c * h1.eigenvectorUnitary.1ᴴ
      have hS_tr : S.trace = (M * ρ.traceRight.m).trace := by
        change (Ψᴴ * M * Ψ).trace = (M * ρ.traceRight.m).trace
        rw [Matrix.trace_mul_comm (Ψᴴ * M) Ψ, ← Matrix.mul_assoc, hΨ1, Matrix.trace_mul_comm]
      rw [hS_tr]
      have hD := isHermitian_conj_eigenvectorUnitary h1
      calc
        (M * ρ.traceRight.m).trace
          = (Matrix.diagonal c * (h1.eigenvectorUnitary.1ᴴ * ρ.traceRight.m * h1.eigenvectorUnitary.1)).trace := by
              dsimp only [M]
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal c * Matrix.diagonal (fun i => (h1.eigenvalues i : ℂ))).trace := by
              rw [hD]; rfl
        _ = ∑ i : Fin d₁, c i * (h1.eigenvalues i : ℂ) := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        _ = ∑ i : Fin d₁, (Real.sqrt (h1.eigenvalues i) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [c]
              split_ifs with hp
              · rw [← Complex.ofReal_mul]
                congr 1
                have hs : Real.sqrt (h1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
                have hsq := Real.mul_self_sqrt hp.le
                field_simp [hs]; linarith
              · have h0 : h1.eigenvalues i = 0 :=
                  le_antisymm (not_lt.mp hp) (ρ.traceRight.psd.eigenvalues_nonneg i)
                simp [h0]
    rw [htr1, htrS]
  -- Step 4: Take traces of `absPT = sqrt1 ⊗ₖ sqrt2.transpose`!
  have habs_tr : ∑ p : Fin d₁ × Fin d₂, |hPT.eigenvalues p| =
      (∑ k : Fin d₂, Real.sqrt (h2.eigenvalues k)) ^ 2 := by
    have hU2PT : hPT.eigenvectorUnitary.1ᴴ * hPT.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hPT.eigenvectorUnitary.2
    have hU2_2 : h2.eigenvectorUnitary.1ᴴ * h2.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp h2.eigenvectorUnitary.2
    have htrL : absPT.trace = ∑ p : Fin d₁ × Fin d₂, ((|hPT.eigenvalues p| : ℝ) : ℂ) := by
      dsimp only [absPT]
      rw [Matrix.trace_mul_cycle, hU2PT, Matrix.one_mul, Matrix.trace_diagonal]
    have htr2 : sqrt2.transpose.trace = ∑ k : Fin d₂, (Real.sqrt (h2.eigenvalues k) : ℂ) := by
      rw [Matrix.trace_transpose]
      dsimp only [sqrt2]
      rw [Matrix.trace_mul_cycle, hU2_2, Matrix.one_mul, Matrix.trace_diagonal]
    have htr_eq := congrArg Matrix.trace habs_eq
    rw [htrL, Matrix.trace_kronecker, htr_sqrt_eq, htr2] at htr_eq
    have hre := congrArg Complex.re htr_eq
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, ← sq] at hre
    exact hre
  have htr_PT : ∑ p : Fin d₁ × Fin d₂, hPT.eigenvalues p = 1 := by
    have hte := hPT.trace_eq_sum_eigenvalues
    have hpt1 : (PartialTranspose ρ.m).trace = 1 := by
      have : (PartialTranspose ρ.m).trace = ρ.m.trace := by
        simp only [Matrix.trace, Matrix.diag, PartialTranspose, Matrix.of_apply]
      rw [this, mstate_m_trace ρ]
    rw [hpt1] at hte
    have hre := congrArg Complex.re hte
    simpa [Complex.re_sum] using hre.symm
  -- Step 5: `2 * negativity = ∑ |λ_p| - ∑ λ_p = (∑ √μ_k)² - 1`!
  have hneg2 : 2 * negativity ρ.m (mstate_m_isHermitian ρ) =
      (∑ p : Fin d₁ × Fin d₂, |hPT.eigenvalues p|) - ∑ p : Fin d₁ × Fin d₂, hPT.eigenvalues p := by
    unfold negativity partialTransposeEigenvalues
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    change 2 * max (-hPT.eigenvalues p) 0 = |hPT.eigenvalues p| - hPT.eigenvalues p
    rcases le_or_gt 0 (hPT.eigenvalues p) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg h, max_eq_left (by linarith)]; ring
  linarith

/-- Maximally entangled pure state `|ψ_max⟩ = (1/√d) ∑_k |k, k⟩` on `ℂ^d ⊗ ℂ^d` (`d ≥ 2`). -/
def maxEntangledVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0

lemma maxEntangledVec_norm {d : ℕ} (hd : 2 ≤ d) :
    ∑ p : Fin d × Fin d, ‖maxEntangledVec d p‖ ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin d, ∑ j : Fin d, ‖maxEntangledVec d (i, j)‖ ^ 2 = 1 / (d : ℝ) := by
    intro i
    have hstep : ∀ j : Fin d, ‖maxEntangledVec d (i, j)‖ ^ 2 = if i = j then 1 / (d : ℝ) else 0 := by
      intro j; dsimp only [maxEntangledVec]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt hd_pos.le]
      · simp
    simp_rw [hstep]; simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

/-- Maximally entangled two-qudit state `|ψ_max⟩⟨ψ_max|` as an `MState (Fin d × Fin d)`. -/
def maxEntangledState (d : ℕ) (hd : 2 ≤ d) : MState (Fin d × Fin d) :=
  pureState (maxEntangledVec d) (maxEntangledVec_norm hd)

/-- **Corollary 1 full statement (Sec. 3, Eqs. (59)–(60), pp. 12–14)**:
1. For EVERY pure state `ρ_ψ` on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`),
   `geomDiscord ρ_ψ = (1/2) C² ≤ 2 N(ρ_ψ)²` directly on Qatlib's `negativity`;
2. Equality `geomDiscord ρ_ψ = 2 N(ρ_ψ)²` holds for every pure state with `d₂ = 2` (in particular
   every pure two-qubit state);
3. For the maximally entangled pure state `|ψ_max⟩` on `H_d ⊗ H_d`,
   `geomDiscord (maxEntangledState d hd) = (d - 1)/d` (Eq. (60)). -/
theorem corollary1_negativity_bound_and_maxEntangled :
    (∀ {d₁ d₂ : ℕ} [NeZero d₁] (ψ : Fin d₁ × Fin d₂ → ℂ)
        (hψ : ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2 = 1),
      let ρ := pureState ψ hψ
      geomDiscord ρ = (1 / 2) * pureConcurrenceSq ρ ∧
      geomDiscord ρ ≤ 2 * (negativity ρ.m (mstate_m_isHermitian ρ)) ^ 2) ∧
    (∀ {d₁ : ℕ} [NeZero d₁] (ψ : Fin d₁ × Fin 2 → ℂ)
        (hψ : ∑ p : Fin d₁ × Fin 2, ‖ψ p‖ ^ 2 = 1),
      let ρ := pureState ψ hψ
      geomDiscord ρ = 2 * (negativity ρ.m (mstate_m_isHermitian ρ)) ^ 2) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      have : NeZero d := ⟨by omega⟩
      geomDiscord (maxEntangledState d hd) = ((d : ℝ) - 1) / (d : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ _ ψ hψ ρ
    obtain ⟨hD, hC⟩ := corollary1_pure_exact_discord ψ hψ
    have hN := pureState_negativity_eq ψ hψ
    let μ : Fin d₂ → ℝ := (mstate_m_isHermitian ρ.traceLeft).eigenvalues
    have hμ_nn : ∀ k, 0 ≤ μ k := fun k => ρ.traceLeft.psd.eigenvalues_nonneg k
    have hμ_sum : ∑ k, μ k = 1 := by
      have hte := (mstate_m_isHermitian ρ.traceLeft).trace_eq_sum_eigenvalues
      rw [mstate_m_trace ρ.traceLeft] at hte
      have hre := congrArg Complex.re hte
      simpa [Complex.re_sum] using hre.symm
    have hpur : (ρ.traceLeft.m * ρ.traceLeft.m).trace.re = ∑ k, μ k ^ 2 :=
      mstate_purity_eq_sum_sq_eigs ρ.traceLeft
    -- `2 N = (∑ √μ_k)² - 1 = ∑_{k ≠ m} √(μ_k μ_m)`,
    -- so `2 N² = (1/2) (∑_{k ≠ m} √(μ_k μ_m))² ≥ (1/2) ∑_{k ≠ m} 2 (μ_k μ_m) = ∑_{k ≠ m} μ_k μ_m = 1 - ∑ μ_k²`!
    -- Even cleaner: write `S := ∑_{k < m} √(μ_k μ_m)` so `N = S` and `1 - ∑ μ_k² = 2 ∑_{k < m} μ_k μ_m ≤ 2 S²`!
    have h2N_eq : 2 * negativity ρ.m (mstate_m_isHermitian ρ) =
        ∑ k : Fin d₂, ∑ m : Fin d₂, if k = m then (0 : ℝ) else Real.sqrt (μ k * μ m) := by
      have hsq : (∑ k : Fin d₂, Real.sqrt (μ k)) ^ 2 =
          (∑ k : Fin d₂, μ k) +
          ∑ k : Fin d₂, ∑ m : Fin d₂, if k = m then (0 : ℝ) else Real.sqrt (μ k * μ m) := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hdiag : ∑ k : Fin d₂, μ k =
            ∑ k : Fin d₂, ∑ m : Fin d₂, if k = m then μ k else 0 :=
          Finset.sum_congr rfl fun k _ => by simp
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with h
        · subst h; rw [add_zero, Real.mul_self_sqrt (hμ_nn k)]
        · rw [zero_add, ← Real.sqrt_mul (hμ_nn k)]
      change 2 * negativity ρ.m (mstate_m_isHermitian ρ) = _
      linarith [hN, hsq, hμ_sum]
    have hN_eq_lt : negativity ρ.m (mstate_m_isHermitian ρ) =
        ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then Real.sqrt (μ k * μ m) else 0 := by
      have hsym : ∑ k : Fin d₂, ∑ m : Fin d₂,
            (if k = m then (0 : ℝ) else Real.sqrt (μ k * μ m)) =
          2 * ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then Real.sqrt (μ k * μ m) else 0 := by
        have hgt : ∑ k : Fin d₂, ∑ m : Fin d₂, (if m < k then Real.sqrt (μ k * μ m) else 0) =
            ∑ k : Fin d₂, ∑ m : Fin d₂, (if k < m then Real.sqrt (μ k * μ m) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> simp [mul_comm]
        have hsplit : ∑ k : Fin d₂, ∑ m : Fin d₂,
              (if k = m then (0 : ℝ) else Real.sqrt (μ k * μ m)) =
            (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then Real.sqrt (μ k * μ m) else 0) +
            (∑ k : Fin d₂, ∑ m : Fin d₂, if m < k then Real.sqrt (μ k * μ m) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rcases lt_trichotomy k m with hlt | heq | hgt'
          · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
          · subst heq; simp
          · simp [hgt', ne_of_gt hgt', not_lt.mpr (le_of_lt hgt')]
        linarith
      linarith
    have hD_eq_lt : 1 - ∑ k : Fin d₂, μ k ^ 2 =
        2 * ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0 := by
      have h1 : (∑ k : Fin d₂, μ k) ^ 2 =
          (∑ k : Fin d₂, μ k ^ 2) +
          2 * ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0 := by
        rw [sq, Finset.sum_mul]
        have hLHS : ∑ k : Fin d₂, μ k * ∑ m : Fin d₂, μ m =
            ∑ k : Fin d₂, ∑ m : Fin d₂, μ k * μ m :=
          Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        rw [hLHS]
        have hgt : ∑ k : Fin d₂, ∑ m : Fin d₂, (if m < k then μ k * μ m else 0) =
            ∑ k : Fin d₂, ∑ m : Fin d₂, (if k < m then μ k * μ m else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> simp [mul_comm]
        have hdiag : ∑ k : Fin d₂, μ k ^ 2 =
            ∑ k : Fin d₂, ∑ m : Fin d₂, if k = m then μ k * μ m else 0 :=
          Finset.sum_congr rfl fun k _ => by simp [sq]
        have htri : ∑ k : Fin d₂, ∑ m : Fin d₂, μ k * μ m =
            (∑ k : Fin d₂, ∑ m : Fin d₂, if k = m then μ k * μ m else 0) +
            (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0) +
            (∑ k : Fin d₂, ∑ m : Fin d₂, if m < k then μ k * μ m else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rcases lt_trichotomy k m with hlt | heq | hgt'
          · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
          · subst heq; simp
          · simp [hgt', ne_of_gt hgt', not_lt.mpr (le_of_lt hgt')]
        rw [hgt, ← hdiag] at htri
        have h2S : ((∑ k : Fin d₂, μ k ^ 2) +
              (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0)) +
              (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0) =
            (∑ k : Fin d₂, μ k ^ 2) +
              2 * (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0) := by ring
        exact htri.trans h2S
      rw [hμ_sum, one_pow] at h1
      linarith
    have hsum_sq_le : ∑ k : Fin d₂, ∑ m : Fin d₂, (if k < m then μ k * μ m else 0) ≤
        (∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then Real.sqrt (μ k * μ m) else 0) ^ 2 := by
      -- For nonnegative reals `a_p ≥ 0`, `∑ a_p² ≤ (∑ a_p)²`!
      let a : Fin d₂ × Fin d₂ → ℝ := fun p => if p.1 < p.2 then Real.sqrt (μ p.1 * μ p.2) else 0
      have ha_nn : ∀ p, 0 ≤ a p := fun p => by
        dsimp only [a]; split_ifs
        · exact Real.sqrt_nonneg _
        · exact le_refl 0
      have hsq_le : ∑ p : Fin d₂ × Fin d₂, a p ^ 2 ≤ (∑ p : Fin d₂ × Fin d₂, a p) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun q _ => ha_nn q) (Finset.mem_univ p)) (ha_nn p)
      have hL : ∑ p : Fin d₂ × Fin d₂, a p ^ 2 =
          ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then μ k * μ m else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        dsimp only [a]
        split_ifs
        · exact Real.sq_sqrt (mul_nonneg (hμ_nn k) (hμ_nn m))
        · simp
      have hR : ∑ p : Fin d₂ × Fin d₂, a p =
          ∑ k : Fin d₂, ∑ m : Fin d₂, if k < m then Real.sqrt (μ k * μ m) else 0 :=
        Fintype.sum_prod_type _
      rw [hL, hR] at hsq_le
      exact hsq_le
    refine ⟨hC, ?_⟩
    rw [hD, hpur, hD_eq_lt, hN_eq_lt]
    linarith
  · intro d₁ _ ψ hψ ρ
    obtain ⟨hD, _⟩ := corollary1_pure_exact_discord ψ hψ
    have hN := pureState_negativity_eq ψ hψ
    let μ : Fin 2 → ℝ := (mstate_m_isHermitian ρ.traceLeft).eigenvalues
    have hμ0 : 0 ≤ μ 0 := ρ.traceLeft.psd.eigenvalues_nonneg 0
    have hμ1 : 0 ≤ μ 1 := ρ.traceLeft.psd.eigenvalues_nonneg 1
    have hμ_sum : μ 0 + μ 1 = 1 := by
      have hte := (mstate_m_isHermitian ρ.traceLeft).trace_eq_sum_eigenvalues
      rw [mstate_m_trace ρ.traceLeft] at hte
      have hre := congrArg Complex.re hte
      simpa [Complex.re_sum, Fin.sum_univ_two, μ] using hre.symm
    have hpur : (ρ.traceLeft.m * ρ.traceLeft.m).trace.re = μ 0 ^ 2 + μ 1 ^ 2 := by
      simpa [Fin.sum_univ_two, μ] using mstate_purity_eq_sum_sq_eigs ρ.traceLeft
    have hN2 : negativity ρ.m (mstate_m_isHermitian ρ) = Real.sqrt (μ 0) * Real.sqrt (μ 1) := by
      simp only [Fin.sum_univ_two] at hN
      have hs0 := Real.sq_sqrt hμ0
      have hs1 := Real.sq_sqrt hμ1
      nlinarith
    rw [hD, hpur, hN2, mul_pow, Real.sq_sqrt hμ0, Real.sq_sqrt hμ1]
    nlinarith
  · intro d hd
    have : NeZero d := ⟨by omega⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hD := (corollary1_pure_exact_discord (maxEntangledVec d) (maxEntangledVec_norm hd)).1
    have hmarg : (maxEntangledState d hd).traceLeft.m =
        ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext j₁ j₂
      rw [traceLeft_m_apply]
      change ∑ i : Fin d, maxEntangledVec d (i, j₁) * star (maxEntangledVec d (i, j₂)) = _
      simp only [maxEntangledVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hstep : ∀ i : Fin d,
          (if i = j₁ then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) *
            star (if i = j₂ then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) =
          if i = j₁ then (if j₁ = j₂ then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) else 0 := by
        intro i
        by_cases h1 : i = j₁
        · subst h1
          by_cases h2 : i = j₂
          · subst h2
            simp only [↓reduceIte]
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hd_pos.le]
          · simp [h2]
        · simp [h1]
      simp_rw [hstep]
      simp
    have hpur : ((maxEntangledState d hd).traceLeft.m * (maxEntangledState d hd).traceLeft.m).trace.re =
        1 / (d : ℝ) := by
      rw [hmarg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have hC : ((1 / (d : ℝ) : ℝ) : ℂ) * (((1 / (d : ℝ) : ℝ) : ℂ) * (d : ℂ)) =
          ((1 / (d : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1; field_simp [hd_pos.ne']
      rw [hC, Complex.ofReal_re]
    change geomDiscord (maxEntangledState d hd) =
      1 - ((maxEntangledState d hd).traceLeft.m * (maxEntangledState d hd).traceLeft.m).trace.re at hD
    rw [hD, hpur]
    field_simp [hd_pos.ne']

/-! ## Section 2: Independent direct proof of Theorem 2 (Eqs. (70)–(71)) & Stronger Bound `s001` -/

/-- **Supplemental `s001` (Strictly Stronger Universal Purity Bound for Theorem 2)**:
For EVERY two-qudit state `ρ` (pure or mixed) on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`),
measuring `H_{d₂}` in an eigenbasis of `ρ₂` yields
`geomDiscord ρ ≤ 1 - Tr(ρ₂²) = ((d₂ - 1)/d₂)(1 - ‖r₂‖²)`.
This directly strengthens Theorem 2 Eq. (70) (`1 - ‖r₂‖²/(d₂ + 1)`) for every mixed state with
`r₂ ≠ 0`, and avoids both false Theorem 1 Eq. (46) and the invalid mixed-state Eq. (20)
substitution in the paper's proof. -/
theorem repair_s001_theorem2_stronger_purity_bound {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) :
    have : NeZero d₁ := ⟨by omega⟩
    geomDiscord ρ ≤ 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re ∧
    geomDiscord ρ ≤ (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - ∑ j, blochVec2 B₂ ρ j ^ 2) := by
  have : NeZero d₁ := ⟨by omega⟩
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  -- Diagonalize `ρ₂`: let `U = ρ₂.eigenvectorUnitary`, `p_k = ρ₂.eigenvalues k ≥ 0`.
  let h2 := mstate_m_isHermitian ρ.traceLeft
  let U : Matrix.unitaryGroup (Fin d₂) ℂ := h2.eigenvectorUnitary
  -- Write `ρ.m = Rᴴ * R` via spectral square root `R = diag(√λ_α) * Wᴴ`.
  let hρ := mstate_m_isHermitian ρ
  let R : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
    Matrix.diagonal (fun α => (Real.sqrt (hρ.eigenvalues α) : ℂ)) * hρ.eigenvectorUnitary.1ᴴ
  have hR_sq : Rᴴ * R = ρ.m := by
    dsimp only [R]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hD_conj : (Matrix.diagonal (fun α => (Real.sqrt (hρ.eigenvalues α) : ℂ)))ᴴ =
        Matrix.diagonal (fun α => (Real.sqrt (hρ.eigenvalues α) : ℂ)) := by
      ext α β; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    rw [hD_conj, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hsqD : Matrix.diagonal (fun α =>
        (Real.sqrt (hρ.eigenvalues α) : ℂ) * (Real.sqrt (hρ.eigenvalues α) : ℂ)) =
        Matrix.diagonal (fun α => (hρ.eigenvalues α : ℂ)) := by
      ext α β; simp only [Matrix.diagonal_apply]
      split_ifs
      · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg α)]
      · simp
    rw [hsqD, ← Matrix.mul_assoc]
    exact (isHermitian_spectral_mul hρ).symm
  -- Transform `B := R * (1 ⊗ U)`, so `condBlock ρ U k l i₁ i₂ = ∑ α, conj(B α (i₁, k)) * B α (i₂, l)`!
  let B : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
    R * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)
  have hblk_B : ∀ (k l : Fin d₂) (i₁ i₂ : Fin d₁),
      condBlock ρ U k l i₁ i₂ = ∑ α : Fin d₁ × Fin d₂, star (B α (i₁, k)) * B α (i₂, l) := by
    intro k l i₁ i₂
    rw [condBlock_eq_unitary_conj, ← hR_sq]
    have hEq : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ) * (Rᴴ * R) *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1) = Bᴴ * B := by
      have hkronH : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ =
          (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          star_mul']
        by_cases ha : a₁ = a₂
        · subst ha; simp
        · simp [ha, Ne.symm ha]
      have hBH : Bᴴ = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ) * Rᴴ := by
        calc
          Bᴴ = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ * Rᴴ := Matrix.conjTranspose_mul R _
          _ = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ) * Rᴴ := by rw [hkronH]
      rw [hBH]
      dsimp only [B]
      simp only [Matrix.mul_assoc]
    rw [hEq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ => by simp [Matrix.conjTranspose_apply]
  -- Column-block mass `p k := ∑ i, ∑ α, ‖B α (i, k)‖² = (Uᴴ ρ₂ U)_{k k} = h2.eigenvalues k`!
  have hcol_mass : ∀ k : Fin d₂,
      ∑ i : Fin d₁, ∑ α : Fin d₁ × Fin d₂, ‖B α (i, k)‖ ^ 2 = h2.eigenvalues k := by
    intro k
    have hC : (∑ i : Fin d₁, ∑ α : Fin d₁ × Fin d₂, ((‖B α (i, k)‖ ^ 2 : ℝ) : ℂ)) =
        (h2.eigenvalues k : ℂ) := by
      have h1 : ∀ i : Fin d₁, ∑ α : Fin d₁ × Fin d₂, ((‖B α (i, k)‖ ^ 2 : ℝ) : ℂ) =
          condBlock ρ U k k i i := by
        intro i
        rw [hblk_B k k i i]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      simp_rw [h1]
      have htr : ∑ i : Fin d₁, condBlock ρ U k k i i = (diagBlock ρ U k).trace := rfl
      rw [htr, diagBlock_trace]
      have hdiag : (U.1ᴴ * ρ.traceLeft.m * U.1) k k = (h2.eigenvalues k : ℂ) := by
        have := congrFun (congrFun (isHermitian_conj_eigenvectorUnitary h2) k) k
        simpa [U, Matrix.diagonal_apply_eq] using this
      rw [← hdiag]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
        simp only [unitaryCol]
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  -- By Cauchy–Schwarz on `α`, `‖condBlock ρ U k l i₁ i₂‖² ≤ (∑_α ‖B α (i₁, k)‖²)(∑_α ‖B α (i₂, l)‖²)`!
  have hblk_le : ∀ k l : Fin d₂,
      hsNormSq (condBlock ρ U k l) ≤ h2.eigenvalues k * h2.eigenvalues l := by
    intro k l
    unfold hsNormSq
    have hpt : ∀ i₁ i₂ : Fin d₁,
        ‖condBlock ρ U k l i₁ i₂‖ ^ 2 ≤
          (∑ α : Fin d₁ × Fin d₂, ‖B α (i₁, k)‖ ^ 2) *
          (∑ α : Fin d₁ × Fin d₂, ‖B α (i₂, l)‖ ^ 2) := by
      intro i₁ i₂
      rw [hblk_B k l i₁ i₂]
      have htri : ‖∑ α : Fin d₁ × Fin d₂, star (B α (i₁, k)) * B α (i₂, l)‖ ≤
          ∑ α : Fin d₁ × Fin d₂, ‖B α (i₁, k)‖ * ‖B α (i₂, l)‖ := by
        calc
          ‖∑ α, star (B α (i₁, k)) * B α (i₂, l)‖
            ≤ ∑ α, ‖star (B α (i₁, k)) * B α (i₂, l)‖ := norm_sum_le _ _
          _ = ∑ α, ‖B α (i₁, k)‖ * ‖B α (i₂, l)‖ :=
              Finset.sum_congr rfl fun α _ => by rw [norm_mul, norm_star]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d₁ × Fin d₂))
        (fun α => ‖B α (i₁, k)‖) (fun α => ‖B α (i₂, l)‖)
      have hsq_le : ‖∑ α : Fin d₁ × Fin d₂, star (B α (i₁, k)) * B α (i₂, l)‖ ^ 2 ≤
          (∑ α : Fin d₁ × Fin d₂, ‖B α (i₁, k)‖ * ‖B α (i₂, l)‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ α : Fin d₁ × Fin d₂, star (B α (i₁, k)) * B α (i₂, l))]
      exact le_trans hsq_le hcs
    calc
      ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁, ‖condBlock ρ U k l i₁ i₂‖ ^ 2
        ≤ ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁,
            (∑ α, ‖B α (i₁, k)‖ ^ 2) * (∑ α, ‖B α (i₂, l)‖ ^ 2) :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => hpt i₁ i₂
      _ = (∑ i₁ : Fin d₁, ∑ α, ‖B α (i₁, k)‖ ^ 2) * (∑ i₂ : Fin d₁, ∑ α, ‖B α (i₂, l)‖ ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => (Finset.mul_sum _ _ _).symm
      _ = h2.eigenvalues k * h2.eigenvalues l := by rw [hcol_mass k, hcol_mass l]
  -- Sum over `k ≠ l`!
  have hsum1 : ∑ k : Fin d₂, h2.eigenvalues k = 1 := by
    have hte := h2.trace_eq_sum_eigenvalues
    rw [mstate_m_trace ρ.traceLeft] at hte
    have hre := congrArg Complex.re hte
    simpa [Complex.re_sum] using hre.symm
  have hpur : (ρ.traceLeft.m * ρ.traceLeft.m).trace.re = ∑ k : Fin d₂, h2.eigenvalues k ^ 2 :=
    mstate_purity_eq_sum_sq_eigs ρ.traceLeft
  have h1 : geomDiscord ρ ≤ 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by
    calc
      geomDiscord ρ ≤ hsNormSq (ρ.m - projMeasureMat ρ U) := geomDiscord_le_projMeasure ρ U
      _ = ∑ k : Fin d₂, ∑ l : Fin d₂, if k = l then 0 else hsNormSq (condBlock ρ U k l) :=
            (hsNormSq_projMeasure_eq_offDiag ρ U).1
      _ ≤ ∑ k : Fin d₂, ∑ l : Fin d₂, if k = l then 0 else h2.eigenvalues k * h2.eigenvalues l := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
            split_ifs
            · exact le_refl 0
            · exact hblk_le k l
      _ = (∑ k : Fin d₂, h2.eigenvalues k) ^ 2 - ∑ k : Fin d₂, h2.eigenvalues k ^ 2 := by
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            have hdiag : ∑ k : Fin d₂, h2.eigenvalues k ^ 2 =
                ∑ k : Fin d₂, ∑ l : Fin d₂, if k = l then h2.eigenvalues k * h2.eigenvalues l else 0 :=
              Finset.sum_congr rfl fun k _ => by simp [sq]
            rw [hdiag, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
      _ = 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re := by rw [hsum1, one_pow, hpur]
  have hbloch_id : 1 - (ρ.traceLeft.m * ρ.traceLeft.m).trace.re =
      (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - ∑ j, blochVec2 B₂ ρ j ^ 2) := by
    have hdot := trace_mul_eq_bloch_dot hd₂ B₂ ρ.traceLeft ρ.traceLeft
    have hsq : ∑ j, blochVec B₂ ρ.traceLeft j * blochVec B₂ ρ.traceLeft j =
        ∑ j, blochVec2 B₂ ρ j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [hsq] at hdot
    rw [hdot]
    field_simp [hd₂_pos.ne']; ring
  exact ⟨h1, by rwa [← hbloch_id]⟩

/-- **Theorem 2 (Sec. 4, Eqs. (70)–(71), p. 15 — Independent Rigorous Proof)**:
For EVERY two-qudit state `ρ` (pure or mixed) on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`),
`geomDiscord ρ ≤ ((d₂ - 1)/d₂)(1 - ‖r₂‖²/(d₂ + 1)) ≤ (d₂ - 1)/d₂`,
directly implied by the strictly stronger universal purity bound `s001`. -/
theorem theorem2_upper_bounds {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) :
    have : NeZero d₁ := ⟨by omega⟩
    geomDiscord ρ ≤
      (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1)) ∧
    (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1)) ≤
      ((d₂ : ℝ) - 1) / (d₂ : ℝ) := by
  have : NeZero d₁ := ⟨by omega⟩
  have hd₂_ge2 : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
  have hstrong := (repair_s001_theorem2_stronger_purity_bound hd₁ hd₂ B₂ ρ).2
  have hnn : 0 ≤ ∑ j, blochVec2 B₂ ρ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiv_le : (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1) ≤ ∑ j, blochVec2 B₂ ρ j ^ 2 := by
    exact div_le_self hnn (by linarith)
  have hcoef : 0 ≤ ((d₂ : ℝ) - 1) / (d₂ : ℝ) := div_nonneg (by linarith) (by linarith)
  have h1 : (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - ∑ j, blochVec2 B₂ ρ j ^ 2) ≤
      (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have h2 : (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (1 - (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1)) ≤
      ((d₂ : ℝ) - 1) / (d₂ : ℝ) := by
    have hdiv_nn : 0 ≤ (∑ j, blochVec2 B₂ ρ j ^ 2) / ((d₂ : ℝ) + 1) := by positivity
    nlinarith
  exact ⟨le_trans hstrong h1, h2⟩

/-! ## Section 3: Theorem 3 valid bounds (Eqs. (76), (80)–(81)) & Proposition 3 (Eqs. (27), (83)–(87)) -/

/-- **Theorem 3 valid parts (Sec. 4, Eqs. (76), (80)–(81), pp. 16–17)**:
For EVERY two-qudit state `ρ` on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`), with sorted eigenvalues
`λ_0 ≥ λ_1 ≥ ...` of `T_ρᵀ T_ρ`:
1. Valid lower bound Eq. (76): `(1/4) Tr(Tᵀ T) - (1/4) ∑_{i < d₂ - 1} λ_i ≤ geomDiscord ρ`;
2. Valid first upper bound Eq. (76): `geomDiscord ρ ≤ (1/4) Tr(Tᵀ T)`;
3. Valid Eq. (81) upper bound: `geomDiscord ρ ≤ J₁ = (d₁ d₂ - 1)/(d₁ d₂) - ((d₁ - 1)/(d₁ d₂)) ‖r₁‖² - ((d₂ - 1)/(d₁ d₂)) ‖r₂‖²`.
(The second upper bound of Eq. (76) and `J₂` Eq. (82) are false and refuted in `erratum_e003`.) -/
theorem theorem3_valid_bounds {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂))
    (σ : Fin (d₂ ^ 2 - 1) ≃ Fin (d₂ ^ 2 - 1))
    (hTT_herm : ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).IsHermitian)
    (hσ : Antitone (fun i => hTT_herm.eigenvalues (σ i))) :
    have : NeZero d₁ := ⟨by omega⟩
    (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace -
      (1 / 4 : ℝ) * (∑ i : Fin (d₂ ^ 2 - 1), if i.1 < d₂ - 1 then hTT_herm.eigenvalues (σ i) else 0) ≤
      geomDiscord ρ ∧
    geomDiscord ρ ≤ (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ∧
    geomDiscord ρ ≤
      ((d₁ : ℝ) * (d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ)) -
      (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) -
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) := by
  have : NeZero d₁ := ⟨by omega⟩
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd₂1_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    linarith
  -- Part 1: Lower bound via Proposition 2 + `Tr(|r₂⟩⟨r₂| Π_U) ≤ ‖r₂‖²` + Ky Fan on `Tᵀ T`
  have hlb : (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace -
      (1 / 4 : ℝ) * (∑ i : Fin (d₂ ^ 2 - 1), if i.1 < d₂ - 1 then hTT_herm.eigenvalues (σ i) else 0) ≤
      geomDiscord ρ := by
    rw [proposition2_exact_variational hd₁ hd₂ B₁ B₂ ρ, gMat_trace]
    have hsup : (⨆ U : Matrix.unitaryGroup (Fin d₂) ℂ, (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace) ≤
        (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
        (1 / 4 : ℝ) * (∑ i : Fin (d₂ ^ 2 - 1), if i.1 < d₂ - 1 then hTT_herm.eigenvalues (σ i) else 0) := by
      refine ciSup_le fun U => ?_
      obtain ⟨hsym, hidem, hpsdP, htrP, _⟩ := lemma1_blochSimplexProj_isProj hd₂ B₂ U
      have hdecomp : (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace =
          (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) *
            (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace +
          (1 / 4 : ℝ) * (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace := by
        simp [gMat, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
      -- `Tr(|r₂⟩⟨r₂| Π) = ⟨r₂, Π r₂⟩ = ‖Π r₂‖² ≤ ‖r₂‖²` because `I - Π = (I - Π)² ≥ 0`!
      have hr2_le : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace ≤
          ∑ j, blochVec2 B₂ ρ j ^ 2 := by
        have htr_dot : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace =
            blochVec2 B₂ ρ ⬝ᵥ (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hs := congrFun (congrFun hsym.eq a) b
          simp only [Matrix.conjTranspose_apply, star_trivial] at hs
          rw [hs]; ring
        have hq : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace =
            ∑ i, ((blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) ^ 2 := by
          have h2 : blochVec2 B₂ ρ ⬝ᵥ (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) =
              blochVec2 B₂ ρ ⬝ᵥ ((blochSimplexProj B₂ U * blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ)) := by
            rw [hidem]
          rw [htr_dot, h2, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec, sq, Finset.mul_sum, Finset.sum_mul]
          trans ∑ i, ∑ a, ∑ b,
              blochVec2 B₂ ρ a * blochSimplexProj B₂ U i a *
                (blochSimplexProj B₂ U i b * blochVec2 B₂ ρ b)
          · trans ∑ a, ∑ i, ∑ b,
                blochVec2 B₂ ρ a * blochSimplexProj B₂ U i a *
                  (blochSimplexProj B₂ U i b * blochVec2 B₂ ρ b)
            · refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun b _ => ?_
              have hs := congrFun (congrFun hsym.eq i) a
              simp only [Matrix.conjTranspose_apply, star_trivial] at hs
              rw [hs]; ring
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
        have hdiff_nn : 0 ≤ ∑ i, (blochVec2 B₂ ρ i - (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hcross : ∑ i, blochVec2 B₂ ρ i * (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i =
            ∑ i, ((blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) ^ 2 := by
          rw [← hq]; exact htr_dot.symm
        have hexp : ∑ i, (blochVec2 B₂ ρ i - (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) ^ 2 =
            (∑ i, blochVec2 B₂ ρ i ^ 2) -
            2 * (∑ i, blochVec2 B₂ ρ i * (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) +
            ∑ i, ((blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) i) ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hTT_le : (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace ≤
          ∑ i : Fin (d₂ ^ 2 - 1), if i.1 < d₂ - 1 then hTT_herm.eigenvalues (σ i) else 0 := by
        have hr : d₂ - 1 ≤ d₂ ^ 2 - 1 := by
          have : d₂ ≤ d₂ ^ 2 := by nlinarith
          omega
        have htr' : (blochSimplexProj B₂ U).trace = ((d₂ - 1 : ℕ) : ℝ) := by
          rw [htrP, Nat.cast_sub (by omega : 1 ≤ d₂), Nat.cast_one]
        exact trace_mul_proj_le_sum_top_eigs _ _ hTT_herm hsym hidem (d₂ - 1) hr htr' σ hσ
      rw [hdecomp]
      have hcoef : 0 ≤ ((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ)) := by positivity
      nlinarith
    linarith
  -- Part 2: First upper bound `geomDiscord ρ ≤ (1/4) Tr(Tᵀ T)` by picking `U = ρ₂.eigenvectorUnitary`!
  -- Because `ρ₂ = ∑_k p_k |u_k⟩⟨u_k|`, its Bloch vector is `r₂ = ∑_k p_k y_k`, hence `Π_U r₂ = r₂`!
  have hub1 : geomDiscord ρ ≤ (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace := by
    let h2 := mstate_m_isHermitian ρ.traceLeft
    let U := h2.eigenvectorUnitary
    have hle := geomDiscord_le_projMeasure ρ U
    rw [projMeasure_dist_eq_gMat hd₁ hd₂ B₁ B₂ ρ U, gMat_trace] at hle
    -- Prove `r₂ = ∑_k p_k y_k`!
    have hr2_comb : blochVec2 B₂ ρ = fun j =>
        ∑ k : Fin d₂, h2.eigenvalues k * basisBlochVec B₂ U k j := by
      have hspec_sum : ρ.traceLeft.m = ∑ k : Fin d₂, (h2.eigenvalues k : ℂ) • vecProj (unitaryCol U k) := by
        have hspec := isHermitian_spectral_mul h2
        ext a b
        have hab := congrFun (congrFun hspec a) b
        rw [hab]
        change (h2.eigenvectorUnitary.1 *
            Matrix.diagonal (fun k => (h2.eigenvalues k : ℂ)) *
            h2.eigenvectorUnitary.1ᴴ) a b =
          (∑ k : Fin d₂, (h2.eigenvalues k : ℂ) • vecProj (unitaryCol h2.eigenvectorUnitary k)) a b
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj, Matrix.of_apply, unitaryCol,
          Finset.sum_mul]
        have hstep : ∀ k : Fin d₂, ∑ m : Fin d₂,
            h2.eigenvectorUnitary.1 a m * (if m = k then (h2.eigenvalues m : ℂ) else 0) *
              star (h2.eigenvectorUnitary.1 b k) =
            (h2.eigenvalues k : ℂ) * (h2.eigenvectorUnitary.1 a k * star (h2.eigenvectorUnitary.1 b k)) := by
          intro k
          have h0 : ∀ m : Fin d₂,
              h2.eigenvectorUnitary.1 a m * (if m = k then (h2.eigenvalues m : ℂ) else 0) *
                star (h2.eigenvectorUnitary.1 b k) =
              if m = k then (h2.eigenvalues k : ℂ) *
                (h2.eigenvectorUnitary.1 a k * star (h2.eigenvectorUnitary.1 b k)) else 0 := by
            intro m; split_ifs with hm
            · subst hm; ring
            · simp
          simp_rw [h0]; simp
        simp_rw [hstep]
      ext j
      simp only [blochVec2, basisBlochVec, blochVec]
      have htr_eq : (ρ.traceLeft.m * B₂.op j).trace.re =
          ((∑ k : Fin d₂, (h2.eigenvalues k : ℂ) • vecProj (unitaryCol U k)) * B₂.op j).trace.re :=
        congrArg (fun M => (M * B₂.op j).trace.re) hspec_sum
      rw [htr_eq, Matrix.sum_mul, Matrix.trace_sum]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        change Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
            (h2.eigenvalues k * (vecProj (unitaryCol U k) * B₂.op j).trace.re) =
          h2.eigenvalues k * (Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
            (vecProj (unitaryCol U k) * B₂.op j).trace.re)
        ring
    -- Since `Π_U y_k = y_k` (Lemma 1), `Π_U r₂ = r₂`!
    obtain ⟨hsym, _, _, _, hfix⟩ := lemma1_blochSimplexProj_isProj hd₂ B₂ U
    have hPr2 : (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) = blochVec2 B₂ ρ := by
      ext i
      rw [hr2_comb]
      have hlin : (blochSimplexProj B₂ U).mulVec
          (fun j => ∑ k : Fin d₂, h2.eigenvalues k * basisBlochVec B₂ U k j) i =
          ∑ k : Fin d₂, h2.eigenvalues k * (blochSimplexProj B₂ U).mulVec (basisBlochVec B₂ U k) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlin]
      simp_rw [hfix]
    have htr_r2 : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace =
        ∑ j, blochVec2 B₂ ρ j ^ 2 := by
      have h1 : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace =
          ∑ j, blochVec2 B₂ ρ j * (blochSimplexProj B₂ U).mulVec (blochVec2 B₂ ρ) j := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hs := congrFun (congrFun hsym.eq a) b
        simp only [Matrix.conjTranspose_apply, star_trivial] at hs
        rw [hs]; ring
      rw [h1, hPr2]
      exact Finset.sum_congr rfl fun j _ => (sq _).symm
    have htr_TT_nn : 0 ≤ (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace := by
      unfold blochSimplexProj
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
      have hterm : (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) *
          Matrix.vecMulVec (basisBlochVec B₂ U k) (basisBlochVec B₂ U k)).trace =
          ∑ i : Fin (d₁ ^ 2 - 1), (∑ j : Fin (d₂ ^ 2 - 1), corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
        trans ∑ i, ∑ a, ∑ b,
            corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b *
              (basisBlochVec B₂ U k b * basisBlochVec B₂ U k a)
        · rw [Finset.sum_comm]
          trans ∑ b, ∑ i, ∑ a,
              corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b *
                (basisBlochVec B₂ U k b * basisBlochVec B₂ U k a)
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by ring
      rw [hterm]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGtr : (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace =
        (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
        (1 / 4 : ℝ) * (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace := by
      simp [gMat, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, htr_r2]
    linarith
  -- Part 3: `geomDiscord ρ ≤ J₁` directly from `hub1` and purity bound Eq. (22)!
  have h22 := (twoQudit_purity_identities hd₁ hd₂ B₁ B₂ ρ).2.2.2
  exact ⟨hlb, hub1, by linarith⟩

/-- **Proposition 3 (Sec. 4, Eqs. (26)–(27), (83)–(85), p. 17)** directly on Qatlib's canonical
`Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable`:
For EVERY separable state `ρ` on `H_d ⊗ H_d` (`d ≥ 2`),
`(1/4) Tr(T_ρᵀ T_ρ) ≤ ((d - 1)/d)²` and hence `geomDiscord ρ ≤ ((d - 1)/d)²`
(in particular `geomDiscord ρ ≤ 1/4` for every separable two-qubit state!). -/
theorem proposition3_separable_bound {d : ℕ} (hd : 2 ≤ d)
    (B₁ B₂ : TracelessHermBasis d) (ρ : MState (Fin d × Fin d))
    (hsep : IsSeparable ρ.m) :
    have : NeZero d := ⟨by omega⟩
    (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ≤
      (((d : ℝ) - 1) / (d : ℝ)) ^ 2 ∧
    geomDiscord ρ ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨N, A, B, hA_psd, hB_psd, hρ_eq⟩ := hsep
  -- Helper: for any PSD matrix `M` on `Fin d`, `∑ i, (Re Tr(M Υ_i))² ≤ (2(d-1)/d) * (Re Tr(M))²`!
  have hpsd_bloch_bound : ∀ (Bas : TracelessHermBasis d) (M : Matrix (Fin d) (Fin d) ℂ),
      M.PosSemidef →
      ∑ i : Fin (d ^ 2 - 1), ((M * Bas.op i).trace.re) ^ 2 ≤
        (2 * ((d : ℝ) - 1) / (d : ℝ)) * (M.trace.re) ^ 2 := by
    intro Bas M hM
    have htr_nn : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp hM.trace_nonneg).1
    have htr_im : M.trace.im = 0 := (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm
    rcases eq_or_lt_of_le htr_nn with htr0 | htr_pos
    · -- `Tr(M) = 0` and `M ≥ 0` implies `M = 0`!
      have hM0 : M = 0 := by
        have heigs : ∀ k, hM.isHermitian.eigenvalues k = 0 := by
          have hs : ∑ k, hM.isHermitian.eigenvalues k = 0 := by
            have hte := hM.isHermitian.trace_eq_sum_eigenvalues
            have hre := congrArg Complex.re hte
            simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
            linarith
          exact fun k => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            hM.eigenvalues_nonneg j).mp hs k (Finset.mem_univ _)
        have hsp := isHermitian_spectral_mul hM.isHermitian
        simp [heigs] at hsp; exact hsp
      simp [hM0]
    · -- Normalize `σ = M / Tr(M) : MState (Fin d)` and apply Eq. (6) `‖r(σ)‖² ≤ 1`!
      let σ : MState (Fin d) :=
        { M := ⟨((M.trace.re)⁻¹ : ℝ) • M, by
            rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
              hM.isHermitian.eq, star_trivial]⟩
          nonneg := by
            rw [HermitianMat.zero_le_iff]
            exact hM.smul (inv_nonneg.mpr htr_pos.le)
          tr := by
            rw [HermitianMat.trace_eq_re_trace]
            change (((M.trace.re)⁻¹ : ℝ) • M).trace.re = 1
            simp only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact inv_mul_cancel₀ htr_pos.ne' }
      have hnorm1 := (blochVec_normSq_eq hd Bas σ).2
      have hrel : ∀ i, blochVec Bas σ i ^ 2 =
          ((d : ℝ) / (2 * ((d : ℝ) - 1))) * ((M.trace.re)⁻¹ * (M * Bas.op i).trace.re) ^ 2 := by
        intro i
        unfold blochVec
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        congr 1
        have hsm : (σ.m * Bas.op i).trace.re = (M.trace.re)⁻¹ * (M * Bas.op i).trace.re := by
          change ((((M.trace.re)⁻¹ : ℝ) • M) * Bas.op i).trace.re = _
          rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hsm]
      simp_rw [hrel, mul_pow, ← Finset.mul_sum] at hnorm1
      have hmul := mul_le_mul_of_nonneg_left hnorm1
        (mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) - 1)) hd_pos.le)
          (sq_nonneg M.trace.re))
      have hL : (2 * ((d : ℝ) - 1) / (d : ℝ) * M.trace.re ^ 2) *
          ((d : ℝ) / (2 * ((d : ℝ) - 1)) * ((M.trace.re)⁻¹ ^ 2 *
            ∑ i, ((M * Bas.op i).trace.re) ^ 2)) =
          ∑ i, ((M * Bas.op i).trace.re) ^ 2 := by
        field_simp [hd_pos.ne', hd1_pos.ne', htr_pos.ne']
      linarith
  -- Compute `Tr(Tᵀ T) = ∑_{k, l} (∑_i Tr(A_k Υ₁^i) Tr(A_l Υ₁^i)) (∑_j Tr(B_k Υ₂^j) Tr(B_l Υ₂^j))`
  -- and bound each term by Cauchy–Schwarz + `hpsd_bloch_bound`!
  have hT_entry : ∀ i j, corrMat B₁ B₂ ρ i j =
      ∑ k : Fin N, (A k * B₁.op i).trace.re * (B k * B₂.op j).trace.re := by
    intro i j
    simp only [corrMat, Matrix.of_apply, hρ_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re]
    have himA := trace_mul_hermitian_im_zero (A k) (B₁.op i) (hA_psd k).isHermitian (B₁.isHermitian i)
    have himB := trace_mul_hermitian_im_zero (B k) (B₂.op j) (hB_psd k).isHermitian (B₂.isHermitian j)
    rw [himA, himB, mul_zero, sub_zero]
  have hsum_tr : ∑ k : Fin N, (A k).trace.re * (B k).trace.re = 1 := by
    have htr1 : ρ.m.trace = 1 := mstate_m_trace ρ
    rw [hρ_eq, Matrix.trace_sum] at htr1
    have hre := congrArg Complex.re htr1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_kronecker, Complex.mul_re]
    have himA : (A k).trace.im = 0 := (Complex.nonneg_iff.mp (hA_psd k).trace_nonneg).2.symm
    have himB : (B k).trace.im = 0 := (Complex.nonneg_iff.mp (hB_psd k).trace_nonneg).2.symm
    rw [himA, himB, mul_zero, sub_zero]
  have hT_bound : (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ≤
      (((d : ℝ) - 1) / (d : ℝ)) ^ 2 := by
    have htr_expand : ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace =
        ∑ k : Fin N, ∑ l : Fin N,
          (∑ i : Fin (d ^ 2 - 1), (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
          (∑ j : Fin (d ^ 2 - 1), (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) := by
      change ∑ j : Fin (d ^ 2 - 1), ∑ i : Fin (d ^ 2 - 1),
          (corrMat B₁ B₂ ρ)ᵀ j i * corrMat B₁ B₂ ρ i j = _
      simp_rw [Matrix.transpose_apply, hT_entry]
      have hLHS : ∑ j : Fin (d ^ 2 - 1), ∑ i : Fin (d ^ 2 - 1),
            (∑ k : Fin N, (A k * B₁.op i).trace.re * (B k * B₂.op j).trace.re) *
            (∑ l : Fin N, (A l * B₁.op i).trace.re * (B l * B₂.op j).trace.re) =
          ∑ j : Fin (d ^ 2 - 1), ∑ i : Fin (d ^ 2 - 1), ∑ k : Fin N, ∑ l : Fin N,
            ((A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
            ((B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hRHS : ∑ k : Fin N, ∑ l : Fin N,
            (∑ i : Fin (d ^ 2 - 1), (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
            (∑ j : Fin (d ^ 2 - 1), (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) =
          ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin (d ^ 2 - 1), ∑ j : Fin (d ^ 2 - 1),
            ((A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
            ((B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hLHS, hRHS]
      -- Swap `(j, i, k, l)` to `(k, l, i, j)`
      trans ∑ j, ∑ k, ∑ l, ∑ i,
          ((A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
          ((B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    have hpair : ∀ k l : Fin N,
        (∑ i, (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
        (∑ j, (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) ≤
        (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 *
          ((A k).trace.re * (B k).trace.re) * ((A l).trace.re * (B l).trace.re) := by
      intro k l
      have hcsA := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d ^ 2 - 1)))
        (fun i => (A k * B₁.op i).trace.re) (fun i => (A l * B₁.op i).trace.re)
      have hcsB := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d ^ 2 - 1)))
        (fun j => (B k * B₂.op j).trace.re) (fun j => (B l * B₂.op j).trace.re)
      have hA_le : |∑ i, (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re| ≤
          (2 * ((d : ℝ) - 1) / (d : ℝ)) * ((A k).trace.re * (A l).trace.re) := by
        have h1 : (∑ i, (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) ^ 2 ≤
            ((2 * ((d : ℝ) - 1) / (d : ℝ)) * ((A k).trace.re * (A l).trace.re)) ^ 2 := by
          have hk := hpsd_bloch_bound B₁ (A k) (hA_psd k)
          have hl := hpsd_bloch_bound B₁ (A l) (hA_psd l)
          have hnn1 : 0 ≤ ∑ i, (A k * B₁.op i).trace.re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hnn2 : 0 ≤ ∑ i, (A l * B₁.op i).trace.re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hmul := mul_le_mul hk hl hnn2 (by positivity)
          calc
            _ ≤ _ := hcsA
            _ ≤ _ := hmul
            _ = _ := by ring
        have hnnR : 0 ≤ (2 * ((d : ℝ) - 1) / (d : ℝ)) * ((A k).trace.re * (A l).trace.re) :=
          mul_nonneg (by positivity) (mul_nonneg (Complex.nonneg_iff.mp (hA_psd k).trace_nonneg).1
            (Complex.nonneg_iff.mp (hA_psd l).trace_nonneg).1)
        exact abs_le_of_sq_le_sq h1 hnnR
      have hB_le : |∑ j, (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re| ≤
          (2 * ((d : ℝ) - 1) / (d : ℝ)) * ((B k).trace.re * (B l).trace.re) := by
        have h1 : (∑ j, (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re) ^ 2 ≤
            ((2 * ((d : ℝ) - 1) / (d : ℝ)) * ((B k).trace.re * (B l).trace.re)) ^ 2 := by
          have hk := hpsd_bloch_bound B₂ (B k) (hB_psd k)
          have hl := hpsd_bloch_bound B₂ (B l) (hB_psd l)
          have hnn2 : 0 ≤ ∑ j, (B l * B₂.op j).trace.re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hmul := mul_le_mul hk hl hnn2 (by positivity)
          calc
            _ ≤ _ := hcsB
            _ ≤ _ := hmul
            _ = _ := by ring
        have hnnR : 0 ≤ (2 * ((d : ℝ) - 1) / (d : ℝ)) * ((B k).trace.re * (B l).trace.re) :=
          mul_nonneg (by positivity) (mul_nonneg (Complex.nonneg_iff.mp (hB_psd k).trace_nonneg).1
            (Complex.nonneg_iff.mp (hB_psd l).trace_nonneg).1)
        exact abs_le_of_sq_le_sq h1 hnnR
      calc
        _ ≤ |(∑ i, (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re) *
              (∑ j, (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re)| := le_abs_self _
        _ = |∑ i, (A k * B₁.op i).trace.re * (A l * B₁.op i).trace.re| *
            |∑ j, (B k * B₂.op j).trace.re * (B l * B₂.op j).trace.re| := abs_mul _ _
        _ ≤ ((2 * ((d : ℝ) - 1) / (d : ℝ)) * ((A k).trace.re * (A l).trace.re)) *
            ((2 * ((d : ℝ) - 1) / (d : ℝ)) * ((B k).trace.re * (B l).trace.re)) :=
          mul_le_mul hA_le hB_le (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (Complex.nonneg_iff.mp (hA_psd k).trace_nonneg).1
              (Complex.nonneg_iff.mp (hA_psd l).trace_nonneg).1))
        _ = _ := by ring
    have hsum_le : ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ≤
        (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 := by
      rw [htr_expand]
      calc
        _ ≤ ∑ k : Fin N, ∑ l : Fin N,
              (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 *
                ((A k).trace.re * (B k).trace.re) * ((A l).trace.re * (B l).trace.re) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpair k l
        _ = (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 *
              (∑ k : Fin N, (A k).trace.re * (B k).trace.re) ^ 2 := by
          rw [sq (∑ k : Fin N, (A k).trace.re * (B k).trace.re), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        _ = (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 := by rw [hsum_tr, one_pow, mul_one]
    linarith [show (1 / 4 : ℝ) * (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 =
        (((d : ℝ) - 1) / (d : ℝ)) ^ 2 by ring]
  -- Combine with Theorem 3 valid first upper bound `geomDiscord ρ ≤ (1/4) Tr(Tᵀ T)`!
  have hTT_herm : ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨σ, hσ⟩ := exists_antitone_perm hTT_herm.eigenvalues
  have hub := (theorem3_valid_bounds hd hd B₁ B₂ ρ σ hTT_herm hσ).2.1
  exact ⟨hT_bound, le_trans hub hT_bound⟩

/-- **Eqs. (86)–(87) (pp. 17–18)**: For every pure product state `ρ = σ₁ ⊗ σ₂` (`Tr(σ₁²) = Tr(σ₂²) = 1`)
on `H_d ⊗ H_d` (`d ≥ 2`), `G(ρ) = ((d - 1)/d) |r₂⟩⟨r₂|` and `geomDiscord ρ = 0`. -/
theorem pure_separable_gMat_and_zero_discord {d : ℕ} (hd : 2 ≤ d)
    (B₁ B₂ : TracelessHermBasis d) (σ₁ σ₂ : MState (Fin d))
    (h1 : (σ₁.m * σ₁.m).trace.re = 1) (h2 : (σ₂.m * σ₂.m).trace.re = 1) :
    have : NeZero d := ⟨by omega⟩
    let ρ : MState (Fin d × Fin d) := prodState σ₁ σ₂
    gMat B₁ B₂ ρ = (((d : ℝ) - 1) / (d : ℝ)) • Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) ∧
    geomDiscord ρ = 0 := by
  have : NeZero d := ⟨by omega⟩
  intro _ ρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hρm : ρ.m = σ₁.m ⊗ₖ σ₂.m := rfl
  have hm1 : ρ.traceRight = σ₁ := by
    apply MState.ext; apply Subtype.ext; ext i₁ i₂
    change ρ.traceRight.m i₁ i₂ = σ₁.m i₁ i₂
    rw [traceRight_m_apply, hρm]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    have htr2 : ∑ j : Fin d, σ₂.m j j = 1 := mstate_m_trace σ₂
    rw [htr2, mul_one]
  have hm2 : ρ.traceLeft = σ₂ := by
    apply MState.ext; apply Subtype.ext; ext j₁ j₂
    change ρ.traceLeft.m j₁ j₂ = σ₂.m j₁ j₂
    rw [traceLeft_m_apply, hρm]
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    have htr1 : ∑ i : Fin d, σ₁.m i i = 1 := mstate_m_trace σ₁
    rw [htr1, one_mul]
  have hr1_norm : ∑ i, blochVec1 B₁ ρ i ^ 2 = 1 := by
    rw [blochVec1, hm1, (blochVec_normSq_eq hd B₁ σ₁).1, h1]
    field_simp [hd_pos.ne', hd1_pos.ne']
  have hT_eq : corrMat B₁ B₂ ρ =
      (2 * ((d : ℝ) - 1) / (d : ℝ)) • Matrix.vecMulVec (blochVec1 B₁ ρ) (blochVec2 B₂ ρ) := by
    ext i j
    simp only [corrMat, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      hρm, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re]
    have him1 := trace_mul_hermitian_im_zero σ₁.m (B₁.op i) (mstate_m_isHermitian σ₁) (B₁.isHermitian i)
    have him2 := trace_mul_hermitian_im_zero σ₂.m (B₂.op j) (mstate_m_isHermitian σ₂) (B₂.isHermitian j)
    rw [him1, him2, mul_zero, sub_zero]
    rw [blochVec1, blochVec2, hm1, hm2, blochVec, blochVec]
    have hsq : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) *
        Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) = (d : ℝ) / (2 * ((d : ℝ) - 1)) :=
      Real.mul_self_sqrt (by positivity)
    calc
      (σ₁.m * B₁.op i).trace.re * (σ₂.m * B₂.op j).trace.re
        = (2 * ((d : ℝ) - 1) / (d : ℝ)) * ((d : ℝ) / (2 * ((d : ℝ) - 1))) *
            ((σ₁.m * B₁.op i).trace.re * (σ₂.m * B₂.op j).trace.re) := by
              field_simp [hd_pos.ne', hd1_pos.ne']
      _ = _ := by
            conv_lhs => rw [← hsq]
            ring
  have hG : gMat B₁ B₂ ρ =
      (((d : ℝ) - 1) / (d : ℝ)) • Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) := by
    ext a b
    simp only [gMat, hT_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsum : ∑ i : Fin (d ^ 2 - 1),
        (2 * ((d : ℝ) - 1) / (d : ℝ) * (blochVec1 B₁ ρ i * blochVec2 B₂ ρ a)) *
        (2 * ((d : ℝ) - 1) / (d : ℝ) * (blochVec1 B₁ ρ i * blochVec2 B₂ ρ b)) =
        (2 * ((d : ℝ) - 1) / (d : ℝ)) ^ 2 * (∑ i, blochVec1 B₁ ρ i ^ 2) *
          (blochVec2 B₂ ρ a * blochVec2 B₂ ρ b) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hr1_norm]
    field_simp [hd_pos.ne']; ring
  have hD0 : geomDiscord ρ = 0 := by
    apply le_antisymm _ (geomDiscord_nonneg ρ)
    have hle := (repair_s001_theorem2_stronger_purity_bound hd hd B₂ ρ).1
    rw [hm2, h2] at hle
    linarith
  exact ⟨hG, hD0⟩

/-! ## Section 4: Gell-Mann basis (`d = 3`) & Formal Refutations of Errata `e001`–`e004` -/

local instance : NeZero (3 ^ 2 - 1) := ⟨by decide⟩

/-- Standard Gell-Mann operator basis `λ₁, ..., λ₈` on `ℂ³` (`Tr(λ_i λ_j) = 2 δ_{ij}`). -/
def gellMannBasis : TracelessHermBasis 3 where
  op
    | ⟨0, _⟩ => ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    | ⟨1, _⟩ => ![![0, -Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]]
    | ⟨2, _⟩ => ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]
    | ⟨3, _⟩ => ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]
    | ⟨4, _⟩ => ![![0, 0, -Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
    | ⟨5, _⟩ => ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    | ⟨6, _⟩ => ![![0, 0, 0], ![0, 0, -Complex.I], ![0, Complex.I, 0]]
    | ⟨7, _⟩ => ![![((1 / Real.sqrt 3 : ℝ) : ℂ), 0, 0],
                  ![0, ((1 / Real.sqrt 3 : ℝ) : ℂ), 0],
                  ![0, 0, ((-2 / Real.sqrt 3 : ℝ) : ℂ)]]
  isHermitian j := by
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  trace_zero j := by
    have hne : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases j <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    field_simp [hne]; ring
  ortho i j := by
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs3C : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by exact_mod_cast hs3
    have hinv3 : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
      rw [← mul_inv, hs3C]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | (norm_num; done)
      | (rw [show (-2 / (Real.sqrt 3 : ℂ)) = -2 * (Real.sqrt 3 : ℂ)⁻¹ from div_eq_mul_inv _ _]
         calc
           _ = (6 : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) := by ring
           _ = (6 : ℂ) * (3 : ℂ)⁻¹ := by rw [hinv3]
           _ = 2 := by norm_num)

lemma gellMann_op_zero : gellMannBasis.op 0 = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] := rfl

lemma gellMann_op_one :
    gellMannBasis.op 1 = ![![0, -Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]] := rfl

/-- Pure Bell-embedded two-qutrit state `|ψ⟩ = (1/√2)(|00⟩ + |11⟩) ∈ ℂ³ ⊗ ℂ³`. -/
def qutritBellVec : Fin 3 × Fin 3 → ℂ :=
  fun p => if p = (0, 0) ∨ p = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

lemma qutritBellVec_norm : ∑ p : Fin 3 × Fin 3, ‖qutritBellVec p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, qutritBellVec, Fin.isValue, Prod.mk.injEq, Fin.reduceEq,
    and_self, and_false, or_self, or_true, or_false, ↓reduceIte, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Pure Bell-embedded two-qutrit state `ρ_Bell = |ψ⟩⟨ψ| ∈ MState (Fin 3 × Fin 3)`. -/
def qutritBellState : MState (Fin 3 × Fin 3) :=
  pureState qutritBellVec qutritBellVec_norm

/-- Exact Bloch vectors, correlation Gram matrix `Tᵀ T`, and `G` matrix of `qutritBellState`
in the standard Gell-Mann basis `gellMannBasis`:
- `‖r₁‖² = ‖r₂‖² = 1/4`,
- `Tᵀ T = diag(1, 1, 1, 0, 0, 0, 0, 1/9)`,
- `G(ρ_Bell) = diag(1/4, 1/4, 1/4, 0, 0, 0, 0, 1/12)`,
- `geomDiscord qutritBellState = 1/2`. -/
lemma qutritBellState_spectra :
    geomDiscord qutritBellState = 1 / 2 ∧
    (∑ i, blochVec1 gellMannBasis qutritBellState i ^ 2) = 1 / 4 ∧
    (∑ j, blochVec2 gellMannBasis qutritBellState j ^ 2) = 1 / 4 ∧
    ((corrMat gellMannBasis gellMannBasis qutritBellState)ᵀ *
      corrMat gellMannBasis gellMannBasis qutritBellState) =
      Matrix.diagonal ![1, 1, 1, 0, 0, 0, 0, (1 / 9 : ℝ)] ∧
    gMat gellMannBasis gellMannBasis qutritBellState =
      Matrix.diagonal ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 0, 0, 0, 0, 1 / 12] := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hs2
  have hne2C : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  -- Reduced state `ρ₂ = diag(1/2, 1/2, 0)`
  have hm2 : qutritBellState.traceLeft.m =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 0] := by
    ext j₁ j₂
    rw [traceLeft_m_apply]
    change ∑ i : Fin 3, qutritBellVec (i, j₁) * star (qutritBellVec (i, j₂)) = _
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [qutritBellVec] <;>
      (field_simp [hne2C]; rw [sq, hs2C])
  have hm1 : qutritBellState.traceRight.m =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), 0] := by
    ext i₁ i₂
    rw [traceRight_m_apply]
    change ∑ j : Fin 3, qutritBellVec (i₁, j) * star (qutritBellVec (i₂, j)) = _
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [qutritBellVec] <;>
      (field_simp [hne2C]; rw [sq, hs2C])
  have hD : geomDiscord qutritBellState = 1 / 2 := by
    have hc := (corollary1_pure_exact_discord qutritBellVec qutritBellVec_norm).1
    change geomDiscord qutritBellState =
      1 - (qutritBellState.traceLeft.m * qutritBellState.traceLeft.m).trace.re at hc
    rw [hc, hm2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_three]; norm_num
  have hcoeff3 : Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) = Real.sqrt 3 / 2 := by
    have : (3 : ℝ) / (2 * ((3 : ℝ) - 1)) = 3 / 4 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr2_vec : blochVec2 gellMannBasis qutritBellState =
      ![0, 0, 0, 0, 0, 0, 0, (1 / 2 : ℝ)] := by
    ext j
    unfold blochVec2 blochVec
    rw [hm2]
    change Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) * _ = _
    rw [hcoeff3]
    fin_cases j <;>
      simp [gellMannBasis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hne3]; nlinarith [hs3]
  have hr1_vec : blochVec1 gellMannBasis qutritBellState =
      ![0, 0, 0, 0, 0, 0, 0, (1 / 2 : ℝ)] := by
    ext i
    unfold blochVec1 blochVec
    rw [hm1]
    change Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) * _ = _
    rw [hcoeff3]
    fin_cases i <;>
      simp [gellMannBasis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hne3]; nlinarith [hs3]
  have hr1_sq : ∑ i, blochVec1 gellMannBasis qutritBellState i ^ 2 = 1 / 4 := by
    rw [hr1_vec]; simp [Fin.sum_univ_eight]; norm_num
  have hr2_sq : ∑ j, blochVec2 gellMannBasis qutritBellState j ^ 2 = 1 / 4 := by
    rw [hr2_vec]; simp [Fin.sum_univ_eight]; norm_num
  -- Evaluate `corrMat`: `T_{ij} = ⟨ψ|λ_i ⊗ λ_j|ψ⟩ = (1/2)[(λ_i)_{00}(λ_j)_{00} + (λ_i)_{01}(λ_j)_{01} + (λ_i)_{10}(λ_j)_{10} + (λ_i)_{11}(λ_j)_{11}]`!
  have hT_form : ∀ i j : Fin 8,
      corrMat gellMannBasis gellMannBasis qutritBellState i j =
        (1 / 2 : ℝ) *
          ((gellMannBasis.op i 0 0 * gellMannBasis.op j 0 0 +
            gellMannBasis.op i 0 1 * gellMannBasis.op j 0 1 +
            gellMannBasis.op i 1 0 * gellMannBasis.op j 1 0 +
            gellMannBasis.op i 1 1 * gellMannBasis.op j 1 1).re) := by
    intro i j
    unfold corrMat
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply]
    change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (qutritBellVec (a, b) * star (qutritBellVec (c, d))) *
          (gellMannBasis.op i c a * gellMannBasis.op j d b)).re = _
    simp only [Fin.sum_univ_three, qutritBellVec, Fin.isValue, Prod.mk.injEq, Fin.reduceEq,
      and_false, and_true, or_self, or_false, false_or, ↓reduceIte,
      zero_mul, mul_zero, star_zero, add_zero, zero_add]
    have hfac : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; field_simp; nlinarith [hs2]
    have hcomb : (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (gellMannBasis.op i 0 0 * gellMannBasis.op j 0 0) +
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (gellMannBasis.op i 1 0 * gellMannBasis.op j 1 0) +
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (gellMannBasis.op i 0 1 * gellMannBasis.op j 0 1) +
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (gellMannBasis.op i 1 1 * gellMannBasis.op j 1 1)) =
        ((1 / 2 : ℝ) : ℂ) * (gellMannBasis.op i 0 0 * gellMannBasis.op j 0 0 +
          gellMannBasis.op i 0 1 * gellMannBasis.op j 0 1 +
          gellMannBasis.op i 1 0 * gellMannBasis.op j 1 0 +
          gellMannBasis.op i 1 1 * gellMannBasis.op j 1 1) := by
      rw [hfac]; ring
    rw [hcomb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hT_eq : corrMat gellMannBasis gellMannBasis qutritBellState =
      Matrix.diagonal ![1, -1, 1, 0, 0, 0, 0, (1 / 3 : ℝ)] := by
    ext i j
    rw [hT_form]
    fin_cases i <;> fin_cases j <;>
      simp [gellMannBasis] <;>
      first
      | (norm_num; done)
      | (rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = (Real.sqrt 3 * Real.sqrt 3) / 9 by ring,
           hs3]; norm_num)
  have hTT : (corrMat gellMannBasis gellMannBasis qutritBellState)ᵀ *
      corrMat gellMannBasis gellMannBasis qutritBellState =
      Matrix.diagonal ![1, 1, 1, 0, 0, 0, 0, (1 / 9 : ℝ)] := by
    rw [hT_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hG : gMat gellMannBasis gellMannBasis qutritBellState =
      Matrix.diagonal ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 0, 0, 0, 0, 1 / 12] := by
    rw [gMat, hr2_vec, hTT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply]
    norm_num
  exact ⟨hD, hr1_sq, hr2_sq, hTT, hG⟩

/-- Helper: eigenvalues of a real diagonal matrix `Matrix.diagonal d` are a permutation of `d`,
so the sorted eigenvalues coincide pointwise with the sorted values of `d`. -/
lemma sorted_eigs_of_diagonal {n : ℕ} (d : Fin n → ℝ)
    (hH : (Matrix.diagonal d).IsHermitian)
    (σ τ : Fin n ≃ Fin n)
    (hσ : Antitone (fun i => hH.eigenvalues (σ i)))
    (hτ : Antitone (fun i => d (τ i))) :
    ∀ i : Fin n, hH.eigenvalues (σ i) = d (τ i) := by
  have hchar : (Matrix.diagonal d).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hH.eigenvalues i)) := by
    have hspec := isHermitian_spectral_mul hH
    have hU' : hH.eigenvectorUnitary.1ᴴ * hH.eigenvectorUnitary.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hsim : (Matrix.diagonal d).charpoly =
        (Matrix.diagonal hH.eigenvalues).charpoly := by
      have hspecR : Matrix.diagonal d =
          hH.eigenvectorUnitary.1 * Matrix.diagonal hH.eigenvalues * hH.eigenvectorUnitary.1ᴴ := by
        simpa [RCLike.ofReal_real_eq_id, id_eq] using hspec
      calc
        (Matrix.diagonal d).charpoly
          = (hH.eigenvectorUnitary.1 * Matrix.diagonal hH.eigenvalues *
              hH.eigenvectorUnitary.1ᴴ).charpoly := congrArg Matrix.charpoly hspecR
        _ = (Matrix.diagonal hH.eigenvalues).charpoly := by
              rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [hsim, Matrix.charpoly_diagonal]
  have hprod_eq : (∏ i : Fin n, (Polynomial.X - Polynomial.C (hH.eigenvalues (σ i)))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d (τ i))) := by
    rw [Equiv.prod_comp σ (fun k => Polynomial.X - Polynomial.C (hH.eigenvalues k)),
      Equiv.prod_comp τ (fun k => Polynomial.X - Polynomial.C (d k)), ← hchar,
      Matrix.charpoly_diagonal]
  have hroots : Multiset.map (fun i => hH.eigenvalues (σ i)) Finset.univ.val =
      Multiset.map (fun i => d (τ i)) Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hprod_eq
    have hne : ∀ (f : Fin n → ℝ),
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots =
          Multiset.map f Finset.univ.val := by
      intro f
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C]
      change (Finset.univ.val.map fun i => ({f i} : Multiset ℝ)).sum = _
      induction (Finset.univ.val : Multiset (Fin n)) using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [hne, hne] at h1
    exact h1
  -- Two antitone functions on `Fin n` with equal value multisets are equal via upper-level counts!
  have hle_of : ∀ (f g : Fin n → ℝ), Antitone f → Antitone g →
      Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val →
      ∀ i : Fin n, g i ≤ f i := by
    intro f g hf hg hm i
    by_contra hlt
    push Not at hlt
    have hcount : (Finset.univ.filter (fun k : Fin n => f i < f k)).card =
        (Finset.univ.filter (fun k : Fin n => f i < g k)).card := by
      have h1 := congrArg (Multiset.countP (fun x : ℝ => decide (f i < x))) hm
      simp only [Multiset.countP_map] at h1
      simpa only [Finset.card, Finset.filter_val, Multiset.countP_eq_card_filter,
        decide_eq_true_eq] using h1
    have hsub1 : Finset.univ.filter (fun k : Fin n => f i < f k) ⊆
        Finset.univ.filter (fun k : Fin n => k < i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact not_lt.mpr (hf (not_lt.mp hge)) hk
    have hsub2 : Finset.univ.filter (fun k : Fin n => k ≤ i) ⊆
        Finset.univ.filter (fun k : Fin n => f i < g k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hlt (hg hk)
    have hstrict : Finset.univ.filter (fun k : Fin n => k < i) ⊂
        Finset.univ.filter (fun k : Fin n => k ≤ i) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp, by simp⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact le_of_lt hk
    have hlt_card : (Finset.univ.filter (fun k : Fin n => f i < f k)).card <
        (Finset.univ.filter (fun k : Fin n => f i < g k)).card :=
      lt_of_le_of_lt (Finset.card_le_card hsub1)
        (lt_of_lt_of_le (Finset.card_lt_card hstrict) (Finset.card_le_card hsub2))
    omega
  intro i
  exact le_antisymm
    (hle_of (fun k => d (τ k)) (fun k => hH.eigenvalues (σ k)) hτ hσ hroots.symm i)
    (hle_of (fun k => hH.eigenvalues (σ k)) (fun k => d (τ k)) hσ hτ hroots i)

/-- Wrapper for `sorted_eigs_of_diagonal` when `M = Matrix.diagonal d`. -/
lemma sorted_eigs_eq_of_eq_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hM : M.IsHermitian) (heq : M = Matrix.diagonal d)
    (σ τ : Fin n ≃ Fin n)
    (hσ : Antitone (fun i => hM.eigenvalues (σ i)))
    (hτ : Antitone (fun i => d (τ i))) :
    ∀ i : Fin n, hM.eigenvalues (σ i) = d (τ i) := by
  subst heq
  exact sorted_eigs_of_diagonal d hM σ τ hσ hτ

/-- **Confirmed Erratum `e001` (Part A — Pure 2-qutrit counterexample to Theorem 1 Eq. (46))**:
On the pure state `|ψ⟩ = (1/√2)(|00⟩ + |11⟩) ∈ ℂ³ ⊗ ℂ³`, TRUE geometric discord is
`geomDiscord qutritBellState = 1/2` (also given by Corollary 1!), whereas Theorem 1 Eq. (46)
predicts `∑_{n=2}^7 η_n = 1/4 + 1/12 = 1/3 < 1/2` (strictly false!). -/
theorem erratum_e001_theorem1_pure_counterexample
    (σ : Fin 8 ≃ Fin 8)
    (hσ : Antitone (fun i => (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i))) :
    geomDiscord qutritBellState = 1 / 2 ∧
    (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i) else 0) = 1 / 3 ∧
    (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i) else 0) <
      geomDiscord qutritBellState := by
  obtain ⟨hD, _, _, _, hG⟩ := qutritBellState_spectra
  let d : Fin 8 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 0, 0, 0, 0, 1 / 12]
  let τ : Fin 8 ≃ Fin 8 := Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩
  have hτ : Antitone (fun i => d (τ i)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [d, τ, Equiv.swap_apply_def] <;> norm_num
  have heig : ∀ i : Fin 8,
      (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i) = d (τ i) :=
    sorted_eigs_eq_of_eq_diagonal (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState)
      hG σ τ hσ hτ
  have hsum : (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i) else 0) = 1 / 3 := by
    simp_rw [heig]
    simp [Fin.sum_univ_eight, d, τ, Equiv.swap_apply_def]
    norm_num
  exact ⟨hD, hsum, by linarith⟩

/-- Key universal qutrit upper bound on `(Π_U)_{00} + (Π_U)_{11}`:
For EVERY unitary `U ∈ U(3)`, `(Π_{Ω(U)})_{00} + (Π_{Ω(U)})_{11} = 2 ∑_k |U_{0k}|² |U_{1k}|² ≤ 1`,
with equality achieved at `U₀ = (1/√2)[[1, 1, 0], [1, -1, 0], [0, 0, √2]]`! -/
lemma gellMann_proj_00_add_11_le_one (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    blochSimplexProj gellMannBasis U 0 0 + blochSimplexProj gellMannBasis U 1 1 ≤ 1 := by
  have h01 : ∀ k : Fin 3,
      basisBlochVec gellMannBasis U k 0 ^ 2 + basisBlochVec gellMannBasis U k 1 ^ 2 =
        3 * (‖U.1 0 k‖ ^ 2 * ‖U.1 1 k‖ ^ 2) := by
    intro k
    have hsq : Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) ^ 2 = 3 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have htr0 : ((unitaryColState U k).m * gellMannBasis.op 0).trace.re =
        2 * (U.1 0 k * star (U.1 1 k)).re := by
      change (vecProj (unitaryCol U k) * gellMannBasis.op 0).trace.re = _
      rw [gellMann_op_zero]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply,
        unitaryCol, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      simp; ring
    have htr1 : ((unitaryColState U k).m * gellMannBasis.op 1).trace.re =
        -2 * (U.1 0 k * star (U.1 1 k)).im := by
      change (vecProj (unitaryCol U k) * gellMannBasis.op 1).trace.re = _
      rw [gellMann_op_one]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply,
        unitaryCol, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      simp; ring
    have hnormSq : (U.1 0 k * star (U.1 1 k)).re ^ 2 + (U.1 0 k * star (U.1 1 k)).im ^ 2 =
        ‖U.1 0 k‖ ^ 2 * ‖U.1 1 k‖ ^ 2 := by
      have h1 : Complex.normSq (U.1 0 k * star (U.1 1 k)) =
          (U.1 0 k * star (U.1 1 k)).re ^ 2 + (U.1 0 k * star (U.1 1 k)).im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [← h1, Complex.normSq_eq_norm_sq, norm_mul, norm_star, mul_pow]
    simp only [basisBlochVec, blochVec, mul_pow, Nat.cast_ofNat]
    rw [show Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) ^ 2 = 3 / 4 from hsq, htr0, htr1]
    nlinarith [hnormSq]
  have hsum_eq : blochSimplexProj gellMannBasis U 0 0 + blochSimplexProj gellMannBasis U 1 1 =
      2 * ∑ k : Fin 3, ‖U.1 0 k‖ ^ 2 * ‖U.1 1 k‖ ^ 2 := by
    simp only [blochSimplexProj, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib, ← sq, h01, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  -- Let `a_k = ‖U 0 k‖²`, `b_k = ‖U 1 k‖²`. Rows 0 & 1 of unitary `U` satisfy `∑ a_k = 1`, `∑ b_k = 1`,
  -- and each column `k` has `a_k + b_k ≤ 1`, so `4 ∑ a_k b_k ≤ ∑ (a_k + b_k)² ≤ ∑ (a_k + b_k) = 2`!
  have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU2 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hrow : ∀ r : Fin 3, ∑ k : Fin 3, ‖U.1 r k‖ ^ 2 = 1 := by
    intro r
    have hr := congrFun (congrFun hU1 r) r
    have hre := congrArg Complex.re hr
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hcol : ∀ k : Fin 3, ‖U.1 0 k‖ ^ 2 + ‖U.1 1 k‖ ^ 2 ≤ 1 := by
    intro k
    have hk := congrFun (congrFun hU2 k) k
    have hre := congrArg Complex.re hk
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Fin.sum_univ_three, Complex.add_re] at hre
    have hterm : ∀ r : Fin 3, (star (U.1 r k) * U.1 r k).re = ‖U.1 r k‖ ^ 2 := fun r => by
      simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hre2 : ‖U.1 0 k‖ ^ 2 + ‖U.1 1 k‖ ^ 2 + ‖U.1 2 k‖ ^ 2 = 1 := by
      rw [← hterm 0, ← hterm 1, ← hterm 2]; exact hre
    nlinarith [sq_nonneg ‖U.1 2 k‖]
  have h4le : 4 * ∑ k : Fin 3, ‖U.1 0 k‖ ^ 2 * ‖U.1 1 k‖ ^ 2 ≤
      ∑ k : Fin 3, (‖U.1 0 k‖ ^ 2 + ‖U.1 1 k‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := hcol k
    have hnn : 0 ≤ ‖U.1 0 k‖ ^ 2 + ‖U.1 1 k‖ ^ 2 := by positivity
    nlinarith [sq_nonneg (‖U.1 0 k‖ ^ 2 - ‖U.1 1 k‖ ^ 2)]
  have hsum2 : ∑ k : Fin 3, (‖U.1 0 k‖ ^ 2 + ‖U.1 1 k‖ ^ 2) = 2 := by
    rw [Finset.sum_add_distrib, hrow 0, hrow 1]; norm_num
  linarith

/-- Explicit qutrit unitary `U₀ = (1/√2)[[1, 1, 0], [1, -1, 0], [0, 0, √2]]` achieving equality
`(Π_{Ω(U₀)})_{00} + (Π_{Ω(U₀)})_{11} = 1`. -/
def qutritWitnessUnitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨![![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), 0],
     ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((-1 / Real.sqrt 2 : ℝ) : ℂ), 0],
     ![0, 0, 1]], by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hs2
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, hs2C]
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    · ring_nf; rw [hinv2]; norm_num
    · ring
    · ring
    · ring_nf; rw [hinv2]; norm_num⟩

lemma gellMann_proj_00_add_11_witness :
    blochSimplexProj gellMannBasis qutritWitnessUnitary 0 0 +
      blochSimplexProj gellMannBasis qutritWitnessUnitary 1 1 = 1 := by
  have h01 : ∀ k : Fin 3,
      basisBlochVec gellMannBasis qutritWitnessUnitary k 0 ^ 2 +
        basisBlochVec gellMannBasis qutritWitnessUnitary k 1 ^ 2 =
        3 * (‖qutritWitnessUnitary.1 0 k‖ ^ 2 * ‖qutritWitnessUnitary.1 1 k‖ ^ 2) := by
    intro k
    have hsq : Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) ^ 2 = 3 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have htr0 : ((unitaryColState qutritWitnessUnitary k).m * gellMannBasis.op 0).trace.re =
        2 * (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).re := by
      change (vecProj (unitaryCol qutritWitnessUnitary k) * gellMannBasis.op 0).trace.re = _
      rw [gellMann_op_zero]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply,
        unitaryCol, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      simp; ring
    have htr1 : ((unitaryColState qutritWitnessUnitary k).m * gellMannBasis.op 1).trace.re =
        -2 * (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).im := by
      change (vecProj (unitaryCol qutritWitnessUnitary k) * gellMannBasis.op 1).trace.re = _
      rw [gellMann_op_one]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply,
        unitaryCol, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      simp; ring
    have hnormSq : (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).re ^ 2 +
        (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).im ^ 2 =
        ‖qutritWitnessUnitary.1 0 k‖ ^ 2 * ‖qutritWitnessUnitary.1 1 k‖ ^ 2 := by
      have h1 : Complex.normSq (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)) =
          (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).re ^ 2 +
          (qutritWitnessUnitary.1 0 k * star (qutritWitnessUnitary.1 1 k)).im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [← h1, Complex.normSq_eq_norm_sq, norm_mul, norm_star, mul_pow]
    simp only [basisBlochVec, blochVec, mul_pow, Nat.cast_ofNat]
    rw [show Real.sqrt ((3 : ℝ) / (2 * ((3 : ℝ) - 1))) ^ 2 = 3 / 4 from hsq, htr0, htr1]
    nlinarith [hnormSq]
  have hsum_eq : blochSimplexProj gellMannBasis qutritWitnessUnitary 0 0 +
      blochSimplexProj gellMannBasis qutritWitnessUnitary 1 1 =
      2 * ∑ k : Fin 3, ‖qutritWitnessUnitary.1 0 k‖ ^ 2 * ‖qutritWitnessUnitary.1 1 k‖ ^ 2 := by
    simp only [blochSimplexProj, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib, ← sq, h01, ← Finset.mul_sum]
    ring
  rw [hsum_eq, Fin.sum_univ_three]
  simp only [qutritWitnessUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.norm_real, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, add_zero, Real.norm_eq_abs, sq_abs, div_pow, one_pow, neg_div, neg_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Confirmed Erratum `e002` (Appendix A, Proposition 4 Eq. (A4), p. 20)**:
For `d = 3`, the PSD symmetric operator `A = diag(1, 1, 0, 0, 0, 0, 0, 0)` on `ℝ⁸` has
top two eigenvalues `ζ₁ = ζ₂ = 1` (sum `ζ₁ + ζ₂ = 2`), whereas the true maximum over
all orthonormal-basis simplex projections `Π_{Ω(U)}` (`U ∈ U(3)`) is
`⨆ U ∈ U(3), Tr(A Π_{Ω(U)}) = 1 < 2`, refuting Proposition 4 Eq. (A4). -/
theorem erratum_e002_prop4_refuted
    (σ : Fin 8 ≃ Fin 8)
    (hA_herm : (Matrix.diagonal ![(1 : ℝ), 1, 0, 0, 0, 0, 0, 0]).IsHermitian)
    (hσ : Antitone (fun i => hA_herm.eigenvalues (σ i))) :
    let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal ![(1 : ℝ), 1, 0, 0, 0, 0, 0, 0]
    A.PosSemidef ∧
    (⨆ U : Matrix.unitaryGroup (Fin 3) ℂ, (A * blochSimplexProj gellMannBasis U).trace) = 1 ∧
    hA_herm.eigenvalues (σ 0) + hA_herm.eigenvalues (σ 1) = 2 ∧
    (⨆ U : Matrix.unitaryGroup (Fin 3) ℂ, (A * blochSimplexProj gellMannBasis U).trace) ≠
      hA_herm.eigenvalues (σ 0) + hA_herm.eigenvalues (σ 1) := by
  intro A
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have htrA : ∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
      (A * blochSimplexProj gellMannBasis U).trace =
        blochSimplexProj gellMannBasis U 0 0 + blochSimplexProj gellMannBasis U 1 1 := by
    intro U
    simp only [A, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Fin.sum_univ_eight]
    norm_num
  have hsup1 : (⨆ U : Matrix.unitaryGroup (Fin 3) ℂ, (A * blochSimplexProj gellMannBasis U).trace) = 1 := by
    simp_rw [htrA]
    apply le_antisymm
    · exact ciSup_le gellMann_proj_00_add_11_le_one
    · rw [← gellMann_proj_00_add_11_witness]
      exact le_ciSup
        (f := fun U : Matrix.unitaryGroup (Fin 3) ℂ =>
          blochSimplexProj gellMannBasis U 0 0 + blochSimplexProj gellMannBasis U 1 1)
        ⟨1, by rintro _ ⟨U, rfl⟩; exact gellMann_proj_00_add_11_le_one U⟩ qutritWitnessUnitary
  have heigs : ∀ i : Fin 8, hA_herm.eigenvalues (σ i) = ![(1 : ℝ), 1, 0, 0, 0, 0, 0, 0] i := by
    have hid : Antitone (fun i : Fin 8 => ![(1 : ℝ), 1, 0, 0, 0, 0, 0, 0] (Equiv.refl (Fin 8) i)) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    exact sorted_eigs_of_diagonal ![(1 : ℝ), 1, 0, 0, 0, 0, 0, 0] hA_herm σ (Equiv.refl _) hσ hid
  have hzeta : hA_herm.eigenvalues (σ 0) + hA_herm.eigenvalues (σ 1) = 2 := by
    rw [heigs 0, heigs 1]; norm_num
  exact ⟨hA_psd, hsup1, hzeta, by linarith⟩

/-- Mixed two-qutrit counterexample matrix `ρ_mix = (1/9) I₉ + (1/18)(λ₁ ⊗ λ₁ + λ₂ ⊗ λ₂)`. -/
def qutritMixedMat : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((1 / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) +
  ((1 / 18 : ℝ) : ℂ) • (gellMannBasis.op 0 ⊗ₖ gellMannBasis.op 0) +
  ((1 / 18 : ℝ) : ℂ) • (gellMannBasis.op 1 ⊗ₖ gellMannBasis.op 1)

lemma qutritMixedMat_isHermitian : qutritMixedMat.IsHermitian := by
  have hkronH : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian → (M ⊗ₖ M).IsHermitian := by
    intro M hM
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have h1 := congrFun (congrFun hM.eq a₁) a₂
    have h2 := congrFun (congrFun hM.eq b₁) b₂
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2, mul_comm]
  unfold qutritMixedMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (hkronH _ (gellMannBasis.isHermitian 0)).eq,
    (hkronH _ (gellMannBasis.isHermitian 1)).eq]
  simp

lemma qutritMixedMat_posSemidef : qutritMixedMat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨qutritMixedMat_isHermitian, fun x => ?_⟩
  -- Explicit quadratic form:
  -- `xᴴ ρ_mix x = (1/9) ∑_{(i,j) ∉ {(0,1),(1,0)}} |x_{ij}|² + (1/9) |x_{01} + x_{10}|² ≥ 0`!
  have hq : star x ⬝ᵥ qutritMixedMat.mulVec x =
      ((1 / 9 : ℝ) : ℂ) * (
        ((‖x (0, 0)‖ ^ 2 + ‖x (0, 2)‖ ^ 2 + ‖x (1, 1)‖ ^ 2 + ‖x (1, 2)‖ ^ 2 +
          ‖x (2, 0)‖ ^ 2 + ‖x (2, 1)‖ ^ 2 + ‖x (2, 2)‖ ^ 2 +
          ‖x (0, 1) + x (1, 0)‖ ^ 2 : ℝ) : ℂ)) := by
    have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [Complex.ofReal_add, hns, star_add]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
      qutritMixedMat, gellMann_op_zero, gellMann_op_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Pi.star_apply]
    simp only [Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, and_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hq, ← Complex.ofReal_mul, Complex.nonneg_iff]
  exact ⟨mul_nonneg (by norm_num) (by positivity), rfl⟩

/-- Mixed two-qutrit counterexample state `ρ_mix ∈ MState (Fin 3 × Fin 3)`. -/
def qutritMixedCounterexample : MState (Fin 3 × Fin 3) where
  M := ⟨qutritMixedMat, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact qutritMixedMat_isHermitian⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact qutritMixedMat_posSemidef
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change qutritMixedMat.trace.re = 1
    simp only [qutritMixedMat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, Matrix.trace_kronecker, gellMannBasis.trace_zero, Fintype.card_prod,
      Fintype.card_fin]
    norm_num

/-- **Confirmed Erratum `e001` (Part B — Mixed 2-qutrit counterexample to Theorem 1 Eq. (46))**:
On the mixed state `ρ_mix = (1/9) I₉ + (1/18)(λ₁ ⊗ λ₁ + λ₂ ⊗ λ₂)` (`r₁ = r₂ = 0`),
`G(ρ_mix) = diag(1/81, 1/81, 0, 0, 0, 0, 0, 0)` has rank 2, so Theorem 1 Eq. (46) predicts
`∑_{n=2}^7 η_n = 0` (falsely classifying `ρ_mix` as zero-discord!), whereas the TRUE geometric
discord is `geomDiscord qutritMixedCounterexample = 1/81 > 0`! -/
theorem erratum_e001_theorem1_mixed_counterexample
    (σ : Fin 8 ≃ Fin 8)
    (hσ : Antitone (fun i =>
      (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample).eigenvalues (σ i))) :
    gMat gellMannBasis gellMannBasis qutritMixedCounterexample =
      Matrix.diagonal ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0] ∧
    geomDiscord qutritMixedCounterexample = 1 / 81 ∧
    (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample).eigenvalues (σ i) else 0) = 0 ∧
    (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample).eigenvalues (σ i) else 0) <
      geomDiscord qutritMixedCounterexample := by
  have hr2_0 : blochVec2 gellMannBasis qutritMixedCounterexample = 0 := by
    ext j
    rw [blochVec2_eq_trace_kron]
    have htr0 : (qutritMixedMat * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ gellMannBasis.op j)).trace = 0 := by
      simp only [qutritMixedMat, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, gellMannBasis.trace_zero,
        mul_zero, zero_mul, add_zero]
    change Real.sqrt _ * (qutritMixedMat * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ gellMannBasis.op j)).trace.re = 0
    rw [htr0, Complex.zero_re, mul_zero]
  have hT_eq : corrMat gellMannBasis gellMannBasis qutritMixedCounterexample =
      Matrix.diagonal ![(2 / 9 : ℝ), 2 / 9, 0, 0, 0, 0, 0, 0] := by
    ext i j
    simp only [corrMat, Matrix.of_apply]
    change (qutritMixedMat * (gellMannBasis.op i ⊗ₖ gellMannBasis.op j)).trace.re = _
    simp only [qutritMixedMat, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      gellMannBasis.trace_zero, gellMannBasis.ortho, mul_zero, zero_add]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hG : gMat gellMannBasis gellMannBasis qutritMixedCounterexample =
      Matrix.diagonal ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0] := by
    rw [gMat, hr2_0, hT_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply] <;>
      norm_num
  have hD : geomDiscord qutritMixedCounterexample = 1 / 81 := by
    rw [proposition2_exact_variational (by omega : 2 ≤ 3) (by omega : 2 ≤ 3)
      gellMannBasis gellMannBasis qutritMixedCounterexample, hG]
    have htrG : (Matrix.diagonal ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0]).trace = 2 / 81 := by
      simp [Matrix.trace_diagonal, Fin.sum_univ_eight]; norm_num
    have htr_U : ∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
        (Matrix.diagonal ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0] *
          blochSimplexProj gellMannBasis U).trace =
        (1 / 81 : ℝ) * (blochSimplexProj gellMannBasis U 0 0 +
          blochSimplexProj gellMannBasis U 1 1) := by
      intro U
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Fin.sum_univ_eight]
      norm_num; ring
    have hsup : (⨆ U : Matrix.unitaryGroup (Fin 3) ℂ,
        (Matrix.diagonal ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0] *
          blochSimplexProj gellMannBasis U).trace) = 1 / 81 := by
      simp_rw [htr_U]
      apply le_antisymm
      · refine ciSup_le fun U => ?_
        have := gellMann_proj_00_add_11_le_one U
        linarith
      · have hw := gellMann_proj_00_add_11_witness
        have hle := le_ciSup
          (f := fun U : Matrix.unitaryGroup (Fin 3) ℂ =>
            (1 / 81 : ℝ) * (blochSimplexProj gellMannBasis U 0 0 +
              blochSimplexProj gellMannBasis U 1 1))
          ⟨1 / 81, by rintro _ ⟨U, rfl⟩; linarith [gellMann_proj_00_add_11_le_one U]⟩
          qutritWitnessUnitary
        linarith
    linarith
  have hsum0 : (∑ i : Fin 8, if 2 ≤ i.1 then
      (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample).eigenvalues (σ i) else 0) = 0 := by
    let d : Fin 8 → ℝ := ![(1 / 81 : ℝ), 1 / 81, 0, 0, 0, 0, 0, 0]
    have hid : Antitone (fun i : Fin 8 => d (Equiv.refl (Fin 8) i)) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [d]
    have heig : ∀ i : Fin 8,
        (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample).eigenvalues (σ i) = d i :=
      sorted_eigs_eq_of_eq_diagonal
        (gMat_isHermitian gellMannBasis gellMannBasis qutritMixedCounterexample)
        hG σ (Equiv.refl _) hσ hid
    simp_rw [heig]
    simp [Fin.sum_univ_eight, d]
  exact ⟨hG, hD, hsum0, by linarith⟩

/-- **Confirmed Erratum `e003` (Sec. 4, Theorem 3 Eq. (76) second upper bound & Eqs. (80), (82) `J₂`,
pp. 16–17)**:
On `qutritBellState`, TRUE `geomDiscord = 1/2`, whereas BOTH Theorem 3 Eq. (76)'s second upper
bound `(1/4) Tr(Tᵀ T) + (2/9) ‖r₂‖² - (1/4)(λ₁ + λ₂)` AND Eq. (82)'s `J₂ = 8/9 - (2/9) ‖r₁‖² - (1/4)(λ₁ + λ₂)`
evaluate to `1/3 < 1/2`! Similarly on `qutritMixedCounterexample`, TRUE `geomDiscord = 1/81 > 0`
whereas Theorem 3 Eq. (76)'s second upper bound evaluates to `0 < 1/81`. -/
theorem erratum_e003_theorem3_upper_and_J2_refuted
    (σ₁ : Fin 8 ≃ Fin 8)
    (hTT₁ : ((corrMat gellMannBasis gellMannBasis qutritBellState)ᵀ *
      corrMat gellMannBasis gellMannBasis qutritBellState).IsHermitian)
    (hσ₁ : Antitone (fun i => hTT₁.eigenvalues (σ₁ i))) :
    let T₁ := corrMat gellMannBasis gellMannBasis qutritBellState
    let ub2_bell := (1 / 4 : ℝ) * (T₁ᵀ * T₁).trace +
      (2 / 9 : ℝ) * (∑ j, blochVec2 gellMannBasis qutritBellState j ^ 2) -
      (1 / 4 : ℝ) * (hTT₁.eigenvalues (σ₁ 0) + hTT₁.eigenvalues (σ₁ 1))
    let J2_bell := (8 / 9 : ℝ) -
      (2 / 9 : ℝ) * (∑ i, blochVec1 gellMannBasis qutritBellState i ^ 2) -
      (1 / 4 : ℝ) * (hTT₁.eigenvalues (σ₁ 0) + hTT₁.eigenvalues (σ₁ 1))
    ub2_bell = 1 / 3 ∧
    J2_bell = 1 / 3 ∧
    ub2_bell < geomDiscord qutritBellState ∧
    J2_bell < geomDiscord qutritBellState := by
  intro T₁ ub2_bell J2_bell
  obtain ⟨hD, hr1, hr2, hTT_eq, _⟩ := qutritBellState_spectra
  let d : Fin 8 → ℝ := ![1, 1, 1, 0, 0, 0, 0, (1 / 9 : ℝ)]
  let τ : Fin 8 ≃ Fin 8 := Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩
  have hτ : Antitone (fun i => d (τ i)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [d, τ, Equiv.swap_apply_def] <;> norm_num
  have heig : ∀ i : Fin 8, hTT₁.eigenvalues (σ₁ i) = d (τ i) :=
    sorted_eigs_eq_of_eq_diagonal hTT₁ hTT_eq σ₁ τ hσ₁ hτ
  have htrT : (T₁ᵀ * T₁).trace = 28 / 9 := by
    change ((corrMat gellMannBasis gellMannBasis qutritBellState)ᵀ *
      corrMat gellMannBasis gellMannBasis qutritBellState).trace = _
    rw [hTT_eq, Matrix.trace_diagonal]
    simp [Fin.sum_univ_eight]; norm_num
  have hlam : hTT₁.eigenvalues (σ₁ 0) + hTT₁.eigenvalues (σ₁ 1) = 2 := by
    rw [heig 0, heig 1]
    simp [d, τ, Equiv.swap_apply_def]; norm_num
  have hub_eq : ub2_bell = 1 / 3 := by
    dsimp only [ub2_bell]; rw [htrT, hr2, hlam]; norm_num
  have hJ2_eq : J2_bell = 1 / 3 := by
    dsimp only [J2_bell]; rw [hr1, hlam]; norm_num
  exact ⟨hub_eq, hJ2_eq, by linarith, by linarith⟩

/-- **Confirmed Erratum `e004` (Proof gaps in Corollary 1 Eq. (66) & Theorem 2 Eq. (75), pp. 14–15)**:
1. **Corollary 1 Eq. (66) proof gap (p. 14)**: claims `∑_{n=d}^{d²-1} η_n = 2 ∑_{k < m} μ_k μ_m`
   by asserting the off-diagonal eigenvalues `{μ_k μ_m}` of `G(ρ_ψ)` are always the `d(d-1)` smallest.
   On `qutritBellState` (`μ = (1/2, 1/2, 0)`), `2 ∑_{k < m} μ_k μ_m = 1/2`, whereas
   `∑_{n=2}^7 η_n = 1/3 ≠ 1/2` (the Cartan eigenvalue `1/12 < 1/4 = μ₁ μ₂`).
2. **Theorem 2 Eq. (75) proof gap (p. 15)**: substitutes pure-state Eq. (20) (`Tr(ρ₁²) = Tr(ρ₂²)`)
   into the proof for arbitrary **mixed** states. On the mixed product state `(I₂/2) ⊗ |0⟩⟨0|`,
   `Tr(ρ₁²) = 1/2 ≠ 1 = Tr(ρ₂²)`! -/
theorem erratum_e004_proof_gaps
    (σ : Fin 8 ≃ Fin 8)
    (hσ : Antitone (fun i =>
      (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i))) :
    ((∑ i : Fin 8, if 2 ≤ i.1 then
        (gMat_isHermitian gellMannBasis gellMannBasis qutritBellState).eigenvalues (σ i) else 0) ≠
      1 - (qutritBellState.traceLeft.m * qutritBellState.traceLeft.m).trace.re) ∧
    (∃ ρ : MState (Fin 2 × Fin 2),
      (ρ.traceRight.m * ρ.traceRight.m).trace.re = 1 / 2 ∧
      (ρ.traceLeft.m * ρ.traceLeft.m).trace.re = 1 ∧
      (ρ.traceRight.m * ρ.traceRight.m).trace.re ≠
        (ρ.traceLeft.m * ρ.traceLeft.m).trace.re) := by
  constructor
  · obtain ⟨hD, hsum, hlt⟩ := erratum_e001_theorem1_pure_counterexample σ hσ
    have hcor := (corollary1_pure_exact_discord qutritBellVec qutritBellVec_norm).1
    change geomDiscord qutritBellState =
      1 - (qutritBellState.traceLeft.m * qutritBellState.traceLeft.m).trace.re at hcor
    linarith
  · -- Mixed product state `ρ = (I₂ / 2) ⊗ |0⟩⟨0|`
    let σ₀ : MState (Fin 2) := MState.uniform
    let ket0 : MState (Fin 2) := unitaryColState (1 : Matrix.unitaryGroup (Fin 2) ℂ) 0
    have hσ₀_mat : σ₀.m = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      ext i j
      change (Matrix.diagonal fun x : Fin 2 => ((ProbDistribution.uniform x : ℝ) : ℂ)) i j = _
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs
      · simp [ProbDistribution.uniform]
      · rfl
    have hm1 : (prodState σ₀ ket0).traceRight = σ₀ := by
      apply MState.ext; apply Subtype.ext; ext i₁ i₂
      change (prodState σ₀ ket0).traceRight.m i₁ i₂ = σ₀.m i₁ i₂
      rw [traceRight_m_apply]
      change ∑ j : Fin 2, σ₀.m i₁ i₂ * ket0.m j j = σ₀.m i₁ i₂
      rw [← Finset.mul_sum, show (∑ j : Fin 2, ket0.m j j) = 1 from mstate_m_trace ket0, mul_one]
    have hm2 : (prodState σ₀ ket0).traceLeft = ket0 := by
      apply MState.ext; apply Subtype.ext; ext j₁ j₂
      change (prodState σ₀ ket0).traceLeft.m j₁ j₂ = ket0.m j₁ j₂
      rw [traceLeft_m_apply]
      change ∑ i : Fin 2, σ₀.m i i * ket0.m j₁ j₂ = ket0.m j₁ j₂
      rw [← Finset.sum_mul, show (∑ i : Fin 2, σ₀.m i i) = 1 from mstate_m_trace σ₀, one_mul]
    have h1 : (σ₀.m * σ₀.m).trace.re = 1 / 2 := by
      rw [hσ₀_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp
    have h2 : (ket0.m * ket0.m).trace.re = 1 := by
      change (vecProj (unitaryCol (1 : Matrix.unitaryGroup (Fin 2) ℂ) 0) *
        vecProj (unitaryCol (1 : Matrix.unitaryGroup (Fin 2) ℂ) 0)).trace.re = 1
      rw [unitaryCol_proj_mul, ite_eq_left rfl, unitaryCol_proj_trace]; simp
    refine ⟨prodState σ₀ ket0, ?_, ?_, ?_⟩
    · rw [hm1]; exact h1
    · rw [hm2]; exact h2
    · rw [hm1, hm2, h1, h2]; norm_num

end

end QatlibQuantumInformation.Papers.TwoQuditGD24
