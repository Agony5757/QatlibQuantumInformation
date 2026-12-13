module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QuantumInfo.Channels.CPTP
public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Mixed.MState

/-!
# Entropic Uncertainty Relations for Multiple Measurements

Formalizes S. Liu, L.-Z. Mu, and H. Fan,
*Entropic uncertainty relations for multiple measurements*,
Phys. Rev. A 91, 042133 (2015), arXiv:1410.5177v3.

## Main Results

- **Theorem 1 (Eqs. (4)–(6), Appendix A)**: Multi-measurement min-entropy and general Rényi
  entropic uncertainty relations `∑_m H_∞(M_m) ≥ -log h` and `∑_m H_{α_m}(M_m) ≥ -log h`
  for arbitrary finite-dimensional mixed states `ρ` and `N ≥ 2` projective bases.
- **Eqs. (10), (C11) & Iterative Pinching DPI Engine**: Constructs the projective pinching
  channel `pinchCPTP U : CPTPMap d d` and bipartite extension `pinchLeftCPTP U`, proves
  block-diagonality of `HermitianMat.log` via unitary sign-flip equivariance, and combines
  with `sandwichedRenyiEntropy_DPI` to prove the unconditional relative-entropy step
  `𝐃(ρ ‖ E σ) ≤ 𝐃(ρ ‖ σ) + Sᵥₙ(E ρ) - Sᵥₙ(ρ)`.
- **Lemma 1 (Eq. (12)), Theorem 2 (Eqs. (7)–(8)), Theorem 4 (Eq. (B1))**: General `N`-measurement
  Shannon entropic uncertainty relation `∑_m H(M_m) ≥ -log b + (N - 1) S(ρ)` (both in nats and
  in bits), together with `b ≤ 1` (non-triviality) and the explicit `N = 3` specialization.
- **Corollary 1 (Eq. (13))**: Weighted three-measurement uncertainty relation
  `H(U) + H(V) + 2 H(W) ≥ 2 S(ρ) - log (max_{i,j,k} c(u_i, w_k) c(w_k, v_j))`.
- **Lemma 2 (Eq. (C18)), Theorem 3 (Eq. (19)), Corollary 2 (Eq. (21))**: Quantum-memory-assisted
  multi-measurement entropic uncertainty relation `∑_m H(M_m | B) ≥ -log b + (N - 1) S(A | B)`
  and its pure-bipartite-state tightening `∑_m H(M_m | B) ≥ -log b + S(A | B)`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QatlibQuantumInformation.Papers.MultiMeasEUR15

noncomputable section

open BigOperators Matrix Complex
open scoped ComplexOrder HermitianMat RealInnerProductSpace

variable {d dA dB : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]

/-!
## Section 1: Orthonormal Bases, Overlaps, Outcome Probabilities, and Entropies
-/

/-- The `i`-th basis ket `|u_i⟩` of a projective measurement represented by a unitary
`U : 𝐔[d]` (column `i` of `U`). -/
def basisVec (U : 𝐔[d]) (i : d) : d → ℂ :=
  fun a => U.val a i

/-- Squared overlap `c(u_i, v_j) = |⟨u_i | v_j⟩|² = |(Uᴴ V)_{ij}|²`. -/
def overlapSq (U V : 𝐔[d]) (i j : d) : ℝ :=
  ‖(U.valᴴ * V.val) i j‖ ^ 2

/-- Overlap modulus `|⟨u_i | v_j⟩| = |(Uᴴ V)_{ij}|`. -/
def overlapAbs (U V : 𝐔[d]) (i j : d) : ℝ :=
  ‖(U.valᴴ * V.val) i j‖

/-- Measurement outcome probability `p_i(U, ρ) = ⟨u_i | ρ | u_i⟩ = Re((Uᴴ ρ U)_{ii})`. -/
def measProb (U : 𝐔[d]) (ρ : MState d) (i : d) : ℝ :=
  ((U.valᴴ * ρ.m * U.val) i i).re

theorem overlapSq_nonneg (U V : 𝐔[d]) (i j : d) : 0 ≤ overlapSq U V i j :=
  sq_nonneg _

theorem overlapSq_symm (U V : 𝐔[d]) (i j : d) : overlapSq U V i j = overlapSq V U j i := by
  unfold overlapSq
  have h : (V.valᴴ * U.val) j i = star ((U.valᴴ * V.val) i j) := by
    have h1 := congrFun (congrFun (Matrix.conjTranspose_mul U.valᴴ V.val) j) i
    simpa [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h1.symm
  rw [h, norm_star]

theorem overlapSq_sum_right (U V : 𝐔[d]) (i : d) : ∑ j : d, overlapSq U V i j = 1 := by
  unfold overlapSq
  let W : Matrix d d ℂ := U.valᴴ * V.val
  have hW : W * Wᴴ = 1 := by
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    calc W * Wᴴ = U.valᴴ * (V.val * V.valᴴ) * U.val := by
            simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  have hii := congrFun (congrFun hW i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem overlapSq_sum_left (U V : 𝐔[d]) (j : d) : ∑ i : d, overlapSq U V i j = 1 := by
  simp_rw [overlapSq_symm U V]
  exact overlapSq_sum_right V U j

theorem overlapSq_le_one (U V : 𝐔[d]) (i j : d) : overlapSq U V i j ≤ 1 := by
  have hsum := overlapSq_sum_right U V i
  have hle : overlapSq U V i j ≤ ∑ k : d, overlapSq U V i k :=
    Finset.single_le_sum (fun k _ => overlapSq_nonneg U V i k) (Finset.mem_univ j)
  linarith

theorem overlapAbs_le_one (U V : 𝐔[d]) (i j : d) : overlapAbs U V i j ≤ 1 := by
  have hsq : overlapAbs U V i j ^ 2 ≤ 1 ^ 2 := by
    simpa [overlapSq, overlapAbs] using overlapSq_le_one U V i j
  exact le_of_sq_le_sq hsq zero_le_one

theorem measProb_nonneg (U : 𝐔[d]) (ρ : MState d) (i : d) : 0 ≤ measProb U ρ i := by
  unfold measProb
  have hpsd : (U.valᴴ * ρ.m * U.val).PosSemidef := ρ.psd.conjTranspose_mul_mul_same U.val
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i 1)
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (U.valᴴ * ρ.m * U.val).mulVec (Pi.single i 1) =
      (U.valᴴ * ρ.m * U.val) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq, RCLike.nonneg_iff] at hv
  exact hv.1

theorem measProb_sum_one (U : 𝐔[d]) (ρ : MState d) : ∑ i : d, measProb U ρ i = 1 := by
  unfold measProb
  rw [← Complex.re_sum]
  have htr : (∑ i : d, (U.valᴴ * ρ.m * U.val) i i) = (U.valᴴ * ρ.m * U.val).trace := rfl
  have hU : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [htr, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  have hρtr : ρ.m.trace.re = 1 := by
    have h := ρ.tr
    rwa [HermitianMat.trace_eq_re_trace] at h
  exact hρtr

theorem measProb_le_one (U : 𝐔[d]) (ρ : MState d) (i : d) : measProb U ρ i ≤ 1 := by
  have hsum := measProb_sum_one U ρ
  have hle : measProb U ρ i ≤ ∑ k : d, measProb U ρ k :=
    Finset.single_le_sum (fun k _ => measProb_nonneg U ρ k) (Finset.mem_univ i)
  linarith

/-- Shannon entropy `H(M, ρ) = ∑_i (-p_i ln p_i)` in nats. -/
def shannonMeasNat (U : 𝐔[d]) (ρ : MState d) : ℝ :=
  ∑ i : d, Real.negMulLog (measProb U ρ i)

/-- Shannon entropy in bits (`log₂`). -/
def shannonMeasBits (U : 𝐔[d]) (ρ : MState d) : ℝ :=
  shannonMeasNat U ρ / Real.log 2

/-- Min-entropy `H_∞(M, ρ) = -ln (max_i p_i)` in nats. -/
def minEntMeasNat [Nonempty d] (U : 𝐔[d]) (ρ : MState d) : ℝ :=
  -Real.log ((Finset.univ : Finset d).sup' Finset.univ_nonempty (fun i => measProb U ρ i))

/-- Min-entropy in bits (`log₂`). -/
def minEntMeasBits [Nonempty d] (U : 𝐔[d]) (ρ : MState d) : ℝ :=
  minEntMeasNat U ρ / Real.log 2

/-- Rényi entropy of order `α > 0, α ≠ 1` in nats: `H_α(M, ρ) = (1 - α)⁻¹ ln (∑_i p_i^α)`. -/
def renyiMeasNat (α : ℝ) (U : 𝐔[d]) (ρ : MState d) : ℝ :=
  (1 - α)⁻¹ * Real.log (∑ i : d, (measProb U ρ i) ^ α)

/-- Monotonicity of Rényi / Shannon entropies relative to min-entropy:
for every `α ∈ (0, 1) ∪ (1, ∞)`, `H_∞(M, ρ) ≤ H_α(M, ρ)`, and `H_∞(M, ρ) ≤ H(M, ρ)`. -/
theorem minEntMeasNat_le_shannonMeasNat [Nonempty d] (U : 𝐔[d]) (ρ : MState d) :
    minEntMeasNat U ρ ≤ shannonMeasNat U ρ := by
  unfold minEntMeasNat shannonMeasNat
  set pmax : ℝ := (Finset.univ : Finset d).sup' Finset.univ_nonempty (fun i => measProb U ρ i)
  have hsum : ∑ i : d, measProb U ρ i = 1 := measProb_sum_one U ρ
  have hpmax_pos : 0 < pmax := by
    by_contra hle
    have h0 : ∀ i : d, measProb U ρ i = 0 := fun i =>
      le_antisymm (le_trans (Finset.le_sup' (f := fun i => measProb U ρ i) (Finset.mem_univ i))
        (not_lt.mp hle)) (measProb_nonneg U ρ i)
    simp [h0] at hsum
  calc -Real.log pmax
      = -(∑ i : d, measProb U ρ i) * Real.log pmax := by rw [hsum]; ring
    _ = ∑ i : d, (-(measProb U ρ i * Real.log pmax)) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    _ ≤ ∑ i : d, Real.negMulLog (measProb U ρ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.negMulLog]
          by_cases hpi : measProb U ρ i = 0
          · simp [hpi]
          · have hpos : 0 < measProb U ρ i :=
              lt_of_le_of_ne (measProb_nonneg U ρ i) (Ne.symm hpi)
            have hle : measProb U ρ i ≤ pmax :=
              Finset.le_sup' (f := fun j => measProb U ρ j) (Finset.mem_univ i)
            have hlog : Real.log (measProb U ρ i) ≤ Real.log pmax :=
              Real.log_le_log hpos hle
            nlinarith

theorem minEntMeasNat_le_renyiMeasNat [Nonempty d] (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1)
    (U : 𝐔[d]) (ρ : MState d) :
    minEntMeasNat U ρ ≤ renyiMeasNat α U ρ := by
  unfold minEntMeasNat renyiMeasNat
  set pmax : ℝ := (Finset.univ : Finset d).sup' Finset.univ_nonempty (fun i => measProb U ρ i)
  have hsum : ∑ i : d, measProb U ρ i = 1 := measProb_sum_one U ρ
  have hpmax_pos : 0 < pmax := by
    by_contra hle
    have h0 : ∀ i : d, measProb U ρ i = 0 := fun i =>
      le_antisymm (le_trans (Finset.le_sup' (f := fun i => measProb U ρ i) (Finset.mem_univ i))
        (not_lt.mp hle)) (measProb_nonneg U ρ i)
    simp [h0] at hsum
  have hle_pmax : ∀ i : d, measProb U ρ i ≤ pmax := fun i =>
    Finset.le_sup' (f := fun j => measProb U ρ j) (Finset.mem_univ i)
  have hsum_pos : 0 < ∑ i : d, (measProb U ρ i) ^ α := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => measProb U ρ i)
    have hpos_i0 : 0 < (measProb U ρ i₀) ^ α := Real.rpow_pos_of_pos (hi₀ ▸ hpmax_pos) α
    exact lt_of_lt_of_le hpos_i0
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (measProb_nonneg U ρ i) α) (Finset.mem_univ i₀))
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · -- `0 < α < 1`: `p_i^α = p_i * p_i^{α - 1} ≥ p_i * pmax^{α - 1}`, so `∑ p_i^α ≥ pmax^{α - 1}`.
    have h1 : pmax ^ (α - 1) ≤ ∑ i : d, (measProb U ρ i) ^ α := by
      calc pmax ^ (α - 1) = (∑ i : d, measProb U ρ i) * pmax ^ (α - 1) := by rw [hsum, one_mul]
        _ = ∑ i : d, measProb U ρ i * pmax ^ (α - 1) := Finset.sum_mul ..
        _ ≤ ∑ i : d, (measProb U ρ i) ^ α := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hpi : measProb U ρ i = 0
              · rw [hpi, zero_mul]; exact Real.rpow_nonneg le_rfl α
              · have hpos : 0 < measProb U ρ i :=
                  lt_of_le_of_ne (measProb_nonneg U ρ i) (Ne.symm hpi)
                have hpow : pmax ^ (α - 1) ≤ (measProb U ρ i) ^ (α - 1) :=
                  Real.rpow_le_rpow_of_nonpos hpos (hle_pmax i) (by linarith)
                calc measProb U ρ i * pmax ^ (α - 1)
                    ≤ measProb U ρ i * (measProb U ρ i) ^ (α - 1) :=
                      mul_le_mul_of_nonneg_left hpow hpos.le
                  _ = (measProb U ρ i) ^ (1 + (α - 1)) := by
                      rw [Real.rpow_add hpos, Real.rpow_one]
                  _ = (measProb U ρ i) ^ α := by ring_nf
    have hlog : (α - 1) * Real.log pmax ≤ Real.log (∑ i : d, (measProb U ρ i) ^ α) := by
      rw [← Real.log_rpow hpmax_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hpmax_pos _) h1
    have hpos1 : 0 < 1 - α := by linarith
    have hmul : (1 - α)⁻¹ * ((α - 1) * Real.log pmax) ≤
        (1 - α)⁻¹ * Real.log (∑ i : d, (measProb U ρ i) ^ α) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hpos1.le)
    have heq : (1 - α)⁻¹ * ((α - 1) * Real.log pmax) = -Real.log pmax := by
      field_simp [hpos1.ne']; ring
    linarith
  · -- `1 < α`: `p_i^α ≤ p_i * pmax^{α - 1}`, so `∑ p_i^α ≤ pmax^{α - 1}`.
    have h1 : ∑ i : d, (measProb U ρ i) ^ α ≤ pmax ^ (α - 1) := by
      calc ∑ i : d, (measProb U ρ i) ^ α
          ≤ ∑ i : d, measProb U ρ i * pmax ^ (α - 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hpi : measProb U ρ i = 0
              · rw [hpi, zero_mul, Real.zero_rpow hα.ne']
              · have hpos : 0 < measProb U ρ i :=
                  lt_of_le_of_ne (measProb_nonneg U ρ i) (Ne.symm hpi)
                have hpow : (measProb U ρ i) ^ (α - 1) ≤ pmax ^ (α - 1) :=
                  Real.rpow_le_rpow hpos.le (hle_pmax i) (by linarith)
                calc (measProb U ρ i) ^ α
                    = (measProb U ρ i) ^ (1 + (α - 1)) := by ring_nf
                  _ = measProb U ρ i * (measProb U ρ i) ^ (α - 1) := by
                      rw [Real.rpow_add hpos, Real.rpow_one]
                  _ ≤ measProb U ρ i * pmax ^ (α - 1) :=
                      mul_le_mul_of_nonneg_left hpow hpos.le
        _ = (∑ i : d, measProb U ρ i) * pmax ^ (α - 1) := (Finset.sum_mul ..).symm
        _ = pmax ^ (α - 1) := by rw [hsum, one_mul]
    have hlog : Real.log (∑ i : d, (measProb U ρ i) ^ α) ≤ (α - 1) * Real.log pmax := by
      rw [← Real.log_rpow hpmax_pos]
      exact Real.log_le_log hsum_pos h1
    have hneg1 : (1 - α)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hmul : (1 - α)⁻¹ * ((α - 1) * Real.log pmax) ≤
        (1 - α)⁻¹ * Real.log (∑ i : d, (measProb U ρ i) ^ α) :=
      mul_le_mul_of_nonpos_left hlog hneg1.le
    have hne : (1 - α) ≠ 0 := by linarith
    have heq : (1 - α)⁻¹ * ((α - 1) * Real.log pmax) = -Real.log pmax := by
      field_simp [hne]; ring
    linarith

/-!
## Section 2: Theorem 1 — Multi-Measurement Min-Entropy & Rényi EUR (Eqs. (4)–(6), App. A)
-/

omit [DecidableEq d] in
/-- **Key Two-Vector Overlap Bound**: For any unit vectors `u, v, w : d → ℂ`,
`‖⟨u | w⟩‖² + ‖⟨v | w⟩‖² ≤ 1 + ‖⟨u | v⟩‖`. -/
theorem unit_vec_pair_prob_sum_le (u v w : d → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) :
    ‖star u ⬝ᵥ w‖ ^ 2 + ‖star v ⬝ᵥ w‖ ^ 2 ≤ 1 + ‖star u ⬝ᵥ v‖ := by
  set α : ℂ := star u ⬝ᵥ v
  set c : ℝ := ‖α‖
  have hnorm_sq : ∀ x : d → ℂ, (star x ⬝ᵥ x).re = ∑ k : d, ‖x k‖ ^ 2 := by
    intro x
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcs : ∀ x y : d → ℂ, ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := by
    intro x y
    have h1 : ‖∑ k : d, star (x k) * y k‖ ≤ ∑ k : d, ‖x k‖ * ‖y k‖ := by
      calc ‖∑ k : d, star (x k) * y k‖
          ≤ ∑ k : d, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : d, ‖x k‖ * ‖y k‖ := by
              refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
    have h2 : (∑ k : d, ‖x k‖ * ‖y k‖) ^ 2 ≤
        (∑ k : d, ‖x k‖ ^ 2) * (∑ k : d, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    rw [hnorm_sq x, hnorm_sq y]
    calc ‖star x ⬝ᵥ y‖ ^ 2
        ≤ (∑ k : d, ‖x k‖ * ‖y k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k : d, ‖x k‖ ^ 2) * (∑ k : d, ‖y k‖ ^ 2) := h2
  have hc_le : c ≤ 1 := by
    have h := hcs u v
    rw [hu, hv, Complex.one_re, mul_one] at h
    exact le_of_sq_le_sq (by simpa [c] using h) zero_le_one
  have hc_nn : 0 ≤ c := norm_nonneg _
  -- Decompose `v = α • u + r` with `star u ⬝ᵥ r = 0` and `star r ⬝ᵥ r = 1 - c²`.
  let r : d → ℂ := fun k => v k - α * u k
  have horth : star u ⬝ᵥ r = 0 := by
    simp only [r, dotProduct, Pi.star_apply, mul_sub, Finset.sum_sub_distrib]
    have h2 : (∑ k : d, star (u k) * (α * u k)) = α * (star u ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2, hu, mul_one]; exact sub_self α
  have hproj_norm : ∀ (x : d → ℂ), star x ⬝ᵥ x = 1 →
      (star (fun k => x k - (star u ⬝ᵥ x) * u k) ⬝ᵥ (fun k => x k - (star u ⬝ᵥ x) * u k)).re =
        1 - ‖star u ⬝ᵥ x‖ ^ 2 := by
    intro x hx
    set β : ℂ := star u ⬝ᵥ x
    have hxu : star x ⬝ᵥ u = star β := by
      simp only [β, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hexp : star (fun k => x k - β * u k) ⬝ᵥ (fun k => x k - β * u k) =
        star x ⬝ᵥ x - β * star β := by
      have h1 : (∑ k : d, star (x k - β * u k) * (x k - β * u k)) =
          (∑ k : d, star (x k) * x k) - β * (∑ k : d, star (x k) * u k) -
          star β * (∑ k : d, star (u k) * x k) + (star β * β) * (∑ k : d, star (u k) * u k) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_sub, star_mul']; ring
      change (∑ k : d, star (x k - β * u k) * (x k - β * u k)) = _
      rw [h1]
      change star x ⬝ᵥ x - β * (star x ⬝ᵥ u) - star β * (star u ⬝ᵥ x) +
        (star β * β) * (star u ⬝ᵥ u) = star x ⬝ᵥ x - β * star β
      rw [hu, hxu]; change star x ⬝ᵥ x - β * star β - star β * β + star β * β * 1 = _; ring
    rw [hexp, hx, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  have hrr : (star r ⬝ᵥ r).re = 1 - c ^ 2 := hproj_norm v hv
  set a : ℝ := ‖star u ⬝ᵥ w‖
  let wp : d → ℂ := fun k => w k - (star u ⬝ᵥ w) * u k
  have hwp_norm : (star wp ⬝ᵥ wp).re = 1 - a ^ 2 := hproj_norm w hw
  -- Now `star v ⬝ᵥ w = star α * (star u ⬝ᵥ w) + star r ⬝ᵥ wp`.
  have hvw : star v ⬝ᵥ w = star α * (star u ⬝ᵥ w) + star r ⬝ᵥ wp := by
    have hru : star r ⬝ᵥ u = 0 := by
      have : star r ⬝ᵥ u = star (star u ⬝ᵥ r) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [this, horth, star_zero]
    have hrw : star r ⬝ᵥ wp = star r ⬝ᵥ w := by
      have hsub : star r ⬝ᵥ wp = star r ⬝ᵥ w - (star u ⬝ᵥ w) * (star r ⬝ᵥ u) := by
        simp only [wp, dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub, hru, mul_zero, sub_zero]
    rw [hrw]
    have hsplit : star r ⬝ᵥ w = star v ⬝ᵥ w - star α * (star u ⬝ᵥ w) := by
      simp only [r, dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sub, star_mul']; ring
    rw [hsplit]; ring
  set b : ℝ := Real.sqrt (1 - a ^ 2)
  have ha_le : a ^ 2 ≤ 1 := by
    have := hcs u w; rw [hu, hw, Complex.one_re, mul_one] at this; exact this
  have hb_sq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hrwp : ‖star r ⬝ᵥ wp‖ ≤ Real.sqrt (1 - c ^ 2) * b := by
    have h := hcs r wp
    rw [hrr, hwp_norm] at h
    have hrhs : (1 - c ^ 2) * (1 - a ^ 2) = (Real.sqrt (1 - c ^ 2) * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith), hb_sq]
    rw [hrhs] at h
    exact le_of_sq_le_sq h (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hvw_le : ‖star v ⬝ᵥ w‖ ≤ c * a + Real.sqrt (1 - c ^ 2) * b := by
    calc ‖star v ⬝ᵥ w‖
        = ‖star α * (star u ⬝ᵥ w) + star r ⬝ᵥ wp‖ := by rw [hvw]
      _ ≤ ‖star α * (star u ⬝ᵥ w)‖ + ‖star r ⬝ᵥ wp‖ := norm_add_le _ _
      _ = c * a + ‖star r ⬝ᵥ wp‖ := by rw [norm_mul, norm_star]
      _ ≤ c * a + Real.sqrt (1 - c ^ 2) * b := add_le_add_right hrwp _
  -- Complete-the-square magic:
  -- `(1 + c)(a² + b²) - (a² + (c a + √(1 - c²) b)²) = c (√(1 - c) a - √(1 + c) b)² ≥ 0`!
  have h1mc : 0 ≤ 1 - c := by linarith
  have h1pc : 0 ≤ 1 + c := by linarith
  have hsq_split : Real.sqrt (1 - c ^ 2) = Real.sqrt (1 - c) * Real.sqrt (1 + c) := by
    rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring, Real.sqrt_mul h1mc]
  have hvw_sq : ‖star v ⬝ᵥ w‖ ^ 2 ≤ (c * a + Real.sqrt (1 - c ^ 2) * b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hvw_le 2
  have hmagic : (1 + c) * (a ^ 2 + b ^ 2) - (a ^ 2 + (c * a + Real.sqrt (1 - c ^ 2) * b) ^ 2) =
      c * (Real.sqrt (1 - c) * a - Real.sqrt (1 + c) * b) ^ 2 := by
    rw [hsq_split]
    have hs1 : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt h1mc
    have hs2 : Real.sqrt (1 + c) ^ 2 = 1 + c := Real.sq_sqrt h1pc
    calc (1 + c) * (a ^ 2 + b ^ 2) - (a ^ 2 + (c * a + Real.sqrt (1 - c) * Real.sqrt (1 + c) * b) ^ 2)
        = c * (1 - c) * a ^ 2 + (1 + c - (Real.sqrt (1 - c) ^ 2) * (Real.sqrt (1 + c) ^ 2)) * b ^ 2 -
          2 * c * Real.sqrt (1 - c) * Real.sqrt (1 + c) * a * b := by ring
      _ = c * (Real.sqrt (1 - c) ^ 2) * a ^ 2 + c * (Real.sqrt (1 + c) ^ 2) * b ^ 2 -
          2 * c * Real.sqrt (1 - c) * Real.sqrt (1 + c) * a * b := by rw [hs1, hs2]; ring
      _ = c * (Real.sqrt (1 - c) * a - Real.sqrt (1 + c) * b) ^ 2 := by ring
  have hnn : 0 ≤ c * (Real.sqrt (1 - c) * a - Real.sqrt (1 + c) * b) ^ 2 :=
    mul_nonneg hc_nn (sq_nonneg _)
  have hab1 : a ^ 2 + b ^ 2 = 1 := by linarith
  nlinarith

/-- **Eq. (6) (Mixed-State Pair Product Bound)**: For any mixed state `ρ : MState d` and any
two projective bases `U, V : 𝐔[d]`,
`measProb U ρ i + measProb V ρ j ≤ 1 + overlapAbs U V i j`,
and hence `measProb U ρ i * measProb V ρ j ≤ ((1 + overlapAbs U V i j) / 2) ^ 2`. -/
theorem mixed_pair_prob_prod_le_eq6 (U V : 𝐔[d]) (ρ : MState d) (i j : d) :
    measProb U ρ i + measProb V ρ j ≤ 1 + overlapAbs U V i j ∧
    measProb U ρ i * measProb V ρ j ≤ ((1 + overlapAbs U V i j) / 2) ^ 2 := by
  have hsum_le : measProb U ρ i + measProb V ρ j ≤ 1 + overlapAbs U V i j := by
    -- Spectral decomposition of `ρ = ∑_k λ_k |ψ_k⟩⟨ψ_k|`.
    let hH := ρ.M.H
    let W := (hH.eigenvectorUnitary : Matrix d d ℂ)
    let ev := hH.eigenvalues
    have hρspec : ρ.m = W * Matrix.diagonal (RCLike.ofReal ∘ ev) * Wᴴ := hH.spectral_theorem
    have hprob_expand : ∀ (Q : 𝐔[d]) (idx : d),
        measProb Q ρ idx = ∑ k : d, ev k * ‖star (basisVec Q idx) ⬝ᵥ (fun a => W a k)‖ ^ 2 := by
      intro Q idx
      unfold measProb
      rw [hρspec]
      let M : Matrix d d ℂ := Q.valᴴ * W
      have hreassoc : (Q.valᴴ * (W * Matrix.diagonal (RCLike.ofReal ∘ ev) * Wᴴ) * Q.val : Matrix d d ℂ) =
          M * Matrix.diagonal (RCLike.ofReal ∘ ev) * Mᴴ := by
        simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hmul : (Q.valᴴ * (W * Matrix.diagonal (RCLike.ofReal ∘ ev) * Wᴴ) * Q.val : Matrix d d ℂ) idx idx =
          ∑ k : d, (ev k : ℂ) * (M idx k * star (M idx k)) := by
        rw [hreassoc]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro y _ hy; simp [hy]
        · simp
      rw [hmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hvec : M idx k = star (basisVec Q idx) ⬝ᵥ (fun a => W a k) := by
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, basisVec, dotProduct]
      rw [hvec, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hunit : ∀ (Q : 𝐔[d]) (idx : d), star (basisVec Q idx) ⬝ᵥ basisVec Q idx = 1 := by
      intro Q idx
      have hQ : Q.valᴴ * Q.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
      have := congrFun (congrFun hQ idx) idx
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, basisVec, dotProduct] using this
    have hunitW : ∀ k : d, star (fun a => W a k) ⬝ᵥ (fun a => W a k) = 1 := by
      intro k
      have hW : Wᴴ * W = 1 := by
        simpa [W, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have := congrFun (congrFun hW k) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using this
    have hev_sum : ∑ k : d, ev k = 1 := by
      have htr : ρ.m.trace = ∑ k : d, (ev k : ℂ) := by
        rw [hρspec, Matrix.trace_mul_cycle]
        have hW : Wᴴ * W = 1 := by
          simpa [W, Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
        rw [hW, Matrix.one_mul, Matrix.trace_diagonal]
        rfl
      have h1 : ρ.m.trace.re = 1 := by
        have h := ρ.tr; rwa [HermitianMat.trace_eq_re_trace] at h
      rw [htr, Complex.re_sum] at h1
      simpa [Complex.ofReal_re] using h1
    have hev_nn : ∀ k : d, 0 ≤ ev k := ρ.psd.eigenvalues_nonneg
    have huv_eq : ‖star (basisVec U i) ⬝ᵥ basisVec V j‖ = overlapAbs U V i j := by
      unfold overlapAbs basisVec
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
    rw [hprob_expand U i, hprob_expand V j, ← Finset.sum_add_distrib]
    calc ∑ k : d, (ev k * ‖star (basisVec U i) ⬝ᵥ (fun a => W a k)‖ ^ 2 +
            ev k * ‖star (basisVec V j) ⬝ᵥ (fun a => W a k)‖ ^ 2)
        = ∑ k : d, ev k * (‖star (basisVec U i) ⬝ᵥ (fun a => W a k)‖ ^ 2 +
            ‖star (basisVec V j) ⬝ᵥ (fun a => W a k)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : d, ev k * (1 + overlapAbs U V i j) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hev_nn k)
            rw [← huv_eq]
            exact unit_vec_pair_prob_sum_le (basisVec U i) (basisVec V j) (fun a => W a k)
              (hunit U i) (hunit V j) (hunitW k)
      _ = (∑ k : d, ev k) * (1 + overlapAbs U V i j) := (Finset.sum_mul ..).symm
      _ = 1 + overlapAbs U V i j := by rw [hev_sum, one_mul]
  refine ⟨hsum_le, ?_⟩
  have ham : measProb U ρ i * measProb V ρ j ≤ ((measProb U ρ i + measProb V ρ j) / 2) ^ 2 := by
    nlinarith [sq_nonneg (measProb U ρ i - measProb V ρ j)]
  have hnn : 0 ≤ (measProb U ρ i + measProb V ρ j) / 2 :=
    div_nonneg (add_nonneg (measProb_nonneg U ρ i) (measProb_nonneg V ρ j)) (by norm_num)
  exact le_trans ham (pow_le_pow_left₀ hnn (by linarith) 2)

/-- **Eq. (5)**: The cyclic overlap bound `h` for `N` projective measurements `Us : Fin N → 𝐔[d]`
(`N ≥ 1`):
`h = max_{i : Fin N → d} ∏_{m=0}^{N-1} ((1 + |⟨u^m_{i_m} | u^{m+1 mod N}_{i_{m+1 mod N}}⟩|) / 2)`. -/
def cyclicOverlapProd {N : ℕ} (hN : 0 < N) (Us : Fin N → 𝐔[d]) (idx : Fin N → d) : ℝ :=
  ∏ m : Fin N,
    (1 + overlapAbs (Us m) (Us ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩)
      (idx m) (idx ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩)) / 2

def cyclicDeutschBound [Nonempty d] {N : ℕ} (hN : 0 < N) (Us : Fin N → 𝐔[d]) : ℝ :=
  (Finset.univ : Finset (Fin N → d)).sup' Finset.univ_nonempty (cyclicOverlapProd hN Us)

theorem cyclicDeutschBound_pos [Nonempty d] {N : ℕ} (hN : 0 < N) (Us : Fin N → 𝐔[d]) :
    0 < cyclicDeutschBound hN Us := by
  obtain ⟨idx₀⟩ := (inferInstance : Nonempty (Fin N → d))
  have hpos : 0 < cyclicOverlapProd hN Us idx₀ := by
    refine Finset.prod_pos fun m _ => ?_
    have : 0 ≤ overlapAbs (Us m) (Us ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩)
        (idx₀ m) (idx₀ ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩) := norm_nonneg _
    linarith
  exact lt_of_lt_of_le hpos (Finset.le_sup' (f := cyclicOverlapProd hN Us) (Finset.mem_univ idx₀))

/-- **Theorem 1 (Eqs. (4)–(5), Appendix A)**:
For any finite-dimensional state `ρ : MState d` and any `N ≥ 1` projective measurements `Us`:
1. `∑_m H_∞(M_m) ≥ -ln h` (in nats) and in bits (`log₂`).
2. For any choice of Rényi orders `α_m ∈ (0, 1) ∪ (1, ∞)` (and Shannon entropy `α = 1`),
   `∑_m H_{α_m}(M_m) ≥ -ln h` and `∑_m H(M_m) ≥ -ln h`. -/
theorem theorem1_minEntropy_multi_eur_eq4 [Nonempty d] {N : ℕ} (hN : 0 < N)
    (Us : Fin N → 𝐔[d]) (ρ : MState d) :
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, minEntMeasNat (Us m) ρ ∧
    -Real.log (cyclicDeutschBound hN Us) / Real.log 2 ≤ ∑ m : Fin N, minEntMeasBits (Us m) ρ ∧
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, shannonMeasNat (Us m) ρ := by
  -- For each `m`, choose `i_m` attaining `max_i p_i(Us m, ρ)`.
  have hmax_ex : ∀ m : Fin N, ∃ i : d,
      measProb (Us m) ρ i =
        (Finset.univ : Finset d).sup' Finset.univ_nonempty (fun j => measProb (Us m) ρ j) :=
    fun m => by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => measProb (Us m) ρ j)
      exact ⟨i, hi.symm⟩
  choose idx hidx using hmax_ex
  have hpos_m : ∀ m : Fin N, 0 < measProb (Us m) ρ (idx m) := by
    intro m
    by_contra hle
    have hsum := measProb_sum_one (Us m) ρ
    have h0 : ∀ j : d, measProb (Us m) ρ j = 0 := fun j =>
      le_antisymm (le_trans (by
        rw [hidx m]
        exact Finset.le_sup' (f := fun k => measProb (Us m) ρ k) (Finset.mem_univ j))
        (not_lt.mp hle)) (measProb_nonneg (Us m) ρ j)
    simp [h0] at hsum
  -- Show `(∏ m, p_m)² = ∏ m, (p_m * p_{m+1 mod N}) ≤ (∏ m, (1 + c_{m,m+1})/2)² ≤ h²`.
  let eShift : Fin N ≃ Fin N :=
    { toFun := fun m => ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩
      invFun := fun m => ⟨(m.val + N - 1) % N, Nat.mod_lt _ hN⟩
      left_inv := fun m => by
        ext; dsimp only
        have hm := m.isLt
        by_cases h : m.val + 1 < N
        · rw [Nat.mod_eq_of_lt h, show m.val + 1 + N - 1 = m.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have heq : m.val + 1 = N := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun m => by
        ext; dsimp only
        have hm := m.isLt
        by_cases h : m.val = 0
        · have h1 : (0 + N - 1) % N = N - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h, h1, show N - 1 + 1 = N by omega, Nat.mod_self]
        · have h1 : (m.val + N - 1) % N = m.val - 1 := by
            rw [show m.val + N - 1 = (m.val - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt hm] }
  have hprod_sq :
      (∏ m : Fin N, measProb (Us m) ρ (idx m)) ^ 2 ≤ (cyclicDeutschBound hN Us) ^ 2 := by
    have hshift : ∏ m : Fin N, measProb (Us (eShift m)) ρ (idx (eShift m)) =
        ∏ m : Fin N, measProb (Us m) ρ (idx m) :=
      Equiv.prod_comp eShift (fun m => measProb (Us m) ρ (idx m))
    calc (∏ m : Fin N, measProb (Us m) ρ (idx m)) ^ 2
        = (∏ m : Fin N, measProb (Us m) ρ (idx m)) *
            (∏ m : Fin N, measProb (Us (eShift m)) ρ (idx (eShift m))) := by rw [sq, hshift]
      _ = ∏ m : Fin N, (measProb (Us m) ρ (idx m) *
            measProb (Us (eShift m)) ρ (idx (eShift m))) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ m : Fin N, ((1 + overlapAbs (Us m) (Us (eShift m)) (idx m) (idx (eShift m))) / 2) ^ 2 := by
            have hprod_mono : ∀ s : Finset (Fin N),
                ∏ m ∈ s, (measProb (Us m) ρ (idx m) * measProb (Us (eShift m)) ρ (idx (eShift m))) ≤
                ∏ m ∈ s, ((1 + overlapAbs (Us m) (Us (eShift m)) (idx m) (idx (eShift m))) / 2) ^ 2 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul
                  (mixed_pair_prob_prod_le_eq6 (Us a) (Us (eShift a)) ρ (idx a) (idx (eShift a))).2
                  ih
                  (Finset.prod_nonneg fun m _ => mul_nonneg (hpos_m m).le (hpos_m (eShift m)).le)
                  (sq_nonneg _)
            exact hprod_mono Finset.univ
      _ = (∏ m : Fin N, (1 + overlapAbs (Us m) (Us (eShift m)) (idx m) (idx (eShift m))) / 2) ^ 2 := by
            rw [Finset.prod_pow]
      _ = (cyclicOverlapProd hN Us idx) ^ 2 := rfl
      _ ≤ (cyclicDeutschBound hN Us) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.prod_nonneg fun m _ => by
              have : 0 ≤ overlapAbs (Us m) (Us ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩)
                  (idx m) (idx ⟨(m.val + 1) % N, Nat.mod_lt _ hN⟩) := norm_nonneg _
              linarith) ?_ 2
            exact Finset.le_sup' (f := cyclicOverlapProd hN Us) (Finset.mem_univ idx)
  have hprod_le : ∏ m : Fin N, measProb (Us m) ρ (idx m) ≤ cyclicDeutschBound hN Us :=
    le_of_sq_le_sq hprod_sq (cyclicDeutschBound_pos hN Us).le
  have hnat : -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, minEntMeasNat (Us m) ρ := by
    have hlog_prod : Real.log (∏ m : Fin N, measProb (Us m) ρ (idx m)) =
        ∑ m : Fin N, Real.log (measProb (Us m) ρ (idx m)) :=
      Real.log_prod fun m _ => (hpos_m m).ne'
    have hlog_le : ∑ m : Fin N, Real.log (measProb (Us m) ρ (idx m)) ≤
        Real.log (cyclicDeutschBound hN Us) := by
      rw [← hlog_prod]
      exact Real.log_le_log (Finset.prod_pos fun m _ => hpos_m m) hprod_le
    have hrhs : ∑ m : Fin N, minEntMeasNat (Us m) ρ =
        -(∑ m : Fin N, Real.log (measProb (Us m) ρ (idx m))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold minEntMeasNat; rw [hidx m]
    linarith
  refine ⟨hnat, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc -Real.log (cyclicDeutschBound hN Us) / Real.log 2
        ≤ (∑ m : Fin N, minEntMeasNat (Us m) ρ) / Real.log 2 :=
          div_le_div_of_nonneg_right hnat hlog2.le
      _ = ∑ m : Fin N, minEntMeasBits (Us m) ρ := by
          unfold minEntMeasBits; rw [Finset.sum_div]
  · exact le_trans hnat (Finset.sum_le_sum fun m _ => minEntMeasNat_le_shannonMeasNat (Us m) ρ)

/-- General Rényi extension of Theorem 1 (p. 2): for arbitrary orders `α : Fin N → ℝ` with
`0 < α m` and `α m ≠ 1`, `∑_m H_{α_m}(M_m) ≥ -ln h`. -/
theorem theorem1_renyi_multi_eur [Nonempty d] {N : ℕ} (hN : 0 < N)
    (Us : Fin N → 𝐔[d]) (α : Fin N → ℝ) (hα : ∀ m, 0 < α m) (hα1 : ∀ m, α m ≠ 1)
    (ρ : MState d) :
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, renyiMeasNat (α m) (Us m) ρ :=
  le_trans (theorem1_minEntropy_multi_eur_eq4 hN Us ρ).1
    (Finset.sum_le_sum fun m _ => minEntMeasNat_le_renyiMeasNat (α m) (hα m) (hα1 m) (Us m) ρ)

/-!
## Section 3: Projective Pinching Channels and Unconditional DPI Step
-/

/-- The Choi matrix of the standard-basis dephasing channel `M ↦ diag(diag(M))`:
a diagonal `{0, 1}` matrix on `d × d`. -/
def dephaseChoi : Matrix (d × d) (d × d) ℂ :=
  Matrix.diagonal fun p : d × d => if p.1 = p.2 then (1 : ℂ) else 0

omit [Fintype d] in
theorem dephaseChoi_posSemidef : (dephaseChoi (d := d)).PosSemidef := by
  rw [dephaseChoi, Matrix.posSemidef_diagonal_iff]
  intro ⟨a, b⟩
  by_cases h : a = b <;> simp [h]

theorem dephaseChoi_traceLeft : (dephaseChoi (d := d)).traceLeft = 1 := by
  ext i j
  simp only [Matrix.traceLeft, Matrix.of_apply, dephaseChoi, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hij]

/-- The standard-basis dephasing channel `dephaseCPTP : CPTPMap d d`, acting on matrices by
`(dephaseCPTP.map X) i j = if i = j then X i i else 0`. -/
def dephaseCPTP : CPTPMap d d :=
  CPTPMap.CPTP_of_choi_PSD_Tr (dephaseChoi_posSemidef (d := d)) (dephaseChoi_traceLeft (d := d))

theorem dephaseCPTP_map_apply (X : Matrix d d ℂ) (i j : d) :
    (dephaseCPTP.map X) i j = if i = j then X i i else 0 := by
  change (MatrixMap.of_choi_matrix (dephaseChoi (d := d)) X) i j = _
  simp only [MatrixMap.of_choi_matrix, LinearMap.coe_mk, AddHom.coe_mk, dephaseChoi,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a₂ _ ha₂; simp [Ne.symm ha₂]
      · simp
    · intro a₁ _ ha₁
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      have hne : ¬ ((i, a₁) = (i, a₂) ∧ i = a₁) := fun ⟨_, h⟩ => ha₁ h.symm
      split_ifs with h1 h2
      · exact False.elim (hne ⟨h1, h2⟩)
      · simp
      · simp
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    have hne : (i, a₁) ≠ (j, a₂) := fun h => hij (congrArg Prod.fst h)
    simp [hne]

/-- Tensor unitary `U ⊗ I_B` on `dA × dB`. -/
def leftUnitary (U : 𝐔[dA]) : 𝐔[dA × dB] :=
  ⟨Matrix.kroneckerMap (· * ·) U.val (1 : Matrix dB dB ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.star_eq_conjTranspose, Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]⟩

/-- Projective pinching channel `Δ_U(ρ) = ∑_i |u_i⟩⟨u_i| ρ |u_i⟩⟨u_i|` in orthonormal basis `U`. -/
def pinchCPTP (U : 𝐔[d]) : CPTPMap d d :=
  (CPTPMap.ofUnitary U).compose (dephaseCPTP.compose (CPTPMap.ofUnitary (star U)))

/-- Standard-basis bipartite left-subsystem dephasing channel `dephaseCPTP ⊗ id_B`. -/
def dephaseLeftCPTP : CPTPMap (dA × dB) (dA × dB) :=
  dephaseCPTP.prod (CPTPMap.id (dIn := dB))

/-- Bipartite left-subsystem projective pinching channel `(U ⊗ I_B) ∘ (dephase ⊗ id_B) ∘ (Uᴴ ⊗ I_B)`. -/
def pinchLeftCPTP (U : 𝐔[dA]) : CPTPMap (dA × dB) (dA × dB) :=
  (CPTPMap.ofUnitary (leftUnitary (dB := dB) U)).compose
    ((dephaseLeftCPTP (dA := dA) (dB := dB)).compose
      (CPTPMap.ofUnitary (star (leftUnitary (dB := dB) U))))

abbrev dephaseLeft (ρ : MState (dA × dB)) : MState (dA × dB) :=
  (dephaseLeftCPTP (dA := dA) (dB := dB)) ρ

abbrev pinchLeft (U : 𝐔[dA]) (ρ : MState (dA × dB)) : MState (dA × dB) :=
  (pinchLeftCPTP (dB := dB) U) ρ

theorem dephaseLeftCPTP_map_apply (X : Matrix (dA × dB) (dA × dB) ℂ)
    (a₁ a₂ : dA) (b₁ b₂ : dB) :
    (dephaseLeftCPTP.map X) (a₁, b₁) (a₂, b₂) = if a₁ = a₂ then X (a₁, b₁) (a₁, b₂) else 0 := by
  change (dephaseCPTP.map.kron (CPTPMap.id (dIn := dB)).map) X (a₁, b₁) (a₂, b₂) = _
  rw [MatrixMap.kron_def]
  simp only [CPTPMap.id_map, LinearMap.id_apply, dephaseCPTP_map_apply, Matrix.single_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single b₂]
          · simp
          · intro y _ hy; simp [hy]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun z _ => ?_; simp [hy]
        · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
        simp [hx]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      simp [hx]
    · simp
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
    simp

/-- Predicate for a matrix on `dA × dB` being block-diagonal across `dA`. -/
def IsBlockDiag (M : Matrix (dA × dB) (dA × dB) ℂ) : Prop :=
  ∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → M (a₁, b₁) (a₂, b₂) = 0

/-- Diagonal phase-flip unitary `Z_a` sending `(a', b') ↦ (if a' = a then -1 else 1) |a', b'⟩`. -/
def phaseFlipUnitary (a : dA) : 𝐔[dA × dB] :=
  ⟨Matrix.diagonal fun p : dA × dB => if p.1 = a then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x₁ = x₂ ∧ y₁ = y₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (x₁, y₁)]
      · simp only [↓reduceIte]; split_ifs <;> simp
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    · have hne : (x₁, y₁) ≠ (x₂, y₂) := fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : (x₁, y₁) = p
      · subst hp; simp [Ne.symm hne]
      · simp [hp]⟩

/-- **Block-Diagonality of `HermitianMat.log`** (via unitary phase-flip equivariance):
if `A : HermitianMat (dA × dB) ℂ` is block-diagonal across `dA`, then `A.log` is also
block-diagonal across `dA`. -/
theorem blockDiag_log_isBlockDiag (A : HermitianMat (dA × dB) ℂ)
    (hA : IsBlockDiag A.mat) : IsBlockDiag A.log.mat := by
  intro a₁ a₂ b₁ b₂ hne
  let Z := phaseFlipUnitary (dB := dB) a₁
  have hconj_A : A.conj Z.val = A := by
    apply HermitianMat.ext
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Z,
      phaseFlipUnitary, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (x₂, y₂)]
    · rw [Finset.sum_eq_single (x₁, y₁)]
      · simp only [↓reduceIte]
        by_cases hx : x₁ = x₂
        · subst hx; by_cases h1 : x₁ = a₁ <;> simp [h1]
        · rw [hA x₁ x₂ y₁ y₂ hx]; simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  have hconj_log : A.log.conj Z.val = A.log := by
    rw [← HermitianMat.log_conj_unitary A Z, hconj_A]
  have hent := congrFun (congrFun (congrArg HermitianMat.mat hconj_log) (a₁, b₁)) (a₂, b₂)
  simp only [HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Z,
    phaseFlipUnitary, Matrix.diagonal_apply] at hent
  rw [Finset.sum_eq_single (a₂, b₂)] at hent
  · rw [Finset.sum_eq_single (a₁, b₁)] at hent
    · simp only [↓reduceIte, Ne.symm hne, star_one, mul_one, neg_mul, one_mul] at hent
      have h2 : (2 : ℂ) * A.log.mat (a₁, b₁) (a₂, b₂) = 0 := by linear_combination -hent
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  · intro p _ hp; simp [Ne.symm hp]
  · simp

/-- Any Hermitian matrix `ρ` has the same Hilbert–Schmidt inner product with a block-diagonal
Hermitian matrix `L` as its left-dephased image `dephaseLeft ρ`. -/
theorem inner_dephaseLeft_eq_of_isBlockDiag (ρ : MState (dA × dB))
    (L : HermitianMat (dA × dB) ℂ) (hL : IsBlockDiag L.mat) :
    ⟪(dephaseLeft ρ).M, L⟫ = ⟪ρ.M, L⟫ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  change (dephaseLeftCPTP.map ρ.m) (a₁, b₁) (a₂, b₂) * L.mat (a₂, b₂) (a₁, b₁) =
    ρ.m (a₁, b₁) (a₂, b₂) * L.mat (a₂, b₂) (a₁, b₁)
  rw [dephaseLeftCPTP_map_apply]
  by_cases ha : a₁ = a₂
  · subst ha; simp
  · simp only [ha, ↓reduceIte, zero_mul]
    rw [hL a₂ a₁ b₂ b₁ (Ne.symm ha), mul_zero]

/-- Kernel equivalence for `dephaseLeftCPTP`:
`(dephaseLeft σ).M.ker ≤ ρ.M.ker ↔ (dephaseLeft σ).M.ker ≤ (dephaseLeft ρ).M.ker`. -/
theorem dephaseLeft_ker_le_iff (ρ σ : MState (dA × dB)) :
    (dephaseLeft σ).M.ker ≤ ρ.M.ker ↔
      (dephaseLeft σ).M.ker ≤ (dephaseLeft ρ).M.ker := by
  have hker_iff : ∀ (τ : MState (dA × dB)) (v : EuclideanSpace ℂ (dA × dB)),
      v ∈ τ.M.ker ↔ star v.ofLp ⬝ᵥ τ.m.mulVec v.ofLp = 0 := by
    intro τ v
    rw [HermitianMat.mem_ker_iff_mulVec_zero]
    constructor
    · intro h
      have hm : τ.m.mulVec v.ofLp = 0 := h
      rw [hm, dotProduct_zero]
    · intro h
      let S := (τ.M ^ (1 / 2 : ℝ)).mat
      have hS_herm : Sᴴ = S := (τ.M ^ (1 / 2 : ℝ)).H.eq
      have hS_sq : Sᴴ * S = τ.m := by rw [hS_herm]; exact HermitianMat.pow_half_mul τ.nonneg
      have hSv : star (S.mulVec v.ofLp) ⬝ᵥ (S.mulVec v.ofLp) = 0 := by
        have heq : star (S.mulVec v.ofLp) ⬝ᵥ S.mulVec v.ofLp =
            star v.ofLp ⬝ᵥ (Sᴴ * S).mulVec v.ofLp := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, star_sum, star_mul']
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq, hS_sq, h]
      have hSv0 : S.mulVec v.ofLp = 0 := by
        ext p
        have hre : (star (S.mulVec v.ofLp) ⬝ᵥ S.mulVec v.ofLp).re = ∑ q, ‖(S.mulVec v.ofLp) q‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hSv, Complex.zero_re] at hre
        have hq : ‖(S.mulVec v.ofLp) p‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg _)).mp hre.symm p (Finset.mem_univ p)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
      change τ.m.mulVec v.ofLp = 0
      rw [← hS_sq, ← Matrix.mulVec_mulVec, hSv0, Matrix.mulVec_zero]
  let slice (a : dA) (v : EuclideanSpace ℂ (dA × dB)) : EuclideanSpace ℂ (dA × dB) :=
    WithLp.toLp 2 (fun p : dA × dB => if p.1 = a then v.ofLp p else 0)
  have hquad_dephase : ∀ (τ : MState (dA × dB)) (v : EuclideanSpace ℂ (dA × dB)),
      star v.ofLp ⬝ᵥ (dephaseLeft τ).m.mulVec v.ofLp =
        ∑ a : dA, star (slice a v).ofLp ⬝ᵥ τ.m.mulVec (slice a v).ofLp := by
    intro τ v
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hR : ∑ x : dA, ∑ y : dB, star ((slice a v).ofLp (x, y)) *
          ∑ x' : dA, ∑ y' : dB, τ.m (x, y) (x', y') * (slice a v).ofLp (x', y') =
        ∑ b₁ : dB, star (v.ofLp (a, b₁)) * ∑ b₂ : dB, τ.m (a, b₁) (a, b₂) * v.ofLp (a, b₂) := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        simp only [slice, ↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₂ _ => by simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx']
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [slice, hx]
      · simp
    rw [hR]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b₂ _ => ?_
      change (dephaseLeftCPTP.map τ.m) (a, b₁) (a, b₂) * v.ofLp (a, b₂) = _
      rw [dephaseLeftCPTP_map_apply]; simp
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      change (dephaseLeftCPTP.map τ.m) (a, b₁) (a₂, b₂) * v.ofLp (a₂, b₂) = 0
      rw [dephaseLeftCPTP_map_apply]; simp [Ne.symm ha₂]
    · simp
  have hslice_nn : ∀ (τ : MState (dA × dB)) (v : EuclideanSpace ℂ (dA × dB)) (a : dA),
      0 ≤ (star (slice a v).ofLp ⬝ᵥ τ.m.mulVec (slice a v).ofLp).re := fun τ v a => by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp τ.psd).2 (slice a v).ofLp
    rw [RCLike.nonneg_iff] at hv; exact hv.1
  have hslice_im : ∀ (τ : MState (dA × dB)) (v : EuclideanSpace ℂ (dA × dB)) (a : dA),
      (star (slice a v).ofLp ⬝ᵥ τ.m.mulVec (slice a v).ofLp).im = 0 := fun τ v a => by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp τ.psd).2 (slice a v).ofLp
    rw [RCLike.nonneg_iff] at hv; exact hv.2
  have hmem_dephase_iff : ∀ (τ : MState (dA × dB)) (v : EuclideanSpace ℂ (dA × dB)),
      v ∈ (dephaseLeft τ).M.ker ↔ ∀ a : dA, slice a v ∈ τ.M.ker := by
    intro τ v
    rw [hker_iff, hquad_dephase]
    constructor
    · intro h a
      rw [hker_iff]
      have hre := congrArg Complex.re h
      rw [Complex.re_sum, Complex.zero_re] at hre
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hslice_nn τ v x)).mp hre a (Finset.mem_univ a)
      exact Complex.ext ha0 (hslice_im τ v a)
    · intro h
      refine Finset.sum_eq_zero fun a _ => (hker_iff τ (slice a v)).mp (h a)
  constructor
  · intro hle v hv
    rw [hmem_dephase_iff] at hv ⊢
    intro a
    have hsa : slice a v ∈ (dephaseLeft σ).M.ker := by
      rw [hmem_dephase_iff]
      intro a'
      by_cases ha : a' = a
      · subst ha
        have : slice a' (slice a' v) = slice a' v := by
          ext p; by_cases hp : p.1 = a' <;> simp [slice, hp]
        rw [this]; exact hv a'
      · have : slice a' (slice a v) = 0 := by
          ext p; simp [slice]; intro h1 h2; exact False.elim (ha (h1.symm.trans h2))
        rw [this]; exact Submodule.zero_mem _
    exact hle hsa
  · intro hle v hv
    rw [hmem_dephase_iff] at hv
    have hv_sum : v = ∑ a : dA, slice a v := by
      ext ⟨a', b'⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, slice]
      rw [Finset.sum_eq_single a']
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    rw [hv_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hsa : slice a v ∈ (dephaseLeft σ).M.ker := by
      rw [hmem_dephase_iff]
      intro a'
      by_cases ha : a' = a
      · subst ha
        have : slice a' (slice a' v) = slice a' v := by
          ext p; by_cases hp : p.1 = a' <;> simp [slice, hp]
        rw [this]; exact hv a'
      · have : slice a' (slice a v) = 0 := by
          ext p; simp [slice]; intro h1 h2; exact False.elim (ha (h1.symm.trans h2))
        rw [this]; exact Submodule.zero_mem _
    have hρa : slice a v ∈ (dephaseLeft ρ).M.ker := hle hsa
    rw [hmem_dephase_iff] at hρa
    have : slice a (slice a v) = slice a v := by
      ext p; by_cases hp : p.1 = a <;> simp [slice, hp]
    simpa [this] using hρa a

/-- **Unconditional Single-Step Relative Entropy Identity for `dephaseLeftCPTP`**:
If `𝐃(dephaseLeft ρ ‖ dephaseLeft σ) ≠ ⊤`, then `𝐃(ρ ‖ dephaseLeft σ) ≠ ⊤` and
`𝐃(ρ ‖ dephaseLeft σ).toReal = 𝐃(dephaseLeft ρ ‖ dephaseLeft σ).toReal + Sᵥₙ (dephaseLeft ρ) - Sᵥₙ ρ`. -/
theorem dephaseLeft_relEnt_eq (ρ σ : MState (dA × dB))
    (hfin : 𝐃(dephaseLeft ρ‖dephaseLeft σ) ≠ ⊤) :
    𝐃(ρ‖dephaseLeft σ) ≠ ⊤ ∧
    (𝐃(ρ‖dephaseLeft σ)).toReal =
      (𝐃(dephaseLeft ρ‖dephaseLeft σ)).toReal + Sᵥₙ (dephaseLeft ρ) - Sᵥₙ ρ := by
  have hker_e : (dephaseLeft σ).M.ker ≤ (dephaseLeft ρ).M.ker :=
    qRelativeEnt_ne_top_iff.mp hfin
  have hker_ρ : (dephaseLeft σ).M.ker ≤ ρ.M.ker :=
    (dephaseLeft_ker_le_iff ρ σ).mpr hker_e
  have hfin_ρ : 𝐃(ρ‖dephaseLeft σ) ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker_ρ
  refine ⟨hfin_ρ, ?_⟩
  have hbd : IsBlockDiag (dephaseLeft σ).M.mat := by
    intro a₁ a₂ b₁ b₂ hne
    change (dephaseLeftCPTP.map σ.m) (a₁, b₁) (a₂, b₂) = 0
    rw [dephaseLeftCPTP_map_apply]; simp [hne]
  have hbd_log : IsBlockDiag (dephaseLeft σ).M.log.mat :=
    blockDiag_log_isBlockDiag (dephaseLeft σ).M hbd
  have hinner_eq : ⟪(dephaseLeft ρ).M, (dephaseLeft σ).M.log⟫ =
      ⟪ρ.M, (dephaseLeft σ).M.log⟫ :=
    inner_dephaseLeft_eq_of_isBlockDiag ρ (dephaseLeft σ).M.log hbd_log
  have hD1_r : (𝐃(ρ‖dephaseLeft σ)).toReal =
      -Sᵥₙ ρ - ⟪ρ.M, (dephaseLeft σ).M.log⟫ := by
    have h := congrArg EReal.toReal (qRelativeEnt_ker hker_ρ)
    rw [EReal.toReal_coe, inner_sub_right, EReal.toReal_coe_ennreal] at h
    rw [h, Sᵥₙ_eq_neg_trace_log, real_inner_comm ρ.M ρ.M.log]; ring
  have hD2_r : (𝐃(dephaseLeft ρ‖dephaseLeft σ)).toReal =
      -Sᵥₙ (dephaseLeft ρ) - ⟪(dephaseLeft ρ).M, (dephaseLeft σ).M.log⟫ := by
    have h := congrArg EReal.toReal (qRelativeEnt_ker hker_e)
    rw [EReal.toReal_coe, inner_sub_right, EReal.toReal_coe_ennreal] at h
    rw [h, Sᵥₙ_eq_neg_trace_log, real_inner_comm (dephaseLeft ρ).M (dephaseLeft ρ).M.log]; ring
  linarith

/-- Unitary invariance of `qRelativeEnt` under `CPTPMap.ofUnitary V`. -/
theorem qRelativeEnt_ofUnitary (V : 𝐔[d]) (ρ σ : MState d) :
    𝐃((CPTPMap.ofUnitary V) ρ‖(CPTPMap.ofUnitary V) σ) = 𝐃(ρ‖σ) := by
  have h1 : 𝐃((CPTPMap.ofUnitary V) ρ‖(CPTPMap.ofUnitary V) σ) ≤ 𝐃(ρ‖σ) := by
    simpa [qRelativeEnt] using sandwichedRenyiEntropy_DPI (le_refl 1) ρ σ (CPTPMap.ofUnitary V)
  have h2 : 𝐃((CPTPMap.ofUnitary (star V)) ((CPTPMap.ofUnitary V) ρ)‖
      (CPTPMap.ofUnitary (star V)) ((CPTPMap.ofUnitary V) σ)) ≤
      𝐃((CPTPMap.ofUnitary V) ρ‖(CPTPMap.ofUnitary V) σ) := by
    simpa [qRelativeEnt] using
      sandwichedRenyiEntropy_DPI (le_refl 1) ((CPTPMap.ofUnitary V) ρ) ((CPTPMap.ofUnitary V) σ)
        (CPTPMap.ofUnitary (star V))
  have hcancel : ∀ τ : MState d, (CPTPMap.ofUnitary (star V)) ((CPTPMap.ofUnitary V) τ) = τ := by
    intro τ
    apply MState.ext_m
    have hV : V.valᴴ * V.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    change V.valᴴ * (V.val * τ.m * V.valᴴ) * V.valᴴᴴ = τ.m
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc V.val τ.m V.valᴴ,
      ← Matrix.mul_assoc V.valᴴ V.val, hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [hcancel ρ, hcancel σ] at h2
  exact le_antisymm h1 h2

/-- Applying a local unitary `W ⊗ I_B` on subsystem `A` preserves the reduced state `traceLeft`. -/
theorem traceLeft_ofUnitary_leftUnitary (W : 𝐔[dA]) (τ : MState (dA × dB)) :
    ((CPTPMap.ofUnitary (leftUnitary (dB := dB) W)) τ).traceLeft = τ.traceLeft := by
  apply MState.ext_m
  ext b₁ b₂
  simp only [MState.traceLeft, MState.m, HermitianMat.traceLeft, Matrix.traceLeft,
    HermitianMat.mat_mk, Matrix.of_apply]
  have hW : W.valᴴ * W.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
  have hent : ∀ a : dA,
      ((CPTPMap.ofUnitary (leftUnitary (dB := dB) W)) τ).m (a, b₁) (a, b₂) =
        ∑ x₁ : dA, ∑ x₂ : dA, star (W.val a x₂) * W.val a x₁ * τ.m (x₁, b₁) (x₂, b₂) := by
    intro a
    change ((leftUnitary (dB := dB) W).val * τ.m * (leftUnitary (dB := dB) W).valᴴ) (a, b₁) (a, b₂) = _
    simp only [leftUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hstep : ∀ x₂ : dA,
        (∑ y₂ : dB,
          (∑ x₁ : dA, ∑ y₁ : dB, W.val a x₁ * (if b₁ = y₁ then (1 : ℂ) else 0) * τ.m (x₁, y₁) (x₂, y₂)) *
            star (W.val a x₂ * (if b₂ = y₂ then (1 : ℂ) else 0))) =
        ∑ x₁ : dA, star (W.val a x₂) * W.val a x₁ * τ.m (x₁, b₁) (x₂, b₂) := by
      intro x₂
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp; ring
        · intro y₁ _ hy₁; simp [Ne.symm hy₁]
        · simp
      · intro y₂ _ hy₂; simp [Ne.symm hy₂]
      · simp
    simp_rw [hstep]
    exact Finset.sum_comm
  change ∑ a : dA, ((CPTPMap.ofUnitary (leftUnitary (dB := dB) W)) τ).m (a, b₁) (a, b₂) =
    ∑ a : dA, τ.m (a, b₁) (a, b₂)
  simp_rw [hent]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ x₂ : dA, (∑ a : dA, star (W.val a x₂) * W.val a x₁ * τ.m (x₁, b₁) (x₂, b₂)) =
      (if x₂ = x₁ then (1 : ℂ) else 0) * τ.m (x₁, b₁) (x₂, b₂) := by
    intro x₂
    rw [← Finset.sum_mul]
    congr 1
    have h := congrFun (congrFun hW x₂) x₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hinner]
  rw [Finset.sum_eq_single x₁]
  · simp
  · intro x₂ _ hx₂; simp [hx₂]
  · simp

theorem star_leftUnitary (U : 𝐔[dA]) :
    star (leftUnitary (dB := dB) U) = leftUnitary (dB := dB) (star U) := by
  apply Subtype.ext
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  change (leftUnitary (dB := dB) U).valᴴ (x₁, y₁) (x₂, y₂) =
    Matrix.kroneckerMap (· * ·) (U.valᴴ) (1 : Matrix dB dB ℂ) (x₁, y₁) (x₂, y₂)
  simp only [leftUnitary, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, star_mul']
  by_cases hy : y₁ = y₂
  · subst hy; simp
  · simp [hy, Ne.symm hy]

theorem traceLeft_dephaseLeft (τ : MState (dA × dB)) :
    (dephaseLeft τ).traceLeft = τ.traceLeft := by
  apply MState.ext_m
  ext b₁ b₂
  simp only [MState.traceLeft, MState.m, HermitianMat.traceLeft, Matrix.traceLeft,
    HermitianMat.mat_mk, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (dephaseLeftCPTP.map τ.m) (a, b₁) (a, b₂) = τ.m (a, b₁) (a, b₂)
  rw [dephaseLeftCPTP_map_apply]; simp

theorem pinchLeft_eq_conj_dephaseLeft (U : 𝐔[dA]) (ρ : MState (dA × dB)) :
    pinchLeft U ρ =
      (CPTPMap.ofUnitary (leftUnitary (dB := dB) U))
        (dephaseLeft ((CPTPMap.ofUnitary (star (leftUnitary (dB := dB) U))) ρ)) := rfl

/-- **Unconditional DPI Induction Step for `pinchLeftCPTP U`** (Eqs. (B9)–(B15), (C12)–(C17)):
For any bipartite states `ρ, σ : MState (dA × dB)` and any orthonormal basis `U : 𝐔[dA]`:
if `𝐃(ρ ‖ σ) ≠ ⊤`, then `𝐃(ρ ‖ pinchLeft U σ) ≠ ⊤` and
`𝐃(ρ ‖ pinchLeft U σ).toReal ≤ 𝐃(ρ ‖ σ).toReal + Sᵥₙ (pinchLeft U ρ) - Sᵥₙ ρ`. -/
theorem pinchLeft_relEnt_step (U : 𝐔[dA]) (ρ σ : MState (dA × dB))
    (hfin : 𝐃(ρ‖σ) ≠ ⊤) :
    𝐃(ρ‖pinchLeft U σ) ≠ ⊤ ∧
    (𝐃(ρ‖pinchLeft U σ)).toReal ≤
      (𝐃(ρ‖σ)).toReal + Sᵥₙ (pinchLeft U ρ) - Sᵥₙ ρ := by
  let V : 𝐔[dA × dB] := leftUnitary U
  let ρ' : MState (dA × dB) := (CPTPMap.ofUnitary (star V)) ρ
  let σ' : MState (dA × dB) := (CPTPMap.ofUnitary (star V)) σ
  have hDPI : 𝐃(dephaseLeft ρ'‖dephaseLeft σ') ≤ 𝐃(ρ'‖σ') := by
    simpa [qRelativeEnt] using sandwichedRenyiEntropy_DPI (le_refl 1) ρ' σ' (dephaseLeftCPTP (dA := dA) (dB := dB))
  have hD_inv : 𝐃(ρ'‖σ') = 𝐃(ρ‖σ) := qRelativeEnt_ofUnitary (star V) ρ σ
  have hfin_e : 𝐃(dephaseLeft ρ'‖dephaseLeft σ') ≠ ⊤ :=
    ne_top_of_le_ne_top (hD_inv ▸ hfin) hDPI
  obtain ⟨hfin_ρ', heq_ρ'⟩ := dephaseLeft_relEnt_eq ρ' σ' hfin_e
  have hD_lift : 𝐃(ρ‖pinchLeft U σ) = 𝐃(ρ'‖dephaseLeft σ') := by
    rw [pinchLeft_eq_conj_dephaseLeft, ← qRelativeEnt_ofUnitary V ρ' (dephaseLeft σ')]
    congr 1
    apply MState.ext_m
    symm
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    change V.val * (V.valᴴ * ρ.m * V.valᴴᴴ) * V.valᴴ = ρ.m
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc V.valᴴ ρ.m V.val,
      ← Matrix.mul_assoc V.val V.valᴴ, hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hS_ρ' : Sᵥₙ ρ' = Sᵥₙ ρ := by simp [ρ', CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  have hS_Eρ' : Sᵥₙ (dephaseLeft ρ') = Sᵥₙ (pinchLeft U ρ) := by
    rw [pinchLeft_eq_conj_dephaseLeft]
    simp [ρ', V, CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  refine ⟨hD_lift ▸ hfin_ρ', ?_⟩
  rw [hD_lift, heq_ρ', hS_ρ', hS_Eρ']
  have hDPI_real : (𝐃(dephaseLeft ρ'‖dephaseLeft σ')).toReal ≤ (𝐃(ρ‖σ)).toReal := by
    rw [← hD_inv]
    exact ENNReal.toReal_mono (hD_inv ▸ hfin) hDPI
  linarith

/-- **Eq. (10) & Eq. (C11) (Initial Relative Entropy Identity)**:
`𝐃(ρ ‖ pinchLeft U ρ) ≠ ⊤` and
`𝐃(ρ ‖ pinchLeft U ρ).toReal = Sᵥₙ (pinchLeft U ρ) - Sᵥₙ ρ = qConditionalEnt (pinchLeft U ρ) - qConditionalEnt ρ`. -/
theorem pinchLeft_relEnt_init_eqC11 (U : 𝐔[dA]) (ρ : MState (dA × dB)) :
    𝐃(ρ‖pinchLeft U ρ) ≠ ⊤ ∧
    (𝐃(ρ‖pinchLeft U ρ)).toReal = Sᵥₙ (pinchLeft U ρ) - Sᵥₙ ρ ∧
    (pinchLeft U ρ).traceLeft = ρ.traceLeft := by
  let V : 𝐔[dA × dB] := leftUnitary U
  let ρ' : MState (dA × dB) := (CPTPMap.ofUnitary (star V)) ρ
  have hself : 𝐃(dephaseLeft ρ'‖dephaseLeft ρ') = 0 := qRelEntropy_self _
  obtain ⟨hfin_ρ', heq_ρ'⟩ := dephaseLeft_relEnt_eq ρ' ρ' (by rw [hself]; simp)
  have hD_lift : 𝐃(ρ‖pinchLeft U ρ) = 𝐃(ρ'‖dephaseLeft ρ') := by
    rw [pinchLeft_eq_conj_dephaseLeft, ← qRelativeEnt_ofUnitary V ρ' (dephaseLeft ρ')]
    congr 1
    apply MState.ext_m
    symm
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    change V.val * (V.valᴴ * ρ.m * V.valᴴᴴ) * V.valᴴ = ρ.m
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc V.valᴴ ρ.m V.val,
      ← Matrix.mul_assoc V.val V.valᴴ, hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hS_ρ' : Sᵥₙ ρ' = Sᵥₙ ρ := by simp [ρ', CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  have hS_Eρ' : Sᵥₙ (dephaseLeft ρ') = Sᵥₙ (pinchLeft U ρ) := by
    rw [pinchLeft_eq_conj_dephaseLeft]
    simp [ρ', V, CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  refine ⟨hD_lift ▸ hfin_ρ', ?_, ?_⟩
  · rw [hD_lift, heq_ρ', hself, ENNReal.toReal_zero, zero_add, hS_ρ', hS_Eρ']
  · rw [pinchLeft_eq_conj_dephaseLeft, traceLeft_ofUnitary_leftUnitary, traceLeft_dephaseLeft,
      star_leftUnitary, traceLeft_ofUnitary_leftUnitary]

/-!
## Section 4: Iterated Pinching Chain, Overlap Bound `b`, Theorem 3, Theorem 2, Corollaries 1–2
-/

/-- Iterated left-pinching state `σ_k = Δ_{U_k}(⋯ Δ_{U_0}(ρ) ⋯)` for `k : ℕ`, defined on a
list/family of bases `Us : Fin (n + 1) → 𝐔[dA]`. -/
def iterPinchLeft : ∀ {n : ℕ}, (Fin (n + 1) → 𝐔[dA]) → MState (dA × dB) → MState (dA × dB)
  | 0, Us, ρ => pinchLeft (Us 0) ρ
  | n + 1, Us, ρ =>
      pinchLeft (Us (Fin.last (n + 1))) (iterPinchLeft (fun i => Us i.castSucc) ρ)

/-- **Lemma 2 (Eq. (C18))**: For any bipartite state `ρ : MState (dA × dB)` and any `n + 1`
projective measurements `Us : Fin (n + 1) → 𝐔[dA]` on `A`:
`𝐃(ρ ‖ iterPinchLeft Us ρ) ≠ ⊤` and
`𝐃(ρ ‖ iterPinchLeft Us ρ).toReal ≤ ∑ m, (qConditionalEnt (pinchLeft (Us m) ρ) - qConditionalEnt ρ)`. -/
theorem lemma2_bipartite_relEnt_chain_eqC18 :
    ∀ {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (ρ : MState (dA × dB)),
      𝐃(ρ‖iterPinchLeft Us ρ) ≠ ⊤ ∧
      (𝐃(ρ‖iterPinchLeft Us ρ)).toReal ≤
        ∑ m : Fin (n + 1), (qConditionalEnt (pinchLeft (Us m) ρ) - qConditionalEnt ρ)
  | 0, Us, ρ => by
      obtain ⟨hfin, heq, htr⟩ := pinchLeft_relEnt_init_eqC11 (Us 0) ρ
      refine ⟨hfin, ?_⟩
      change (𝐃(ρ‖pinchLeft (Us 0) ρ)).toReal ≤ _
      rw [Fin.sum_univ_one]
      unfold qConditionalEnt
      rw [htr]
      linarith
  | n + 1, Us, ρ => by
      obtain ⟨hfin_prev, hle_prev⟩ := lemma2_bipartite_relEnt_chain_eqC18 (fun i => Us i.castSucc) ρ
      obtain ⟨hfin_step, hle_step⟩ :=
        pinchLeft_relEnt_step (Us (Fin.last (n + 1))) ρ (iterPinchLeft (fun i => Us i.castSucc) ρ) hfin_prev
      have htr_last := (pinchLeft_relEnt_init_eqC11 (Us (Fin.last (n + 1))) ρ).2.2
      refine ⟨hfin_step, ?_⟩
      change (𝐃(ρ‖pinchLeft (Us (Fin.last (n + 1))) (iterPinchLeft (fun i => Us i.castSucc) ρ))).toReal ≤ _
      rw [Fin.sum_univ_castSucc]
      have hcond : qConditionalEnt (pinchLeft (Us (Fin.last (n + 1))) ρ) - qConditionalEnt ρ =
          Sᵥₙ (pinchLeft (Us (Fin.last (n + 1))) ρ) - Sᵥₙ ρ := by
        unfold qConditionalEnt; rw [htr_last]; ring
      rw [hcond]
      linarith

/-- Recursive weight vector `w_n(j)` satisfying
`w_0(i) = 1` (bound after 1 basis), `w_1(j) = max_i c(u^0_i, u^1_j)`, and
`w_{n+1}(j) = ∑_k w_n(k) c(u^n_k, u^{n+1}_j)`.
Equivalently, `w_n(i_n) = ∑_{i_1, …, i_{n-1}} (max_{i_0} c(u^0_{i_0}, u^1_{i_1})) c(u^1_{i_1}, u^2_{i_2}) ⋯ c(u^{n-1}_{i_{n-1}}, u^n_{i_n})`,
matching Eq. (8) of Liu–Mu–Fan (2015) verbatim! -/
def chainWeight [Nonempty dA] : ∀ {n : ℕ}, (Fin (n + 1) → 𝐔[dA]) → dA → ℝ
  | 0, _, _ => 1
  | 1, Us, j =>
      (Finset.univ : Finset dA).sup' Finset.univ_nonempty fun i => overlapSq (Us 0) (Us 1) i j
  | n + 2, Us, j =>
      ∑ k : dA,
        chainWeight (n := n + 1) (fun i => Us i.castSucc) k *
          overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j

/-- **Eq. (8)**: The Liu–Mu–Fan multi-measurement overlap constant
`b(Us) = max_j chainWeight Us j`. -/
def multiOverlapBound [Nonempty dA] {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) : ℝ :=
  (Finset.univ : Finset dA).sup' Finset.univ_nonempty (chainWeight Us)

theorem chainWeight_nonneg [Nonempty dA] :
    ∀ {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (j : dA), 0 ≤ chainWeight Us j
  | 0, _, _ => zero_le_one
  | 1, Us, j => by
      obtain ⟨i₀⟩ := (inferInstance : Nonempty dA)
      exact le_trans (overlapSq_nonneg (Us 0) (Us 1) i₀ j)
        (Finset.le_sup' (f := fun i => overlapSq (Us 0) (Us 1) i j) (Finset.mem_univ i₀))
  | n + 2, Us, j =>
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (chainWeight_nonneg (fun i => Us i.castSucc) k) (overlapSq_nonneg _ _ k j)

theorem chainWeight_le_one [Nonempty dA] :
    ∀ {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (j : dA), chainWeight Us j ≤ 1
  | 0, _, _ => le_rfl
  | 1, Us, j =>
      Finset.sup'_le Finset.univ_nonempty _ fun i _ => overlapSq_le_one (Us 0) (Us 1) i j
  | n + 2, Us, j => by
      calc ∑ k : dA, chainWeight (fun i => Us i.castSucc) k *
              overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j
          ≤ ∑ k : dA, 1 * overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (chainWeight_le_one (fun i => Us i.castSucc) k)
                (overlapSq_nonneg _ _ k j)
        _ = 1 := by simp [overlapSq_sum_left]

theorem multiOverlapBound_le_one [Nonempty dA] {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) :
    multiOverlapBound Us ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun j _ => chainWeight_le_one Us j

/-- Action of `pinchLeftCPTP V` on any basis-`U` block-diagonal PSD operator
`∑_i |u_i⟩⟨u_i| ⊗ τ_i` yields `∑_j |v_j⟩⟨v_j| ⊗ (∑_i c(u_i, v_j) τ_i)`.
In particular, if `σ ≤ (U ⊗ I) (∑_i |i⟩⟨i| ⊗ (w_i • ρ_B)) (Uᴴ ⊗ I)`, then
`pinchLeftCPTP V σ ≤ (V ⊗ I) (∑_j |j⟩⟨j| ⊗ ((∑_i w_i c(u_i, v_j)) • ρ_B)) (Vᴴ ⊗ I)`! -/
def weightedBasisTensor (U : 𝐔[dA]) (w : dA → ℝ) (ρB : MState dB) :
    HermitianMat (dA × dB) ℂ :=
  (HermitianMat.diagonal ℂ w ⊗ₖ ρB.M).conj (leftUnitary U).val

theorem conj_le_conj_herm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) {X Y : HermitianMat n ℂ} (h : X ≤ Y) :
    X.conj B ≤ Y.conj B := by
  rw [HermitianMat.le_iff]
  have hpos : (Y - X).mat.PosSemidef := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr h)
  have hsub : (Y.conj B - X.conj B).mat = B * (Y - X).mat * Bᴴ := by
    simp [HermitianMat.conj_apply_mat, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  simpa using hpos.mul_mul_conjTranspose_same B

theorem pinchLeftCPTP_mono_M (U : 𝐔[dA]) (A B : HermitianMat (dA × dB) ℂ) (h : A ≤ B) :
    ((pinchLeftCPTP (dB := dB) U).map B.mat - (pinchLeftCPTP (dB := dB) U).map A.mat).PosSemidef := by
  have hpos : (B - A).mat.PosSemidef := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr h)
  have hmap_pos : ((pinchLeftCPTP (dB := dB) U).map (B - A).mat).PosSemidef :=
    (pinchLeftCPTP (dB := dB) U).pos hpos
  simpa [map_sub] using hmap_pos

/-- Matrix-level helper: `pinchLeftCPTP V` maps `weightedBasisTensor U w ρB` to
`weightedBasisTensor V (fun j => ∑ i, w i * overlapSq U V i j) ρB`. -/
theorem pinchLeftCPTP_weightedBasisTensor (U V : 𝐔[dA]) (w : dA → ℝ) (ρB : MState dB) :
    (pinchLeftCPTP (dB := dB) V).map (weightedBasisTensor U w ρB).mat =
      (weightedBasisTensor V (fun j => ∑ i : dA, w i * overlapSq U V i j) ρB).mat := by
  have hmap : ∀ X : Matrix (dA × dB) (dA × dB) ℂ,
      (pinchLeftCPTP (dB := dB) V).map X =
        (leftUnitary (dB := dB) V).val *
          (dephaseLeftCPTP.map ((leftUnitary (dB := dB) V).valᴴ * X * (leftUnitary (dB := dB) V).val)) *
          (leftUnitary (dB := dB) V).valᴴ := by
    intro X
    change (leftUnitary (dB := dB) V).val *
        (dephaseLeftCPTP.map ((star (leftUnitary (dB := dB) V)).val * X * (star (leftUnitary (dB := dB) V)).valᴴ)) *
        (leftUnitary (dB := dB) V).valᴴ = _
    simp [Matrix.star_eq_conjTranspose]
  rw [hmap]
  simp only [weightedBasisTensor, HermitianMat.conj_apply_mat]
  congr 1; congr 1
  have hinner :
      (leftUnitary (dB := dB) V).valᴴ *
        ((leftUnitary U).val * (HermitianMat.diagonal ℂ w ⊗ₖ ρB.M).mat * (leftUnitary U).valᴴ) *
        (leftUnitary (dB := dB) V).val =
      Matrix.kroneckerMap (· * ·)
        (V.valᴴ * U.val * Matrix.diagonal (fun i => (w i : ℂ)) * U.valᴴ * V.val) ρB.m := by
    simp only [leftUnitary, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
      Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rfl
  rw [hinner]
  ext ⟨j₁, b₁⟩ ⟨j₂, b₂⟩
  rw [dephaseLeftCPTP_map_apply]
  simp only [HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply]
  split_ifs with hj
  · subst hj
    congr 1
    let C : Matrix dA dA ℂ := V.valᴴ * U.val
    change (C * Matrix.diagonal (fun i => (w i : ℂ)) * U.valᴴ * V.val) j₁ j₁ = _
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    have h1 : ∀ x : dA,
        (∑ y : dA, (∑ z : dA, C j₁ z * (if z = y then (w z : ℂ) else 0)) *
          U.valᴴ y x) * V.val x j₁ =
        ∑ i : dA, (w i : ℂ) * C j₁ i * U.valᴴ i x * V.val x j₁ := by
      intro x
      have h2 : ∀ y : dA,
          (∑ z : dA, C j₁ z * (if z = y then (w z : ℂ) else 0)) =
            C j₁ y * (w y : ℂ) := by
        intro y
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hz; simp [hz]
        · simp
      simp_rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hUV : (∑ x : dA, (w i : ℂ) * C j₁ i * U.valᴴ i x * V.val x j₁) =
        (w i : ℂ) * (C j₁ i * (U.valᴴ * V.val) i j₁) := by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hUV]
    congr 1
    have hconj : C j₁ i = star ((U.valᴴ * V.val) i j₁) := by
      have h := congrFun (congrFun (Matrix.conjTranspose_mul U.valᴴ V.val) j₁) i
      simpa [C, Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rfl
  · simp

/-- Monotonicity of `iterPinchLeft` in Loewner order against `weightedBasisTensor`:
`iterPinchLeft Us ρ ≤ weightedBasisTensor (Us (Fin.last n)) (chainWeight Us) ρ.traceLeft`! -/
theorem iterPinchLeft_le_weightedBasisTensor [Nonempty dA] :
    ∀ {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (ρ : MState (dA × dB)),
      (iterPinchLeft Us ρ).M ≤ weightedBasisTensor (Us (Fin.last n)) (chainWeight Us) ρ.traceLeft
  | 0, Us, ρ => by
      -- Conjugate both sides by `star (leftUnitary (Us 0))`:
      -- LHS becomes `dephaseLeft ρ'`, RHS becomes `1 ⊗ ρ'.traceLeft = 1 ⊗ ρ.traceLeft`.
      let V : 𝐔[dA × dB] := leftUnitary (Us 0)
      let ρ' : MState (dA × dB) := (CPTPMap.ofUnitary (star V)) ρ
      have htr_eq : ρ'.traceLeft = ρ.traceLeft := by
        change ((CPTPMap.ofUnitary (star V)) ρ).traceLeft = ρ.traceLeft
        rw [show star V = leftUnitary (dB := dB) (star (Us 0)) from star_leftUnitary (Us 0),
          traceLeft_ofUnitary_leftUnitary]
      change (pinchLeft (Us 0) ρ).M ≤ weightedBasisTensor (Us 0) (fun _ => 1) ρ.traceLeft
      rw [pinchLeft_eq_conj_dephaseLeft]
      change (dephaseLeft ρ').M.conj V.val ≤ (HermitianMat.diagonal ℂ (fun _ : dA => (1 : ℝ)) ⊗ₖ ρ.traceLeft.M).conj V.val
      apply conj_le_conj_herm
      rw [← htr_eq, HermitianMat.le_iff]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨((HermitianMat.diagonal ℂ (fun _ : dA => (1 : ℝ)) ⊗ₖ ρ'.traceLeft.M) - (dephaseLeft ρ').M).H, fun w => ?_⟩
      -- Quadratic form equals `∑ a : dA, ∑ k ≠ a, star (w_a) ⬝ᵥ block_k *ᵥ w_a ≥ 0`!
      have hquad : star w ⬝ᵥ
          ((HermitianMat.diagonal ℂ (fun _ : dA => (1 : ℝ)) ⊗ₖ ρ'.traceLeft.M) - (dephaseLeft ρ').M).mat.mulVec w =
          ∑ a : dA, ∑ k ∈ Finset.univ.erase a,
            star (fun p : dA × dB => if p.1 = k then w (a, p.2) else 0) ⬝ᵥ
              ρ'.m.mulVec (fun p : dA × dB => if p.1 = k then w (a, p.2) else 0) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, HermitianMat.mat_sub, Matrix.sub_apply,
          HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hL :
            (∑ b₁ : dB, star (w (a, b₁)) *
              ∑ a₂ : dA, ∑ b₂ : dB,
                ((if a = a₂ then (1 : ℂ) else 0) * ρ'.traceLeft.m b₁ b₂ -
                  (dephaseLeft ρ').m (a, b₁) (a₂, b₂)) * w (a₂, b₂)) =
            ∑ b₁ : dB, star (w (a, b₁)) *
              ∑ b₂ : dB, (∑ k ∈ Finset.univ.erase a, ρ'.m (k, b₁) (k, b₂)) * w (a, b₂) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          congr 1
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun b₂ _ => ?_
            change ((if a = a then (1 : ℂ) else 0) * ρ'.traceLeft.m b₁ b₂ -
              (dephaseLeftCPTP.map ρ'.m) (a, b₁) (a, b₂)) * w (a, b₂) = _
            rw [dephaseLeftCPTP_map_apply]
            simp only [↓reduceIte, one_mul]
            congr 1
            have htr : ρ'.traceLeft.m b₁ b₂ = ∑ k : dA, ρ'.m (k, b₁) (k, b₂) := rfl
            rw [htr, ← Finset.add_sum_erase Finset.univ (fun k : dA => ρ'.m (k, b₁) (k, b₂))
              (Finset.mem_univ a)]
            ring
          · intro a₂ _ ha₂
            refine Finset.sum_eq_zero fun b₂ _ => ?_
            change ((if a = a₂ then (1 : ℂ) else 0) * ρ'.traceLeft.m b₁ b₂ -
              (dephaseLeftCPTP.map ρ'.m) (a, b₁) (a₂, b₂)) * w (a₂, b₂) = 0
            rw [dephaseLeftCPTP_map_apply]; simp [Ne.symm ha₂]
          · simp
        have hR :
            (∑ k ∈ Finset.univ.erase a,
              ∑ x₁ : dA, ∑ b₁ : dB,
                star (if x₁ = k then w (a, b₁) else 0) *
                  ∑ x₂ : dA, ∑ b₂ : dB,
                    ρ'.m (x₁, b₁) (x₂, b₂) * (if x₂ = k then w (a, b₂) else 0)) =
            ∑ b₁ : dB, star (w (a, b₁)) *
              ∑ b₂ : dB, (∑ k ∈ Finset.univ.erase a, ρ'.m (k, b₁) (k, b₂)) * w (a, b₂) := by
          have hstep : ∀ k ∈ Finset.univ.erase a,
              (∑ x₁ : dA, ∑ b₁ : dB,
                star (if x₁ = k then w (a, b₁) else 0) *
                  ∑ x₂ : dA, ∑ b₂ : dB,
                    ρ'.m (x₁, b₁) (x₂, b₂) * (if x₂ = k then w (a, b₂) else 0)) =
              ∑ b₁ : dB, ∑ b₂ : dB, star (w (a, b₁)) * (ρ'.m (k, b₁) (k, b₂) * w (a, b₂)) := by
            intro k _
            rw [Finset.sum_eq_single k]
            · refine Finset.sum_congr rfl fun b₁ _ => ?_
              simp only [↓reduceIte, Finset.mul_sum]
              rw [Finset.sum_eq_single k]
              · refine Finset.sum_congr rfl fun b₂ _ => by simp
              · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hx₂]
              · simp
            · intro x₁ _ hx₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hx₁]
            · simp
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        simpa [MState.m, Complex.ofReal_one] using hL.trans hR.symm
      rw [hquad]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ'.psd).2 _
  | 1, Us, ρ => by
      -- For `n = 1`: `pinchLeft (Us 1) (pinchLeft (Us 0) ρ)` has diagonal block `j` in basis `Us 1`
      -- equal to `∑ i, c(u^0_i, u^1_j) • block_i(ρ') ≤ (max_i c(u^0_i, u^1_j)) • (∑ i, block_i(ρ')) = w_1(j) • ρ_B`!
      let U0 := Us 0
      let U1 := Us 1
      let V0 : 𝐔[dA × dB] := leftUnitary U0
      let V1 : 𝐔[dA × dB] := leftUnitary U1
      let ρ' : MState (dA × dB) := (CPTPMap.ofUnitary (star V0)) ρ
      have htr_eq : ρ'.traceLeft = ρ.traceLeft := by
        change ((CPTPMap.ofUnitary (star V0)) ρ).traceLeft = ρ.traceLeft
        rw [show star V0 = leftUnitary (dB := dB) (star U0) from star_leftUnitary U0,
          traceLeft_ofUnitary_leftUnitary]
      change (pinchLeft U1 (pinchLeft U0 ρ)).M ≤
        weightedBasisTensor U1 (chainWeight Us) ρ.traceLeft
      rw [pinchLeft_eq_conj_dephaseLeft U1]
      change (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).M.conj V1.val ≤
        (HermitianMat.diagonal ℂ (chainWeight Us) ⊗ₖ ρ.traceLeft.M).conj V1.val
      apply conj_le_conj_herm
      rw [← htr_eq, HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨((HermitianMat.diagonal ℂ (chainWeight Us) ⊗ₖ ρ'.traceLeft.M) -
          (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).M).H, fun w => ?_⟩
      -- Explicit block-entry formula for `dephaseLeftCPTP ((V1ᴴ) (pinchLeft U0 ρ))`:
      have hentry : ∀ (j : dA) (b₁ b₂ : dB),
          (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).m (j, b₁) (j, b₂) =
            ∑ i : dA, (overlapSq U0 U1 i j : ℂ) * ρ'.m (i, b₁) (i, b₂) := by
        intro j b₁ b₂
        change (dephaseLeftCPTP.map (((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ)).m)) (j, b₁) (j, b₂) = _
        rw [dephaseLeftCPTP_map_apply]
        simp only [↓reduceIte, pinchLeft_eq_conj_dephaseLeft U0]
        change (V1.valᴴ * (V0.val * (dephaseLeft ρ').m * V0.valᴴ) * V1.valᴴᴴ) (j, b₁) (j, b₂) = _
        let C : Matrix dA dA ℂ := U1.valᴴ * U0.val
        have hre : V1.valᴴ * (V0.val * (dephaseLeft ρ').m * V0.valᴴ) * V1.valᴴᴴ =
            (V1.valᴴ * V0.val) * (dephaseLeft ρ').m * (V1.valᴴ * V0.val)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have hW : V1.valᴴ * V0.val =
            Matrix.kroneckerMap (· * ·) C (1 : Matrix dB dB ℂ) := by
          simp only [C, V0, V1, leftUnitary, Matrix.kroneckerMap_conjTranspose,
            Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [hre, hW]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        have hsum :
            (∑ x₂ : dA, ∑ y₂ : dB,
              (∑ x₁ : dA, ∑ y₁ : dB,
                C j x₁ * (if b₁ = y₁ then (1 : ℂ) else 0) *
                  (dephaseLeft ρ').m (x₁, y₁) (x₂, y₂)) *
                star (C j x₂ * (if b₂ = y₂ then (1 : ℂ) else 0))) =
            ∑ i : dA, (C j i * star (C j i)) * ρ'.m (i, b₁) (i, b₂) := by
          have h1 : ∀ x₂ : dA,
              (∑ y₂ : dB,
                (∑ x₁ : dA, ∑ y₁ : dB,
                  C j x₁ * (if b₁ = y₁ then (1 : ℂ) else 0) *
                    (dephaseLeft ρ').m (x₁, y₁) (x₂, y₂)) *
                  star (C j x₂ * (if b₂ = y₂ then (1 : ℂ) else 0))) =
              (C j x₂ * star (C j x₂)) * ρ'.m (x₂, b₁) (x₂, b₂) := by
            intro x₂
            rw [Finset.sum_eq_single b₂]
            · simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single x₂]
              · rw [Finset.sum_eq_single b₁]
                · change (C j x₂ * (if b₁ = b₁ then 1 else 0) *
                      (dephaseLeftCPTP.map ρ'.m) (x₂, b₁) (x₂, b₂)) * star (C j x₂) = _
                  rw [dephaseLeftCPTP_map_apply]; simp; ring
                · intro y₁ _ hy₁; simp [Ne.symm hy₁]
                · simp
              · intro x₁ _ hx₁
                refine Finset.sum_eq_zero fun y₁ _ => ?_
                change C j x₁ * (if b₁ = y₁ then 1 else 0) *
                    (dephaseLeftCPTP.map ρ'.m) (x₁, y₁) (x₂, b₂) = 0
                rw [dephaseLeftCPTP_map_apply]; simp [hx₁]
              · simp
            · intro y₂ _ hy₂; simp [Ne.symm hy₂]
            · simp
          simp_rw [h1]
        rw [hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hconj : C j i = star ((U0.valᴴ * U1.val) i j) := by
          have h := congrFun (congrFun (Matrix.conjTranspose_mul U0.valᴴ U1.val) j) i
          simpa [C, Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h.symm
        rw [hconj, star_star, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rfl
      have hquad : star w ⬝ᵥ
          ((HermitianMat.diagonal ℂ (chainWeight Us) ⊗ₖ ρ'.traceLeft.M) -
            (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).M).mat.mulVec w =
          ∑ j : dA, ∑ i : dA,
            ((chainWeight Us j - overlapSq U0 U1 i j : ℝ) : ℂ) *
              (star (fun p : dA × dB => if p.1 = i then w (j, p.2) else 0) ⬝ᵥ
                ρ'.m.mulVec (fun p : dA × dB => if p.1 = i then w (j, p.2) else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, HermitianMat.mat_sub, Matrix.sub_apply,
          HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hL :
            (∑ b₁ : dB, star (w (j, b₁)) *
              ∑ j₂ : dA, ∑ b₂ : dB,
                ((if j = j₂ then (chainWeight Us j : ℂ) else 0) * ρ'.traceLeft.m b₁ b₂ -
                  (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).m (j, b₁) (j₂, b₂)) *
                  w (j₂, b₂)) =
            ∑ i : dA, ((chainWeight Us j - overlapSq U0 U1 i j : ℝ) : ℂ) *
              ∑ b₁ : dB, star (w (j, b₁)) * ∑ b₂ : dB, ρ'.m (i, b₁) (i, b₂) * w (j, b₂) := by
          have h1 :
              (∑ b₁ : dB, star (w (j, b₁)) *
                ∑ j₂ : dA, ∑ b₂ : dB,
                  ((if j = j₂ then (chainWeight Us j : ℂ) else 0) * ρ'.traceLeft.m b₁ b₂ -
                    (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).m (j, b₁) (j₂, b₂)) *
                    w (j₂, b₂)) =
              ∑ b₁ : dB, ∑ b₂ : dB, ∑ i : dA,
                ((chainWeight Us j - overlapSq U0 U1 i j : ℝ) : ℂ) *
                  (star (w (j, b₁)) * (ρ'.m (i, b₁) (i, b₂) * w (j, b₂))) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₂ _ => ?_
              simp only [↓reduceIte, hentry j b₁ b₂]
              have htr : ρ'.traceLeft.m b₁ b₂ = ∑ i : dA, ρ'.m (i, b₁) (i, b₂) := rfl
              rw [htr, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by push_cast; ring
            · intro j₂ _ hj₂
              refine Finset.sum_eq_zero fun b₂ _ => ?_
              have hz : (dephaseLeft ((CPTPMap.ofUnitary (star V1)) (pinchLeft U0 ρ))).m (j, b₁) (j₂, b₂) = 0 := by
                change (dephaseLeftCPTP.map _) (j, b₁) (j₂, b₂) = 0
                rw [dephaseLeftCPTP_map_apply]; simp [Ne.symm hj₂]
              rw [hz]; simp [Ne.symm hj₂]
            · simp
          rw [h1]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hR :
            (∑ i : dA, ((chainWeight Us j - overlapSq U0 U1 i j : ℝ) : ℂ) *
              ∑ x₁ : dA, ∑ b₁ : dB,
                star (if x₁ = i then w (j, b₁) else 0) *
                  ∑ x₂ : dA, ∑ b₂ : dB,
                    ρ'.m (x₁, b₁) (x₂, b₂) * (if x₂ = i then w (j, b₂) else 0)) =
            ∑ i : dA, ((chainWeight Us j - overlapSq U0 U1 i j : ℝ) : ℂ) *
              ∑ b₁ : dB, star (w (j, b₁)) * ∑ b₂ : dB, ρ'.m (i, b₁) (i, b₂) * w (j, b₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun b₁ _ => ?_
            simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun b₂ _ => by simp
            · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hx₂]
            · simp
          · intro x₁ _ hx₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hx₁]
          · simp
        simpa [MState.m] using hL.trans hR.symm
      rw [hquad]
      refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
      have hcoeff : 0 ≤ chainWeight Us j - overlapSq U0 U1 i j := by
        have hle : overlapSq U0 U1 i j ≤ chainWeight Us j :=
          Finset.le_sup' (f := fun k => overlapSq U0 U1 k j) (Finset.mem_univ i)
        linarith
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ'.psd).2
        (fun p : dA × dB => if p.1 = i then w (j, p.2) else 0)
      rw [RCLike.nonneg_iff] at hq ⊢
      simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hq ⊢
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact ⟨mul_nonneg hcoeff hq.1, by rw [hq.2, mul_zero]⟩
  | n + 2, Us, ρ => by
      have ih := iterPinchLeft_le_weightedBasisTensor (n := n + 1) (fun i => Us i.castSucc) ρ
      have hmono := pinchLeftCPTP_mono_M (Us (Fin.last (n + 2))) _ _ ih
      have heq := pinchLeftCPTP_weightedBasisTensor
        (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2)))
        (chainWeight (n := n + 1) (fun i => Us i.castSucc)) ρ.traceLeft
      rw [HermitianMat.le_iff]
      change ((weightedBasisTensor (Us (Fin.last (n + 2))) (chainWeight Us) ρ.traceLeft).mat -
        (pinchLeft (Us (Fin.last (n + 2))) (iterPinchLeft (fun i => Us i.castSucc) ρ)).m).PosSemidef
      have h1 : (weightedBasisTensor (Us (Fin.last (n + 2))) (chainWeight Us) ρ.traceLeft).mat =
          (pinchLeftCPTP (Us (Fin.last (n + 2)))).map
            (weightedBasisTensor (Us (Fin.last (n + 1)).castSucc)
              (chainWeight (n := n + 1) (fun i => Us i.castSucc)) ρ.traceLeft).mat := heq.symm
      rw [h1]
      exact hmono

/-- **Theorem 3 (Eq. (19) — Quantum-Memory-Assisted Multi-Measurement EUR)**:
For any bipartite state `ρ_{AB} : MState (dA × dB)` and any `N = n + 1` projective
measurements `Us : Fin (n + 1) → 𝐔[dA]` on subsystem `A`:
`∑_{m=0}^n H(M_m | B) ≥ -log b(Us) + n · S(A | B)` (in nats and in bits). -/
theorem theorem3_memory_multi_eur_eq19 [Nonempty dA] {n : ℕ}
    (Us : Fin (n + 1) → 𝐔[dA]) (ρ : MState (dA × dB)) :
    -Real.log (multiOverlapBound Us) + (n : ℝ) * qConditionalEnt ρ ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) ∧
    (-Real.log (multiOverlapBound Us) + (n : ℝ) * qConditionalEnt ρ) / Real.log 2 ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) / Real.log 2 := by
  obtain ⟨hfin, hchain⟩ := lemma2_bipartite_relEnt_chain_eqC18 Us ρ
  set σ := iterPinchLeft Us ρ
  set b := multiOverlapBound Us
  -- Show `σ.M ≤ (b * |dA|) • (MState.uniform ⊗ᴹ ρ.traceLeft).M` from `iterPinchLeft_le_weightedBasisTensor`.
  let τ : MState (dA × dB) := MState.uniform ⊗ᴹ ρ.traceLeft
  have hunif_eq : (MState.uniform (d := dA)).M =
      ((Fintype.card dA : ℝ)⁻¹ : ℝ) • (1 : HermitianMat dA ℂ) := by
    have h1 : (MState.uniform (d := dA)).M =
        HermitianMat.diagonal ℂ (fun _ : dA => (Fintype.card dA : ℝ)⁻¹ * (1 : ℝ)) := by
      simp [MState.uniform, MState.ofClassical, ProbDistribution.uniform]
    rw [h1, HermitianMat.diagonal_mul]
    exact congrArg (((Fintype.card dA : ℝ)⁻¹ : ℝ) • ·) (HermitianMat.diagonal_one (n := dA) (𝕜 := ℂ))
  have hle_b : σ.M ≤ (b * (Fintype.card dA : ℝ)) • τ.M := by
    have h1 := iterPinchLeft_le_weightedBasisTensor Us ρ
    have h2 : weightedBasisTensor (Us (Fin.last n)) (chainWeight Us) ρ.traceLeft ≤
        (b * (Fintype.card dA : ℝ)) • τ.M := by
      have hunif_mat : (MState.uniform (d := dA)).m =
          (((Fintype.card dA : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix dA dA ℂ) := by
        have h := congrArg HermitianMat.mat hunif_eq
        rw [HermitianMat.mat_smul, HermitianMat.mat_one] at h
        exact h
      have hτ_conj : ((b * (Fintype.card dA : ℝ)) • τ.M) =
          (HermitianMat.diagonal ℂ (fun _ : dA => b) ⊗ₖ ρ.traceLeft.M).conj
            (leftUnitary (Us (Fin.last n))).val := by
        apply HermitianMat.ext
        have hdne : (Fintype.card dA : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := dA)).ne'
        have hU : (Us (Fin.last n)).val * (Us (Fin.last n)).valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (Us (Fin.last n)).2
        have hdiag_b : Matrix.diagonal (fun _ : dA => (b : ℂ)) = (b : ℂ) • (1 : Matrix dA dA ℂ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        change ((b * (Fintype.card dA : ℝ) : ℝ) : ℂ) •
            Matrix.kroneckerMap (· * ·) (MState.uniform (d := dA)).m ρ.traceLeft.m =
          (leftUnitary (Us (Fin.last n))).val *
            (HermitianMat.diagonal ℂ (fun _ : dA => b) ⊗ₖ ρ.traceLeft.M).mat *
            (leftUnitary (Us (Fin.last n))).valᴴ
        rw [hunif_mat]
        simp only [leftUnitary, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
          Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        change _ = Matrix.kroneckerMap (· * ·)
            ((Us (Fin.last n)).val * Matrix.diagonal (fun _ : dA => (b : ℂ)) * (Us (Fin.last n)).valᴴ)
            ρ.traceLeft.m
        rw [hdiag_b, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU,
          Matrix.smul_kronecker, Matrix.smul_kronecker, smul_smul]
        congr 1
        push_cast
        field_simp [hdne]
      rw [hτ_conj, weightedBasisTensor]
      apply conj_le_conj_herm
      rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨((HermitianMat.diagonal ℂ (fun _ : dA => b) ⊗ₖ ρ.traceLeft.M) -
          (HermitianMat.diagonal ℂ (chainWeight Us) ⊗ₖ ρ.traceLeft.M)).H, fun w => ?_⟩
      have hquad : star w ⬝ᵥ
          ((HermitianMat.diagonal ℂ (fun _ : dA => b) ⊗ₖ ρ.traceLeft.M) -
            (HermitianMat.diagonal ℂ (chainWeight Us) ⊗ₖ ρ.traceLeft.M)).mat.mulVec w =
          ∑ j : dA, ((b - chainWeight Us j : ℝ) : ℂ) *
            (star (fun y : dB => w (j, y)) ⬝ᵥ ρ.traceLeft.m.mulVec (fun y : dB => w (j, y))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, HermitianMat.mat_sub, Matrix.sub_apply,
          HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          simp only [↓reduceIte]
          change star (w (j, b₁)) *
              (((b : ℂ) * ρ.traceLeft.m b₁ b₂ - (chainWeight Us j : ℂ) * ρ.traceLeft.m b₁ b₂) *
                w (j, b₂)) =
            ((b - chainWeight Us j : ℝ) : ℂ) *
              (star (w (j, b₁)) * (ρ.traceLeft.m b₁ b₂ * w (j, b₂)))
          push_cast; ring
        · intro j₂ _ hj₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hj₂]
        · simp
      rw [hquad]
      refine Finset.sum_nonneg fun j _ => ?_
      have hcoeff : 0 ≤ b - chainWeight Us j :=
        sub_nonneg.mpr (Finset.le_sup' (f := chainWeight Us) (Finset.mem_univ j))
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.traceLeft.psd).2 (fun y => w (j, y))
      rw [RCLike.nonneg_iff] at hq ⊢
      simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hq ⊢
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact ⟨mul_nonneg hcoeff hq.1, by rw [hq.2, mul_zero]⟩
    exact le_trans h1 h2
  have hD_bound := qRelEntropy_le_add_of_le_smul ρ hle_b
  have hρ_le_dτ : ρ.traceRight.M ≤ (Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M := by
    have hunif : ((Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M) = 1 := by
      rw [hunif_eq, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_smul]
    rw [hunif]
    exact MState.le_one ρ.traceRight
  have hker_τ : τ.M.ker ≤ ρ.M.ker := by
    have hprod_le : (ρ.traceRight ⊗ᴹ ρ.traceLeft).M ≤ (Fintype.card dA : ℝ) • τ.M := by
      rw [HermitianMat.le_iff]
      have hdiff : ((Fintype.card dA : ℝ) • τ.M - (ρ.traceRight ⊗ᴹ ρ.traceLeft).M).mat =
          Matrix.kroneckerMap (· * ·)
            (((Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M - ρ.traceRight.M).mat)
            ρ.traceLeft.m := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [τ, MState.prod, MState.m, HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.kronecker_mat, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Complex.real_smul]
        ring
      rw [hdiff]
      -- Kronecker product of two PSD matrices `A = Sᴴ S`, `B = Tᴴ T` is `(S ⊗ T)ᴴ (S ⊗ T) ≥ 0`.
      have hA_nn : 0 ≤ (Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M - ρ.traceRight.M :=
        sub_nonneg.mpr hρ_le_dτ
      let S := (((Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M - ρ.traceRight.M) ^ (1 / 2 : ℝ)).mat
      let T := (ρ.traceLeft.M ^ (1 / 2 : ℝ)).mat
      have hS : Sᴴ * S = ((Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M - ρ.traceRight.M).mat := by
        rw [(((Fintype.card dA : ℝ) • (MState.uniform (d := dA)).M - ρ.traceRight.M) ^ (1 / 2 : ℝ)).H.eq]
        exact HermitianMat.pow_half_mul hA_nn
      have hT : Tᴴ * T = ρ.traceLeft.m := by
        rw [(ρ.traceLeft.M ^ (1 / 2 : ℝ)).H.eq]
        exact HermitianMat.pow_half_mul ρ.traceLeft.nonneg
      rw [← hS, ← hT, Matrix.mul_kronecker_mul, ← Matrix.kroneckerMap_conjTranspose]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hker1 : τ.M.ker ≤ (ρ.traceRight ⊗ᴹ ρ.traceLeft).M.ker :=
      HermitianMat.ker_le_of_le_smul (Nat.cast_pos.mpr Fintype.card_pos).ne'
        (ρ.traceRight ⊗ᴹ ρ.traceLeft).nonneg hprod_le
    have hker2 : (ρ.traceRight ⊗ᴹ ρ.traceLeft).M.ker ≤ ρ.M.ker := by
      have hmi := qMutualInfo_as_qRelativeEnt ρ
      by_contra hnot
      have htop : 𝐃(ρ‖ρ.traceRight ⊗ᴹ ρ.traceLeft) = ⊤ := qRelativeEnt_eq_top_iff.mpr hnot
      rw [htop] at hmi
      exact EReal.coe_ne_top (qMutualInfo ρ) hmi
    exact le_trans hker1 hker2
  have hD_τ_ne_top : 𝐃(ρ‖τ) ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker_τ
  have hD_τ_real : (𝐃(ρ‖τ)).toReal = Real.log (Fintype.card dA : ℝ) - qConditionalEnt ρ := by
    have hreal : (𝐃(ρ‖τ)).toReal = ⟪ρ.M, ρ.M.log⟫ - ⟪ρ.M, τ.M.log⟫ := by
      have h := congrArg EReal.toReal (qRelativeEnt_ker hker_τ)
      rw [EReal.toReal_coe, inner_sub_right, EReal.toReal_coe_ennreal] at h
      exact h
    have hd_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsupp_one : (1 : HermitianMat dA ℂ).supportProj = 1 := by
      rw [HermitianMat.supportProj_eq_cfc]
      simp
    have hsupp_unif : (MState.uniform (d := dA)).M.supportProj = 1 := by
      rw [hunif_eq, HermitianMat.supportProj_eq_cfc, ← HermitianMat.diagonal_one,
        ← HermitianMat.diagonal_mul, HermitianMat.cfc_diagonal]
      have hfn : ((fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘
          fun x : dA => (Fintype.card dA : ℝ)⁻¹ * (1 : dA → ℝ) x) = (1 : dA → ℝ) := by
        funext _; simp [inv_ne_zero hd_pos.ne']
      rw [hfn, HermitianMat.diagonal_one]
    have hlog_unif : (MState.uniform (d := dA)).M.log = (-Real.log (Fintype.card dA : ℝ)) • (1 : HermitianMat dA ℂ) := by
      rw [hunif_eq, HermitianMat.log_smul_of_pos (1 : HermitianMat dA ℂ) (inv_ne_zero hd_pos.ne'),
        HermitianMat.log_one, add_zero, Real.log_inv, hsupp_one]
    have hτlog : τ.M.log =
        (-Real.log (Fintype.card dA : ℝ)) • ((1 : HermitianMat dA ℂ) ⊗ₖ ρ.traceLeft.M.supportProj) +
          (1 : HermitianMat dA ℂ) ⊗ₖ ρ.traceLeft.M.log := by
      change (MState.uniform.M ⊗ₖ ρ.traceLeft.M).log = _
      rw [HermitianMat.log_kron_with_proj, hlog_unif, hsupp_unif]
      congr 1
      apply HermitianMat.ext
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, Complex.real_smul]
      ring
    have htr_left_inner : ∀ B : HermitianMat dB ℂ,
        ⟪ρ.M, (1 : HermitianMat dA ℂ) ⊗ₖ B⟫ = ⟪ρ.traceLeft.M, B⟫ := by
      intro B
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.kronecker_mat,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have h1 : ∀ a₁ : dA,
          (∑ a₂ : dA, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) *
            ((1 : Matrix dA dA ℂ) a₂ a₁ * B.mat b₂ b₁)) =
          ∑ b₂ : dB, ρ.m (a₁, b₁) (a₁, b₂) * B.mat b₂ b₁ := by
        intro a₁
        rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun b₂ _ => by simp
        · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [ha₂]
        · simp
      have h2 : (∑ a₁ : dA, ∑ a₂ : dA, ∑ b₂ : dB,
          ρ.m (a₁, b₁) (a₂, b₂) * ((1 : Matrix dA dA ℂ) a₂ a₁ * B.mat b₂ b₁)) =
          ∑ a₁ : dA, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₁, b₂) * B.mat b₂ b₁ :=
        Finset.sum_congr rfl fun a₁ _ => h1 a₁
      change (∑ a₁ : dA, ∑ a₂ : dA, ∑ b₂ : dB,
          ρ.m (a₁, b₁) (a₂, b₂) * ((1 : Matrix dA dA ℂ) a₂ a₁ * B.mat b₂ b₁)) = _
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      change (∑ a : dA, ρ.m (a, b₁) (a, b₂) * B.mat b₂ b₁) = (∑ a : dA, ρ.m (a, b₁) (a, b₂)) * B.mat b₂ b₁
      rw [Finset.sum_mul]
    rw [hreal, hτlog, inner_add_right, inner_smul_right, htr_left_inner, htr_left_inner,
      HermitianMat.inner_supportProj_of_ker_le le_rfl, ρ.traceLeft.tr, mul_one]
    have hS1 : ⟪ρ.M, ρ.M.log⟫ = -Sᵥₙ ρ := by
      rw [real_inner_comm]; linarith [Sᵥₙ_eq_neg_trace_log ρ]
    have hS2 : ⟪ρ.traceLeft.M, ρ.traceLeft.M.log⟫ = -Sᵥₙ ρ.traceLeft := by
      rw [real_inner_comm]; linarith [Sᵥₙ_eq_neg_trace_log ρ.traceLeft]
    rw [hS1, hS2]
    unfold qConditionalEnt; ring
  have hbd_ge_one : 1 ≤ b * (Fintype.card dA : ℝ) := by
    have hdiff_nn : 0 ≤ (b * (Fintype.card dA : ℝ)) • τ.M - σ.M := sub_nonneg.mpr hle_b
    have htr_nn : 0 ≤ ((b * (Fintype.card dA : ℝ)) • τ.M - σ.M).trace :=
      HermitianMat.trace_nonneg hdiff_nn
    rw [HermitianMat.trace_sub, HermitianMat.trace_smul, τ.tr, σ.tr, mul_one] at htr_nn
    linarith
  have hb_pos : 0 < b := by
    have hd : (0 : ℝ) < Fintype.card dA := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hlog_nn : 0 ≤ Real.log (b * (Fintype.card dA : ℝ)) := Real.log_nonneg hbd_ge_one
  have hD_real : (𝐃(ρ‖τ)).toReal ≤ (𝐃(ρ‖σ)).toReal + Real.log (b * (Fintype.card dA : ℝ)) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hD_bound
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog_nn] at h
    exact h
  have hlog_mul : Real.log (b * (Fintype.card dA : ℝ)) =
      Real.log b + Real.log (Fintype.card dA : ℝ) :=
    Real.log_mul hb_pos.ne' (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hnat : -Real.log b + (n : ℝ) * qConditionalEnt ρ ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) := by
    rw [hD_τ_real, hlog_mul] at hD_real
    have hsum_sub :
        ∑ m : Fin (n + 1), (qConditionalEnt (pinchLeft (Us m) ρ) - qConditionalEnt ρ) =
        (∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ)) -
          ((n : ℝ) + 1) * qConditionalEnt ρ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_sub] at hchain
    linarith
  refine ⟨hnat, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (-Real.log b + (n : ℝ) * qConditionalEnt ρ) / Real.log 2
      ≤ (∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ)) / Real.log 2 :=
        div_le_div_of_nonneg_right hnat hlog2.le
    _ = ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) / Real.log 2 :=
        Finset.sum_div ..

/-!
## Section 5: Theorem 2, Theorem 4 (`N = 3`), Corollary 1 (Eq. 13), and Corollary 2 (Eq. 21)
-/

/-- The von Neumann entropy of a diagonal density matrix equals the Shannon entropy of its
diagonal entries. -/
theorem Sᵥₙ_of_diagonal_M (ρ : MState d) (p : d → ℝ)
    (hdiag : ρ.M = HermitianMat.diagonal ℂ p) :
    Sᵥₙ ρ = ∑ i : d, Real.negMulLog (p i) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal]
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.diagonal_mat, Matrix.trace_diagonal,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem relabel_prodPUnit_m (ρ : MState dA) (x₁ x₂ : dA) :
    (ρ.relabel (Equiv.prodPUnit dA)).m (x₁, PUnit.unit) (x₂, PUnit.unit) = ρ.m x₁ x₂ := rfl

theorem leftUnitary_conj_prodPUnit_diag (U : 𝐔[dA]) (ρ : MState dA) (a : dA) :
    ((leftUnitary (dB := PUnit) U).valᴴ * (ρ.relabel (Equiv.prodPUnit dA)).m *
      (leftUnitary (dB := PUnit) U).val) (a, PUnit.unit) (a, PUnit.unit) =
      (U.valᴴ * ρ.m * U.val) a a := by
  simp only [leftUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit, ↓reduceIte, mul_one]
  rfl

/-- Embedding a single-system state `ρ : MState dA` into `dA × PUnit` preserves von Neumann
entropy and maps `pinchLeft U` to the classical measurement distribution `measProb U ρ`. -/
theorem pinchLeft_liftPUnit_Sᵥₙ (U : 𝐔[dA]) (ρ : MState dA) :
    let ρ' : MState (dA × PUnit) := ρ.relabel (Equiv.prodPUnit dA)
    Sᵥₙ (pinchLeft U ρ') = shannonMeasNat U ρ ∧
    qConditionalEnt ρ' = Sᵥₙ ρ ∧
    qConditionalEnt (pinchLeft U ρ') = shannonMeasNat U ρ := by
  intro ρ'
  have hSρ' : Sᵥₙ ρ' = Sᵥₙ ρ := Sᵥₙ_relabel ρ (Equiv.prodPUnit dA)
  have htr : Sᵥₙ ρ'.traceLeft = 0 := Sᵥₙ_unit_zero _
  have htr_p : Sᵥₙ (pinchLeft U ρ').traceLeft = 0 := Sᵥₙ_unit_zero _
  -- `dephaseLeft ((star (leftUnitary U)) ◃ ρ')` is diagonal with entries `measProb U ρ i`.
  let V : 𝐔[dA × PUnit] := leftUnitary U
  let τ : MState (dA × PUnit) := dephaseLeft ((CPTPMap.ofUnitary (star V)) ρ')
  have hS_pinch : Sᵥₙ (pinchLeft U ρ') = Sᵥₙ τ := by
    rw [pinchLeft_eq_conj_dephaseLeft]
    simp [τ, V, CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  have hτ_diag : τ.M = HermitianMat.diagonal ℂ (fun p : dA × PUnit => measProb U ρ p.1) := by
    apply HermitianMat.ext
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    cases u₁; cases u₂
    change (dephaseLeftCPTP.map (((CPTPMap.ofUnitary (star V)) ρ').m)) (a₁, PUnit.unit) (a₂, PUnit.unit) = _
    rw [dephaseLeftCPTP_map_apply, HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte]
      change (V.valᴴ * ρ'.m * V.valᴴᴴ) (a₁, PUnit.unit) (a₁, PUnit.unit) = (measProb U ρ a₁ : ℂ)
      rw [Matrix.conjTranspose_conjTranspose, leftUnitary_conj_prodPUnit_diag]
      unfold measProb
      have hH : (U.valᴴ * ρ.m * U.val).IsHermitian := by
        have hρH : ρ.mᴴ = ρ.m := ρ.M.H.eq
        have h : (U.valᴴ * ρ.m * U.val)ᴴ = U.valᴴ * ρ.m * U.val := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hρH]
        exact h
      have him : ((U.valᴴ * ρ.m * U.val) a₁ a₁).im = 0 := by
        have h := congrFun (congrFun hH a₁) a₁
        simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h
        exact h
      exact Complex.ext (by simp) (by simp [him])
    · simp [ha]
  have hSτ : Sᵥₙ τ = shannonMeasNat U ρ := by
    rw [Sᵥₙ_of_diagonal_M τ (fun p : dA × PUnit => measProb U ρ p.1) hτ_diag]
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, shannonMeasNat]
  refine ⟨hS_pinch.trans hSτ, ?_, ?_⟩
  · unfold qConditionalEnt; rw [hSρ', htr, sub_zero]
  · unfold qConditionalEnt; rw [hS_pinch, hSτ, htr_p, sub_zero]

/-- **Theorem 2 (Eqs. (7)–(8) of Liu–Mu–Fan 2015)**:
For any finite-dimensional state `ρ : MState d` and `N = n + 1` projective measurements
`Us : Fin (n + 1) → 𝐔[d]`,
`∑_{m=0}^n H(M_m) ≥ -log b + n S(ρ)`,
in both natural-log and base-2 (bit) units, where `b = multiOverlapBound Us`. -/
theorem theorem2_multi_shannon_eur_eq7 [Nonempty d] {n : ℕ}
    (Us : Fin (n + 1) → 𝐔[d]) (ρ : MState d) :
    -Real.log (multiOverlapBound Us) + (n : ℝ) * Sᵥₙ ρ ≤
      ∑ m : Fin (n + 1), shannonMeasNat (Us m) ρ ∧
    (-Real.log (multiOverlapBound Us) + (n : ℝ) * Sᵥₙ ρ) / Real.log 2 ≤
      ∑ m : Fin (n + 1), shannonMeasBits (Us m) ρ := by
  let ρ' : MState (d × PUnit) := ρ.relabel (Equiv.prodPUnit d)
  have h3 := (theorem3_memory_multi_eur_eq19 Us ρ').1
  have hqρ : qConditionalEnt ρ' = Sᵥₙ ρ := (pinchLeft_liftPUnit_Sᵥₙ (Us 0) ρ).2.1
  have hqm : ∀ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ') = shannonMeasNat (Us m) ρ :=
    fun m => (pinchLeft_liftPUnit_Sᵥₙ (Us m) ρ).2.2
  rw [hqρ] at h3
  have hsum : (∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ')) =
      ∑ m : Fin (n + 1), shannonMeasNat (Us m) ρ :=
    Finset.sum_congr rfl fun m _ => hqm m
  rw [hsum] at h3
  refine ⟨h3, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (-Real.log (multiOverlapBound Us) + (n : ℝ) * Sᵥₙ ρ) / Real.log 2
      ≤ (∑ m : Fin (n + 1), shannonMeasNat (Us m) ρ) / Real.log 2 :=
        div_le_div_of_nonneg_right h3 hlog2.le
    _ = ∑ m : Fin (n + 1), shannonMeasBits (Us m) ρ := by
        rw [Finset.sum_div]; rfl

/-- Explicit three-measurement overlap constant from **Theorem 4 (Eq. (B1))**:
`b₃(U, V, W) = max_i ∑_k (max_j c(v_j, w_k)) c(w_k, u_i)`. -/
def threeOverlapBound [Nonempty d] (U V W : 𝐔[d]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : d =>
    ∑ k : d, (Finset.univ.sup' Finset.univ_nonempty fun j : d => overlapSq V W j k) *
      overlapSq W U k i

/-- **Theorem 4 (Eq. (B1) of Liu–Mu–Fan 2015)**:
For three projective measurements `U, V, W : 𝐔[d]` and any state `ρ : MState d`,
`H(U) + H(V) + H(W) ≥ -log(max_i ∑_k (max_j c(v_j, w_k)) c(w_k, u_i)) + 2 S(ρ)`. -/
theorem theorem4_three_meas_eur_eqB1 [Nonempty d] (U V W : 𝐔[d]) (ρ : MState d) :
    -Real.log (threeOverlapBound U V W) + 2 * Sᵥₙ ρ ≤
      shannonMeasNat U ρ + shannonMeasNat V ρ + shannonMeasNat W ρ ∧
    (-Real.log (threeOverlapBound U V W) + 2 * Sᵥₙ ρ) / Real.log 2 ≤
      shannonMeasBits U ρ + shannonMeasBits V ρ + shannonMeasBits W ρ := by
  let Us : Fin 3 → 𝐔[d] := ![V, W, U]
  have hb : multiOverlapBound Us = threeOverlapBound U V W := by
    simp [multiOverlapBound, threeOverlapBound, chainWeight, Us]
  have h2 := theorem2_multi_shannon_eur_eq7 Us ρ
  rw [hb] at h2
  have hsum_nat : (∑ m : Fin 3, shannonMeasNat (Us m) ρ) =
      shannonMeasNat U ρ + shannonMeasNat V ρ + shannonMeasNat W ρ := by
    rw [Fin.sum_univ_three]; simp [Us]; ring
  have hsum_bit : (∑ m : Fin 3, shannonMeasBits (Us m) ρ) =
      shannonMeasBits U ρ + shannonMeasBits V ρ + shannonMeasBits W ρ := by
    rw [Fin.sum_univ_three]; simp [Us]; ring
  refine ⟨?_, ?_⟩
  · have h := h2.1; rw [hsum_nat] at h; simpa using h
  · have h := h2.2; rw [hsum_bit] at h; simpa using h

/-- Joint coupled three-basis overlap constant in **Corollary 1 (Eq. (13))**:
`c₃(U, V, W) = max_{i, j, k} c(u_i, w_k) c(w_k, v_j)`. -/
def coupledThreeOverlap [Nonempty d] (U V W : 𝐔[d]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : d × d × d =>
    overlapSq U W p.1 p.2.2 * overlapSq W V p.2.2 p.2.1

/-- **Corollary 1 (Eq. (13) of Liu–Mu–Fan 2015)**:
For three projective measurements `U, V, W : 𝐔[d]` and any state `ρ : MState d`,
`H(U) + H(V) + 2 H(W) ≥ 2 S(ρ) - log(max_{i,j,k} c(u_i, w_k) c(w_k, v_j))`. -/
theorem corollary1_three_meas_eur_eq13 [Nonempty d] (U V W : 𝐔[d]) (ρ : MState d) :
    2 * Sᵥₙ ρ - Real.log (coupledThreeOverlap U V W) ≤
      shannonMeasNat U ρ + shannonMeasNat V ρ + 2 * shannonMeasNat W ρ ∧
    (2 * Sᵥₙ ρ - Real.log (coupledThreeOverlap U V W)) / Real.log 2 ≤
      shannonMeasBits U ρ + shannonMeasBits V ρ + 2 * shannonMeasBits W ρ := by
  -- Work on `ρ' = ρ.relabel (Equiv.prodPUnit d)` so we can apply `lemma2` to `(U, W)` and `(V, W)`.
  let ρ' : MState (d × PUnit) := ρ.relabel (Equiv.prodPUnit d)
  let σU : MState (d × PUnit) := iterPinchLeft ![U, W] ρ'
  let σV : MState (d × PUnit) := iterPinchLeft ![V, W] ρ'
  obtain ⟨hfinU, hchainU⟩ := lemma2_bipartite_relEnt_chain_eqC18 ![U, W] ρ'
  obtain ⟨hfinV, hchainV⟩ := lemma2_bipartite_relEnt_chain_eqC18 ![V, W] ρ'
  -- Compute exact eigenvalues of `σU` and `σV` in the common basis `W`:
  let lamU : d → ℝ := fun k => ∑ i : d, measProb U ρ i * overlapSq U W i k
  let lamV : d → ℝ := fun k => ∑ j : d, measProb V ρ j * overlapSq V W j k
  have hσ_eq : ∀ (Q : 𝐔[d]),
      (iterPinchLeft ![Q, W] ρ').M =
        (HermitianMat.diagonal ℂ (fun p : d × PUnit =>
          ∑ i : d, measProb Q ρ i * overlapSq Q W i p.1)).conj (leftUnitary (dB := PUnit) W).val := by
    intro Q
    have hiter : iterPinchLeft ![Q, W] ρ' = pinchLeft W (pinchLeft Q ρ') := by
      simp only [iterPinchLeft]
      have h0 : (![Q, W] (0 : Fin 1).castSucc) = Q := rfl
      have h1 : (![Q, W] (Fin.last 1)) = W := rfl
      rw [h0, h1]
    rw [hiter]
    have hunif_one : (MState.uniform (d := PUnit.{1})).M = (1 : HermitianMat PUnit.{1} ℂ) := by
      have h1 : (MState.uniform (d := PUnit.{1})).M =
          HermitianMat.diagonal ℂ (1 : PUnit.{1} → ℝ) := by
        simp [MState.uniform, MState.ofClassical, ProbDistribution.uniform]; rfl
      rw [h1, HermitianMat.diagonal_one]
    have hpinchQ : (pinchLeft Q ρ').M =
        weightedBasisTensor Q (measProb Q ρ) (MState.uniform (d := PUnit)) := by
      rw [pinchLeft_eq_conj_dephaseLeft, weightedBasisTensor]
      change (dephaseLeft ((CPTPMap.ofUnitary (star (leftUnitary (dB := PUnit) Q))) ρ')).M.conj
          (leftUnitary (dB := PUnit) Q).val = _
      congr 1
      apply HermitianMat.ext
      ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
      cases u₁; cases u₂
      change (dephaseLeftCPTP.map (((CPTPMap.ofUnitary (star (leftUnitary (dB := PUnit) Q))) ρ').m))
          (a₁, PUnit.unit) (a₂, PUnit.unit) = _
      rw [dephaseLeftCPTP_map_apply, hunif_one, HermitianMat.kronecker_mat,
        HermitianMat.diagonal_mat, HermitianMat.mat_one, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      simp only [↓reduceIte, mul_one]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte]
        change ((leftUnitary (dB := PUnit) Q).valᴴ * ρ'.m * (leftUnitary (dB := PUnit) Q).valᴴᴴ)
            (a₁, PUnit.unit) (a₁, PUnit.unit) = (measProb Q ρ a₁ : ℂ)
        rw [Matrix.conjTranspose_conjTranspose, leftUnitary_conj_prodPUnit_diag]
        unfold measProb
        have hH : (Q.valᴴ * ρ.m * Q.val).IsHermitian := by
          have hρH : ρ.mᴴ = ρ.m := ρ.M.H.eq
          have h : (Q.valᴴ * ρ.m * Q.val)ᴴ = Q.valᴴ * ρ.m * Q.val := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hρH]
          exact h
        have him : ((Q.valᴴ * ρ.m * Q.val) a₁ a₁).im = 0 := by
          have h := congrFun (congrFun hH a₁) a₁
          simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h
          exact h
        exact Complex.ext (by simp) (by simp [him])
      · simp [ha]
    have hstep := pinchLeftCPTP_weightedBasisTensor Q W (measProb Q ρ) (MState.uniform (d := PUnit))
    have hstep_H : (pinchLeft W (pinchLeft Q ρ')).M =
        weightedBasisTensor W (fun j => ∑ i : d, measProb Q ρ i * overlapSq Q W i j)
          (MState.uniform (d := PUnit)) := by
      apply HermitianMat.ext
      have hact : (pinchLeft W (pinchLeft Q ρ')).M.mat =
          (pinchLeftCPTP (dB := PUnit) W).map (pinchLeft Q ρ').M.mat := rfl
      rw [hact, hpinchQ, hstep]
    rw [hstep_H, weightedBasisTensor]
    congr 1
    apply HermitianMat.ext
    ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
    cases u₁; cases u₂
    rw [hunif_one, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
      HermitianMat.mat_one, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    simp
  -- Evaluate `⟪ρ'.M, σU.M.log⟫ = ∑ k, measProb W ρ k * Real.log (lamU k)` and similarly for `σV`.
  have hinner_log : ∀ (Q : 𝐔[d]),
      ⟪ρ'.M, (iterPinchLeft ![Q, W] ρ').M.log⟫ =
        ∑ k : d, measProb W ρ k * Real.log (∑ i : d, measProb Q ρ i * overlapSq Q W i k) := by
    intro Q
    rw [hσ_eq Q, HermitianMat.log_conj_unitary, HermitianMat.log, HermitianMat.cfc_diagonal]
    rw [HermitianMat.inner_eq_re_trace]
    have htr_cyc : (ρ'.m * ((leftUnitary (dB := PUnit) W).val *
        (HermitianMat.diagonal ℂ (Real.log ∘ fun p : d × PUnit =>
          ∑ i : d, measProb Q ρ i * overlapSq Q W i p.1)).mat *
        (leftUnitary (dB := PUnit) W).valᴴ)).trace =
        ((leftUnitary (dB := PUnit) W).valᴴ * ρ'.m * (leftUnitary (dB := PUnit) W).val *
        (HermitianMat.diagonal ℂ (Real.log ∘ fun p : d × PUnit =>
          ∑ i : d, measProb Q ρ i * overlapSq Q W i p.1)).mat).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp [Matrix.mul_assoc]
    change (ρ'.m * ((leftUnitary (dB := PUnit) W).val * _ * _)).trace.re = _
    rw [htr_cyc]
    let M := (leftUnitary (dB := PUnit) W).valᴴ * ρ'.m * (leftUnitary (dB := PUnit) W).val
    change (M * (HermitianMat.diagonal ℂ _).mat).trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Function.comp_apply]
      have hent : M (k, PUnit.unit) (k, PUnit.unit) = (W.valᴴ * ρ.m * W.val) k k :=
        leftUnitary_conj_prodPUnit_diag W ρ k
      rw [hent]
      simp [measProb]
    · intro x _ hx; simp [hx]
    · simp
  -- Also `ker σU ≤ ker ρ'` implies `measProb W ρ k > 0 → lamU k > 0` (and similarly for `lamV`).
  have hpos_of_ker : ∀ (Q : 𝐔[d]) (hfin : 𝐃(ρ'‖iterPinchLeft ![Q, W] ρ') ≠ ⊤) (k : d),
      0 < measProb W ρ k → 0 < ∑ i : d, measProb Q ρ i * overlapSq Q W i k := by
    intro Q hfin k hpk
    have hnn : 0 ≤ ∑ i : d, measProb Q ρ i * overlapSq Q W i k :=
      Finset.sum_nonneg fun i _ => mul_nonneg (measProb_nonneg Q ρ i) (sq_nonneg _)
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hker := qRelativeEnt_ne_top_iff.mp hfin
    let v : EuclideanSpace ℂ (d × PUnit) :=
      WithLp.toLp 2 (fun p : d × PUnit => (leftUnitary (dB := PUnit) W).val p (k, PUnit.unit))
    have hv_σ : v ∈ (iterPinchLeft ![Q, W] ρ').M.ker := by
      rw [HermitianMat.mem_ker_iff_mulVec_zero, hσ_eq Q]
      have hW_id : (leftUnitary (dB := PUnit) W).valᴴ * (leftUnitary (dB := PUnit) W).val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (leftUnitary (dB := PUnit) W).2
      ext p
      change (((leftUnitary (dB := PUnit) W).val *
        (HermitianMat.diagonal ℂ (fun q : d × PUnit =>
          ∑ i : d, measProb Q ρ i * overlapSq Q W i q.1)).mat *
        (leftUnitary (dB := PUnit) W).valᴴ).mulVec v.ofLp) p = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have hv_col : ((leftUnitary (dB := PUnit) W).valᴴ).mulVec v.ofLp =
          fun q => if q = (k, PUnit.unit) then (1 : ℂ) else 0 := by
        ext q
        have h := congrFun (congrFun hW_id q) (k, PUnit.unit)
        simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, dotProduct, v] using h
      rw [← Matrix.mulVec_mulVec, hv_col]
      simp only [Matrix.mulVec, dotProduct, HermitianMat.diagonal_mat, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Finset.sum_eq_single (k, PUnit.unit)]
      · by_cases hq : q = (k, PUnit.unit)
        · subst hq; simp [← hzero]
        · simp [hq]
      · intro r _ hr; simp [hr]
      · simp
    have hv_ρ : v ∈ ρ'.M.ker := hker hv_σ
    rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv_ρ
    have hq0 : star v.ofLp ⬝ᵥ ρ'.m.mulVec v.ofLp = 0 := by
      have hm : ρ'.m.mulVec v.ofLp = 0 := hv_ρ
      rw [hm, dotProduct_zero]
    have hq_eq : (star v.ofLp ⬝ᵥ ρ'.m.mulVec v.ofLp).re = measProb W ρ k := by
      have hmat : star v.ofLp ⬝ᵥ ρ'.m.mulVec v.ofLp = (W.valᴴ * ρ.m * W.val) k k := by
        simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          leftUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
          Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, ↓reduceIte, mul_one,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
        rw [relabel_prodPUnit_m]; ring
      rw [hmat]; rfl
    rw [hq0, Complex.zero_re] at hq_eq
    linarith
  -- Compute `𝐃(ρ' ‖ σU).toReal + 𝐃(ρ' ‖ σV).toReal ≥ -2 S(ρ) - log (coupledThreeOverlap U V W)`.
  have hDU : (𝐃(ρ'‖σU)).toReal = -Sᵥₙ ρ - ∑ k : d, measProb W ρ k * Real.log (lamU k) := by
    have h := congrArg EReal.toReal (qRelativeEnt_ker (qRelativeEnt_ne_top_iff.mp hfinU))
    rw [EReal.toReal_coe, inner_sub_right, EReal.toReal_coe_ennreal, hinner_log U] at h
    have hS : ⟪ρ'.M, ρ'.M.log⟫ = -Sᵥₙ ρ := by
      rw [real_inner_comm, ← Sᵥₙ_relabel ρ (Equiv.prodPUnit d)]
      linarith [Sᵥₙ_eq_neg_trace_log ρ']
    rw [h, hS]
  have hDV : (𝐃(ρ'‖σV)).toReal = -Sᵥₙ ρ - ∑ k : d, measProb W ρ k * Real.log (lamV k) := by
    have h := congrArg EReal.toReal (qRelativeEnt_ker (qRelativeEnt_ne_top_iff.mp hfinV))
    rw [EReal.toReal_coe, inner_sub_right, EReal.toReal_coe_ennreal, hinner_log V] at h
    have hS : ⟪ρ'.M, ρ'.M.log⟫ = -Sᵥₙ ρ := by
      rw [real_inner_comm, ← Sᵥₙ_relabel ρ (Equiv.prodPUnit d)]
      linarith [Sᵥₙ_eq_neg_trace_log ρ']
    rw [h, hS]
  have hM_bound : ∀ k : d, lamU k * lamV k ≤ coupledThreeOverlap U V W := by
    intro k
    have hprod : lamU k * lamV k =
        ∑ i : d, ∑ j : d, (measProb U ρ i * measProb V ρ j) *
          (overlapSq U W i k * overlapSq W V k j) := by
      simp only [lamU, lamV, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [overlapSq_symm V W j k]; ring
    rw [hprod]
    calc ∑ i : d, ∑ j : d, (measProb U ρ i * measProb V ρ j) *
            (overlapSq U W i k * overlapSq W V k j)
        ≤ ∑ i : d, ∑ j : d, (measProb U ρ i * measProb V ρ j) * coupledThreeOverlap U V W := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (measProb_nonneg U ρ i) (measProb_nonneg V ρ j))
          exact Finset.le_sup'
            (f := fun p : d × d × d => overlapSq U W p.1 p.2.2 * overlapSq W V p.2.2 p.2.1)
            (Finset.mem_univ (i, j, k))
      _ = (∑ i : d, measProb U ρ i) * (∑ j : d, measProb V ρ j) * coupledThreeOverlap U V W := by
          have h1 : (∑ i : d, ∑ j : d, measProb U ρ i * measProb V ρ j * coupledThreeOverlap U V W) =
              (∑ i : d, ∑ j : d, measProb U ρ i * measProb V ρ j) * coupledThreeOverlap U V W := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
          rw [h1]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = coupledThreeOverlap U V W := by rw [measProb_sum_one U ρ, measProb_sum_one V ρ]; ring
  have hlog_sum :
      ∑ k : d, measProb W ρ k * (Real.log (lamU k) + Real.log (lamV k)) ≤
        Real.log (coupledThreeOverlap U V W) := by
    calc ∑ k : d, measProb W ρ k * (Real.log (lamU k) + Real.log (lamV k))
        ≤ ∑ k : d, measProb W ρ k * Real.log (coupledThreeOverlap U V W) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hpk : measProb W ρ k = 0
          · simp [hpk]
          · have hpk_pos : 0 < measProb W ρ k :=
              lt_of_le_of_ne (measProb_nonneg W ρ k) (Ne.symm hpk)
            have hU_pos : 0 < lamU k := hpos_of_ker U hfinU k hpk_pos
            have hV_pos : 0 < lamV k := hpos_of_ker V hfinV k hpk_pos
            refine mul_le_mul_of_nonneg_left ?_ hpk_pos.le
            rw [← Real.log_mul hU_pos.ne' hV_pos.ne']
            exact Real.log_le_log (mul_pos hU_pos hV_pos) (hM_bound k)
      _ = (∑ k : d, measProb W ρ k) * Real.log (coupledThreeOverlap U V W) := (Finset.sum_mul ..).symm
      _ = Real.log (coupledThreeOverlap U V W) := by rw [measProb_sum_one W ρ, one_mul]
  have hchainU' : (𝐃(ρ'‖σU)).toReal ≤ shannonMeasNat U ρ + shannonMeasNat W ρ - 2 * Sᵥₙ ρ := by
    rw [Fin.sum_univ_two] at hchainU
    have h1 := (pinchLeft_liftPUnit_Sᵥₙ U ρ).2.2
    have h2 := (pinchLeft_liftPUnit_Sᵥₙ W ρ).2.2
    have h0 := (pinchLeft_liftPUnit_Sᵥₙ U ρ).2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hchainU
    linarith
  have hchainV' : (𝐃(ρ'‖σV)).toReal ≤ shannonMeasNat V ρ + shannonMeasNat W ρ - 2 * Sᵥₙ ρ := by
    rw [Fin.sum_univ_two] at hchainV
    have h1 := (pinchLeft_liftPUnit_Sᵥₙ V ρ).2.2
    have h2 := (pinchLeft_liftPUnit_Sᵥₙ W ρ).2.2
    have h0 := (pinchLeft_liftPUnit_Sᵥₙ V ρ).2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hchainV
    linarith
  have hnat : 2 * Sᵥₙ ρ - Real.log (coupledThreeOverlap U V W) ≤
      shannonMeasNat U ρ + shannonMeasNat V ρ + 2 * shannonMeasNat W ρ := by
    have hadd : (∑ k : d, measProb W ρ k * Real.log (lamU k)) +
        (∑ k : d, measProb W ρ k * Real.log (lamV k)) =
        ∑ k : d, measProb W ρ k * (Real.log (lamU k) + Real.log (lamV k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  refine ⟨hnat, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hnat hlog2.le
  unfold shannonMeasBits
  linarith [show (shannonMeasNat U ρ + shannonMeasNat V ρ + 2 * shannonMeasNat W ρ) / Real.log 2 =
    shannonMeasNat U ρ / Real.log 2 + shannonMeasNat V ρ / Real.log 2 +
      2 * (shannonMeasNat W ρ / Real.log 2) by ring]

/-- For a pure bipartite state `MState.pure ψ`, performing a projective measurement `U` on `A`
produces a classical-quantum state whose joint von Neumann entropy equals the classical Shannon
entropy of `U` on `ρ_A = (MState.pure ψ).traceRight`.
Proved unconditionally via Stinespring purification `Φ : Ket (dA × (dA × dB))` and
`Sᵥₙ_of_partial_eq Φ`! -/
theorem pinchLeft_pure_Sᵥₙ (U : 𝐔[dA]) (ψ : Ket (dA × dB)) :
    Sᵥₙ (pinchLeft U (MState.pure ψ)) = shannonMeasNat U (MState.pure ψ).traceRight := by
  let V : 𝐔[dA × dB] := leftUnitary U
  let φ : dA × dB → ℂ := (V.valᴴ).mulVec ψ
  have hφ_norm : ∑ p : dA × dB, ‖φ p‖ ^ 2 = 1 := by
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    have hdot : star φ ⬝ᵥ φ = 1 := by
      have heq : star φ ⬝ᵥ φ = star (ψ : dA × dB → ℂ) ⬝ᵥ (V.val * V.valᴴ).mulVec ψ := by
        simp only [φ, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, hV, Matrix.one_mulVec]
      have hψ := ψ.normalized'
      rw [Complex.ext_iff]
      have hre : (star (ψ : dA × dB → ℂ) ⬝ᵥ (ψ : dA × dB → ℂ)).re = ∑ p : dA × dB, ‖ψ.vec p‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rfl
      have him : (star (ψ : dA × dB → ℂ) ⬝ᵥ (ψ : dA × dB → ℂ)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      exact ⟨by rw [hre, hψ]; simp, by rw [him]; simp⟩
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  -- Purify `dephaseLeft ((star V) ◃ MState.pure ψ)` as `Φ (a, (a', b)) = if a = a' then φ (a, b) else 0`.
  let Φ : Ket (dA × (dA × dB)) :=
    ⟨fun p => if p.1 = p.2.1 then φ p.2 else 0, by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : dA, (∑ q : dA × dB, ‖if a = q.1 then φ q else 0‖ ^ 2) =
          ∑ b : dB, ‖φ (a, b)‖ ^ 2 := by
        intro a
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b _ => by simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha']
        · simp
      simp_rw [h1]
      exact (Fintype.sum_prod_type (fun p : dA × dB => ‖φ p‖ ^ 2)).symm.trans hφ_norm⟩
  have htrL : (MState.pure Φ).traceLeft = dephaseLeft ((CPTPMap.ofUnitary (star V)) (MState.pure ψ)) := by
    apply MState.ext_m
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (∑ a : dA, Φ (a, (a₁, b₁)) * star (Φ (a, (a₂, b₂)))) =
      (dephaseLeftCPTP.map (((CPTPMap.ofUnitary (star V)) (MState.pure ψ)).m)) (a₁, b₁) (a₂, b₂)
    rw [dephaseLeftCPTP_map_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, Φ, Ket.apply]
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte]
        change φ (a₁, b₁) * star (φ (a₁, b₂)) = (V.valᴴ * (MState.pure ψ).m * V.valᴴᴴ) (a₁, b₁) (a₁, b₂)
        rw [Matrix.conjTranspose_conjTranspose]
        simp only [φ, Matrix.mulVec, dotProduct, Matrix.mul_apply, MState.m, MState.pure,
          HermitianMat.mat_mk, Matrix.vecMulVec_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        change star (V.val q (a₁, b₁)) * ψ q * (star (star (V.val p (a₁, b₂))) * star (ψ p)) =
          star (V.val q (a₁, b₁)) * (ψ q * star (ψ p)) * V.val p (a₁, b₂)
        rw [star_star]; ring
      · intro a _ ha; simp [ha]
      · simp
    · simp only [ha, ↓reduceIte, Φ, Ket.apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : a = a₁
      · subst h1; simp [ha]
      · simp [h1]
  have htrR : (MState.pure Φ).traceRight.M =
      HermitianMat.diagonal ℂ (measProb U (MState.pure ψ).traceRight) := by
    apply HermitianMat.ext
    ext a₁ a₂
    change (∑ q : dA × dB, Φ (a₁, q) * star (Φ (a₂, q))) = _
    rw [HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, Φ, Ket.apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte]
        have hsum_norm : (∑ b : dB, φ (a₁, b) * star (φ (a₁, b))) =
            ((∑ b : dB, ‖φ (a₁, b)‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [hsum_norm]
        congr 1
        unfold measProb
        have hmat : (U.valᴴ * (MState.pure ψ).traceRight.m * U.val) a₁ a₁ =
            ∑ b : dB, φ (a₁, b) * star (φ (a₁, b)) := by
          have hφ_eq : ∀ b : dB, φ (a₁, b) = ∑ x : dA, star (U.val x a₁) * ψ (x, b) := by
            intro b
            simp only [φ, V, leftUnitary, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, star_mul']
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro y _ hy; simp [hy]
            · simp
          simp_rw [hφ_eq]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.traceRight,
            HermitianMat.traceRight, Matrix.traceRight, MState.m, HermitianMat.mat_mk,
            Matrix.of_apply, MState.pure, Matrix.vecMulVec_apply,
            star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext x₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          change star (U.val x₂ a₁) * (ψ (x₂, b) * star (ψ (x₁, b))) * U.val x₁ a₁ =
            star (U.val x₂ a₁) * ψ (x₂, b) * (U.val x₁ a₁ * star (ψ (x₁, b)))
          ring
        rw [hmat, hsum_norm, Complex.ofReal_re]
        simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      · simp
    · simp only [ha, ↓reduceIte, Φ, Ket.apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : a₁ = q.1
      · subst h1; simp [Ne.symm ha]
      · simp [h1]
  have hS_pinch : Sᵥₙ (pinchLeft U (MState.pure ψ)) = Sᵥₙ (MState.pure Φ).traceLeft := by
    rw [htrL, pinchLeft_eq_conj_dephaseLeft]
    simp [V, CPTPMap.ofUnitary_eq_conj, Sᵥₙ]
  rw [hS_pinch, Sᵥₙ_of_partial_eq Φ, Sᵥₙ_of_diagonal_M _ _ htrR]
  unfold shannonMeasNat Real.negMulLog
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Corollary 2 (Eq. (21) of Liu–Mu–Fan 2015)**:
For any **pure** bipartite state `MState.pure ψ` and `N = n + 1` projective measurements
`Us : Fin (n + 1) → 𝐔[dA]` on `A`,
`∑_{m=0}^n H(M_m | B) ≥ -log b + S(A | B)`,
which is strictly tighter than Theorem 3 when `S(A | B) < 0` and `N ≥ 3`. -/
theorem corollary2_pure_bipartite_eur_eq21 [Nonempty dA] {n : ℕ}
    (Us : Fin (n + 1) → 𝐔[dA]) (ψ : Ket (dA × dB)) :
    -Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ) ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) ∧
    (-Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ)) / Real.log 2 ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) / Real.log 2 := by
  have h2 := (theorem2_multi_shannon_eur_eq7 Us (MState.pure ψ).traceRight).1
  have hS_part : Sᵥₙ (MState.pure ψ).traceLeft = Sᵥₙ (MState.pure ψ).traceRight :=
    Sᵥₙ_of_partial_eq ψ
  have hS_pure : Sᵥₙ (MState.pure ψ) = 0 := Sᵥₙ_of_pure_zero ψ
  have hqψ : qConditionalEnt (MState.pure ψ) = -Sᵥₙ (MState.pure ψ).traceRight := by
    unfold qConditionalEnt; rw [hS_pure, hS_part, zero_sub]
  have hqm : ∀ m : Fin (n + 1),
      qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) =
        shannonMeasNat (Us m) (MState.pure ψ).traceRight - Sᵥₙ (MState.pure ψ).traceRight := by
    intro m
    unfold qConditionalEnt
    rw [pinchLeft_pure_Sᵥₙ, (pinchLeft_relEnt_init_eqC11 (Us m) (MState.pure ψ)).2.2, hS_part]
  have hsum : (∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ))) =
      (∑ m : Fin (n + 1), shannonMeasNat (Us m) (MState.pure ψ).traceRight) -
        ((n : ℝ) + 1) * Sᵥₙ (MState.pure ψ).traceRight := by
    rw [Finset.sum_congr rfl fun m _ => hqm m, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hnat : -Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ) ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) := by
    rw [hqψ, hsum]
    linarith
  refine ⟨hnat, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (-Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ)) / Real.log 2
      ≤ (∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ))) / Real.log 2 :=
        div_le_div_of_nonneg_right hnat hlog2.le
    _ = ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) / Real.log 2 :=
        Finset.sum_div ..

end

end QatlibQuantumInformation.Papers.MultiMeasEUR15
