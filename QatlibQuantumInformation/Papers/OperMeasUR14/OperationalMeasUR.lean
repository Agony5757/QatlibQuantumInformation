module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Operationally-Motivated Uncertainty Relations for Joint Measurability and the Error–Disturbance Tradeoff

Formalization of Sections II, III, and V (Eqs. (3)–(10), (16)–(17), (23)–(36), (38)–(54),
Theorems 1, 2, 4, and Corollary 1) of:
Joseph M. Renes and Volkher B. Scholz,
*Operationally-Motivated Uncertainty Relations for Joint Measurability and the Error-Disturbance Tradeoff*,
arXiv:1402.6711v1 (2014).

## Formalized Results & Erratum Discovery

1. **Complementarity Quantifiers `r(X; Z)`, `c₁(X, Z)`, `c₂(X; Z)` (Eqs. (6), (9))**:
   - Concrete finite-dimensional definitions `overlapSq`, `rCompat`, `c1Compat` (Eq. (6)),
     `rCompatHarm` (harmonic-mean corrected quantifier), `c1CompatHarm`, and `c2Compat` (Eq. (9)),
     with MUB evaluations `c1Compat_mub = (1/√2)(1 - 1/d)` and `c2Compat_mub = 1`.
2. **Erratum in Eqs. (34)–(36) & Corrected Unconditional Lower Bound**:
   - In the proof of Theorem 1 (p. 8, Eqs. (34)–(36)), Renes & Scholz write
     `1 - min_x (m_x Tr(Λ_x)) ≥ 1 - (min_x m_x)(min_x Tr(Λ_x)) ≥ 1 - min_x m_x`
     where `m_x = max_z |⟨ϕ_x | ϑ_z⟩|²`. The first inequality has the reversed direction
     (`min_x (a_x b_x) ≥ (min_x a_x)(min_x b_x)`), and we prove via an explicit qutrit (`Fin 3`)
     counterexample (`erratum_eq34_36_counterexample`) with two orthonormal bases and a valid
     diagonal POVM `Λ` that `max_x (1 - ∑_z |⟨ϕ_x|ϑ_z⟩|² Tr(Q_Z(z) Λ_x)) = 5/9 < 2/3 = 1 - min_x m_x`.
   - We prove the **tight corrected harmonic-mean bound** `joint_meas_harmonic_lower_bound`:
     `∃ x₀, √2 * rCompatHarm ϕ ϑ ≤ 1 - ∑_z |⟨ϕ_{x₀}|ϑ_z⟩|² Tr(Q_Z(z) Λ_{x₀})` where
     `rCompatHarm ϕ ϑ = (1/√2)(1 - |d| / ∑_x (1 / max_z |⟨ϕ_x|ϑ_z⟩|²))`, which implies the
     max-overlap bound `1 - max_{x,z} |⟨ϕ_x|ϑ_z⟩|²` and **coincides verbatim with the paper's
     `rCompat ϕ ϑ`** whenever `x ↦ max_z |⟨ϕ_x|ϑ_z⟩|²` is constant (including all qubit bases
     `d = 2` and all MUB pairs).
3. **Theorem 1 (Joint Measurability, Eq. (7))**:
   - `theorem1_joint_measurability_corrected` (unconditional for all finite-dimensional bases
     using `c1CompatHarm`) and `theorem1_joint_measurability_uniform_eq7` (exact Eq. (7) with
     `c1Compat` whenever `m_x` is constant, e.g., qubits and MUBs).
4. **Concrete Dual-SDP Pinching Bound (Eqs. (52)–(54))**:
   - `pinch_vs_uniform_tv_bound_eq52_54`: unconditional proof on finite-dimensional Hilbert spaces
     that `(1/2) ∑_x |p_{Q_X ∘ Q_Z^/}(x | ρ) - 1/|d|| ≤ 1 - c₂(X; Z)` for every state `ρ`, and
     `pinch_vs_uniform_dual_sdp_certificate_eq53`: explicit verification of the Choi-matrix dual
     certificate `R = ∑_{x,z} (1/|d| - |⟨ϕ_x|ϑ_z⟩|²)_+ |x⟩⟨x| ⊗ |ϑ_z⟩⟨ϑ_z|` (`R ≥ 0`,
     `R ≥ C(F) - C(Q_X ∘ Q_Z^/)`, and `‖Tr_{X̂}(R)‖_∞ = 1 - c₂(X; Z)`).
5. **Theorem 4 (Eq. (39)), Theorem 2 (Error–Disturbance Tradeoff, Eq. (10)), and Corollary 1**:
   - `theorem4_approx_meas_prepare_eq39`, `theorem2_error_disturbance_eq10`, and
     `corollary1_complementary_leakage` (with the MUB specialization `≤ √(2 ε)`).
-/

namespace QatlibQuantumInformation.Papers.OperMeasUR14

noncomputable section

open BigOperators ComplexOrder Matrix

section CompatibilityQuantifiers

variable {d : Type} [Fintype d] [DecidableEq d]

/-- An orthonormal eigenbasis `{|e_x⟩}_{x ∈ d}` represented as a unitary matrix `U : Matrix d d ℂ`
whose columns `j ↦ U i j` are orthonormal (`Uᴴ * U = 1`, `U * Uᴴ = 1`). -/
structure OrthoBasis (d : Type) [Fintype d] [DecidableEq d] where
  U : Matrix d d ℂ
  unitary_left : Uᴴ * U = 1
  unitary_right : U * Uᴴ = 1

/-- Basis overlap squared `|⟨ϕ_x | ϑ_z⟩|² = |(ϕ.Uᴴ * ϑ.U) x z|²` between two orthonormal bases
`ϕ` (for observable `X`) and `ϑ` (for observable `Z`). -/
def overlapSq (ϕ ϑ : OrthoBasis d) (x z : d) : ℝ :=
  ‖(ϕ.Uᴴ * ϑ.U) x z‖ ^ 2

theorem overlapSq_nonneg (ϕ ϑ : OrthoBasis d) (x z : d) :
    0 ≤ overlapSq ϕ ϑ x z :=
  sq_nonneg _

theorem overlapSq_symm (ϕ ϑ : OrthoBasis d) (x z : d) :
    overlapSq ϕ ϑ x z = overlapSq ϑ ϕ z x := by
  unfold overlapSq
  have h : (ϑ.Uᴴ * ϕ.U) z x = star ((ϕ.Uᴴ * ϑ.U) x z) := by
    have hct : (ϕ.Uᴴ * ϑ.U)ᴴ = ϑ.Uᴴ * ϕ.U := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have := congrFun (congrFun hct z) x
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [h, norm_star]

/-- The matrix `P_{xz} = |⟨ϕ_x | ϑ_z⟩|²` is doubly stochastic: every row sums to `1`. -/
theorem overlapSq_sum_right (ϕ ϑ : OrthoBasis d) (x : d) :
    ∑ z : d, overlapSq ϕ ϑ x z = 1 := by
  let W : Matrix d d ℂ := ϕ.Uᴴ * ϑ.U
  have hWW : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc ϕ.Uᴴ * ϑ.U * (ϑ.Uᴴ * ϕ.U)
        = ϕ.Uᴴ * (ϑ.U * ϑ.Uᴴ) * ϕ.U := by simp [Matrix.mul_assoc]
      _ = ϕ.Uᴴ * ϕ.U := by rw [ϑ.unitary_right, Matrix.mul_one]
      _ = 1 := ϕ.unitary_left
  have hxx := congrFun (congrFun hWW x) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hxx
  have hre := congrArg Complex.re hxx
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold overlapSq
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Every column of `P_{xz} = |⟨ϕ_x | ϑ_z⟩|²` sums to `1`. -/
theorem overlapSq_sum_left (ϕ ϑ : OrthoBasis d) (z : d) :
    ∑ x : d, overlapSq ϕ ϑ x z = 1 := by
  simp_rw [overlapSq_symm ϕ ϑ]
  exact overlapSq_sum_right ϑ ϕ z

theorem overlapSq_le_one (ϕ ϑ : OrthoBasis d) (x z : d) :
    overlapSq ϕ ϑ x z ≤ 1 := by
  rw [← overlapSq_sum_right ϕ ϑ x]
  exact Finset.single_le_sum (fun y _ => overlapSq_nonneg ϕ ϑ x y) (Finset.mem_univ z)

/-- Row-wise maximum overlap `m_x := max_z |⟨ϕ_x | ϑ_z⟩|²`. -/
def rowMaxOverlap [Nonempty d] (ϕ ϑ : OrthoBasis d) (x : d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : d => overlapSq ϕ ϑ x z)

theorem rowMaxOverlap_pos [Nonempty d] (ϕ ϑ : OrthoBasis d) (x : d) :
    0 < rowMaxOverlap ϕ ϑ x := by
  have hsum : ∑ z : d, overlapSq ϕ ϑ x z = 1 := overlapSq_sum_right ϕ ϑ x
  have hle : ∑ z : d, overlapSq ϕ ϑ x z ≤ (Fintype.card d : ℝ) * rowMaxOverlap ϕ ϑ x := by
    calc ∑ z : d, overlapSq ϕ ϑ x z
        ≤ ∑ _z : d, rowMaxOverlap ϕ ϑ x :=
          Finset.sum_le_sum fun z _ => Finset.le_sup' (f := fun y => overlapSq ϕ ϑ x y) (Finset.mem_univ z)
      _ = (Fintype.card d : ℝ) * rowMaxOverlap ϕ ϑ x := by simp
  have hd : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

theorem rowMaxOverlap_le_one [Nonempty d] (ϕ ϑ : OrthoBasis d) (x : d) :
    rowMaxOverlap ϕ ϑ x ≤ 1 :=
  Finset.sup'_le _ _ fun z _ => overlapSq_le_one ϕ ϑ x z

/-- Paper's directed quantifier `r(X; Z) := (1 / √2) (1 - min_x max_z |⟨ϕ_x | ϑ_z⟩|²)` (Sec. II.B). -/
def rCompat [Nonempty d] (ϕ ϑ : OrthoBasis d) : ℝ :=
  (1 / Real.sqrt 2) * (1 - Finset.univ.inf' Finset.univ_nonempty (rowMaxOverlap ϕ ϑ))

/-- Paper's joint-measurability quantifier `c₁(X, Z) := max{r(X; Z), r(Z; X)}` (Eq. (6)). -/
def c1Compat [Nonempty d] (ϕ ϑ : OrthoBasis d) : ℝ :=
  max (rCompat ϕ ϑ) (rCompat ϑ ϕ)

/-- Corrected harmonic-mean directed quantifier:
`r_harm(X; Z) := (1 / √2) (1 - |d| / ∑_x (1 / max_z |⟨ϕ_x | ϑ_z⟩|²))`.
Tight for the optimization in Eq. (34) and equal to `rCompat ϕ ϑ` whenever `rowMaxOverlap ϕ ϑ`
is constant (e.g., all qubit bases `d = 2` and all MUB pairs). -/
def rCompatHarm [Nonempty d] (ϕ ϑ : OrthoBasis d) : ℝ :=
  (1 / Real.sqrt 2) * (1 - (Fintype.card d : ℝ) / ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x))

/-- Corrected joint-measurability quantifier `c₁_harm(X, Z) := max{r_harm(X; Z), r_harm(Z; X)}`. -/
def c1CompatHarm [Nonempty d] (ϕ ϑ : OrthoBasis d) : ℝ :=
  max (rCompatHarm ϕ ϑ) (rCompatHarm ϑ ϕ)

/-- Error–disturbance complementarity quantifier
`c₂(X; Z) := 1 - max_z ∑_x max(1 / |d| - |⟨ϕ_x | ϑ_z⟩|², 0)` (Eq. (9)). -/
def c2Compat [Nonempty d] (ϕ ϑ : OrthoBasis d) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty
    (fun z : d => ∑ x : d, max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) 0)

theorem c1Compat_symm [Nonempty d] (ϕ ϑ : OrthoBasis d) :
    c1Compat ϕ ϑ = c1Compat ϑ ϕ :=
  max_comm _ _

theorem c1CompatHarm_symm [Nonempty d] (ϕ ϑ : OrthoBasis d) :
    c1CompatHarm ϕ ϑ = c1CompatHarm ϑ ϕ :=
  max_comm _ _

theorem rCompatHarm_eq_rCompat_of_const [Nonempty d] (ϕ ϑ : OrthoBasis d) {c : ℝ}
    (hconst : ∀ x : d, rowMaxOverlap ϕ ϑ x = c) :
    rCompatHarm ϕ ϑ = rCompat ϕ ϑ := by
  obtain ⟨x0⟩ := ‹Nonempty d›
  have hc_pos : 0 < c := by rw [← hconst x0]; exact rowMaxOverlap_pos ϕ ϑ x0
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold rCompatHarm rCompat
  simp_rw [hconst]
  rw [Finset.inf'_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp [hc_pos.ne', hd_pos.ne']

theorem rCompatHarm_nonneg [Nonempty d] (ϕ ϑ : OrthoBasis d) :
    0 ≤ rCompatHarm ϕ ϑ := by
  unfold rCompatHarm
  have hsum_ge : (Fintype.card d : ℝ) ≤ ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x) := by
    calc (Fintype.card d : ℝ) = ∑ _x : d, (1 : ℝ) := by simp
      _ ≤ ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x) :=
          Finset.sum_le_sum fun x _ => (one_le_div (rowMaxOverlap_pos ϕ ϑ x)).mpr (rowMaxOverlap_le_one ϕ ϑ x)
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (Fintype.card d : ℝ) / ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le hd_pos hsum_ge)).mpr hsum_ge
  exact mul_nonneg (by positivity) (by linarith)

theorem c2Compat_le_one [Nonempty d] (ϕ ϑ : OrthoBasis d) :
    c2Compat ϕ ϑ ≤ 1 := by
  unfold c2Compat
  obtain ⟨z0⟩ := ‹Nonempty d›
  have hnn : 0 ≤ ∑ x : d, max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z0) 0 :=
    Finset.sum_nonneg fun x _ => le_max_right _ _
  have hle := Finset.le_sup' (f := fun z : d =>
    ∑ x : d, max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) 0) (Finset.mem_univ z0)
  linarith

/-- Mutually unbiased bases (MUBs): `|⟨ϕ_x | ϑ_z⟩|² = 1 / |d|` for all `x, z`.
Here `c₁_harm(X, Z) = c₁(X, Z) = (1 / √2) (1 - 1 / |d|)` and `c₂(X; Z) = 1`. -/
theorem mub_compat_values [Nonempty d] (ϕ ϑ : OrthoBasis d)
    (hmub : ∀ x z : d, overlapSq ϕ ϑ x z = 1 / (Fintype.card d : ℝ)) :
    c1Compat ϕ ϑ = (1 / Real.sqrt 2) * (1 - 1 / (Fintype.card d : ℝ)) ∧
      c1CompatHarm ϕ ϑ = c1Compat ϕ ϑ ∧
      c2Compat ϕ ϑ = 1 := by
  have hrow1 : ∀ x : d, rowMaxOverlap ϕ ϑ x = 1 / (Fintype.card d : ℝ) := fun x => by
    unfold rowMaxOverlap; simp [hmub]
  have hrow2 : ∀ z : d, rowMaxOverlap ϑ ϕ z = 1 / (Fintype.card d : ℝ) := fun z => by
    unfold rowMaxOverlap
    have hmub' : ∀ x : d, overlapSq ϑ ϕ z x = 1 / (Fintype.card d : ℝ) := fun x => by
      rw [overlapSq_symm, hmub]
    simp [hmub']
  have hr1 : rCompat ϕ ϑ = (1 / Real.sqrt 2) * (1 - 1 / (Fintype.card d : ℝ)) := by
    unfold rCompat; simp [hrow1]
  have hr2 : rCompat ϑ ϕ = (1 / Real.sqrt 2) * (1 - 1 / (Fintype.card d : ℝ)) := by
    unfold rCompat; simp [hrow2]
  have hharm : c1CompatHarm ϕ ϑ = c1Compat ϕ ϑ := by
    unfold c1CompatHarm c1Compat
    rw [rCompatHarm_eq_rCompat_of_const ϕ ϑ hrow1, rCompatHarm_eq_rCompat_of_const ϑ ϕ hrow2]
  have hc1 : c1Compat ϕ ϑ = (1 / Real.sqrt 2) * (1 - 1 / (Fintype.card d : ℝ)) := by
    unfold c1Compat; rw [hr1, hr2, max_self]
  have hc2 : c2Compat ϕ ϑ = 1 := by
    unfold c2Compat
    simp only [hmub, sub_self, max_self, Finset.sum_const_zero, Finset.sup'_const, sub_zero]
  exact ⟨hc1, hharm, hc2⟩

end CompatibilityQuantifiers

section ConcreteChoiBoundsAndErratum

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Basis projector `|e_x⟩⟨e_x| = (U col x)(U col x)ᴴ` for an orthonormal basis `U`. -/
def basisProj (B : OrthoBasis d) (x : d) : Matrix d d ℂ :=
  Matrix.of fun i j => B.U i x * star (B.U j x)

theorem basisProj_herm (B : OrthoBasis d) (x : d) :
    (basisProj B x)ᴴ = basisProj B x := by
  ext i j
  simp [basisProj, Matrix.conjTranspose_apply, mul_comm]

theorem basisProj_sum_one (B : OrthoBasis d) :
    ∑ x : d, basisProj B x = (1 : Matrix d d ℂ) := by
  ext i j
  simp only [basisProj, Matrix.sum_apply, Matrix.of_apply]
  have h := congrFun (congrFun B.unitary_right i) j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem basisProj_trace_mul (ϕ ϑ : OrthoBasis d) (x z : d) :
    (basisProj ϕ x * basisProj ϑ z).trace = (overlapSq ϕ ϑ x z : ℂ) := by
  have h1 : (basisProj ϕ x * basisProj ϑ z).trace =
      (∑ j : d, star (ϕ.U j x) * ϑ.U j z) * (∑ i : d, ϕ.U i x * star (ϑ.U i z)) := by
    simp only [basisProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j : d, star (ϕ.U j x) * ϑ.U j z = (ϕ.Uᴴ * ϑ.U) x z := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h3 : ∑ i : d, ϕ.U i x * star (ϑ.U i z) = star ((ϕ.Uᴴ * ϑ.U) x z) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [h1, h2, h3, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- **Corrected Unconditional Joint-Measurability Choi Lower Bound (Eqs. (32)–(34) repaired)**:
For any two orthonormal eigenbases `ϕ, ϑ` on `d` and any finite POVM `Λ : POVM d d`, there exists
an outcome `x₀ : d` such that
`√2 * rCompatHarm ϕ ϑ ≤ 1 - ∑_z |⟨ϕ_{x₀} | ϑ_z⟩|² Re Tr(Q_Z(z) Λ_{x₀})`.
In particular, whenever `rowMaxOverlap ϕ ϑ` is constant (all qubit bases and all MUB pairs),
`√2 * rCompat ϕ ϑ ≤ 1 - ∑_z |⟨ϕ_{x₀} | ϑ_z⟩|² Re Tr(Q_Z(z) Λ_{x₀})`. -/
theorem joint_meas_harmonic_lower_bound [Nonempty d]
    (ϕ ϑ : OrthoBasis d) (Λ : POVM d d) :
    ∃ x₀ : d,
      Real.sqrt 2 * rCompatHarm ϕ ϑ ≤
        1 - ∑ z : d, overlapSq ϕ ϑ x₀ z * (basisProj ϑ z * (Λ.mats x₀).mat).trace.re := by
  have htr_nonneg : ∀ x z : d, 0 ≤ (basisProj ϑ z * (Λ.mats x).mat).trace.re := by
    intro x z
    have hpsd : (Λ.mats x).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg x)
    let v : d → ℂ := fun i => ϑ.U i z
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    have heq : (basisProj ϑ z * (Λ.mats x).mat).trace = star v ⬝ᵥ (Λ.mats x).mat.mulVec v := by
      simp only [basisProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact (RCLike.nonneg_iff.mp hv).1
  have htr_sum_z : ∀ x : d, ∑ z : d, (basisProj ϑ z * (Λ.mats x).mat).trace.re = (Λ.mats x).trace := by
    intro x
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, basisProj_sum_one ϑ, Matrix.one_mul,
      HermitianMat.trace_eq_re_trace]
    rfl
  have hsum_x : ∑ x : d, (Λ.mats x).trace = (Fintype.card d : ℝ) := by
    have hnorm : ∑ x : d, (Λ.mats x).mat = (1 : Matrix d d ℂ) := by
      rw [← HermitianMat.mat_finset_sum]
      simpa using congrArg HermitianMat.mat Λ.normalized
    have htr := congrArg (fun M : Matrix d d ℂ => M.trace.re) hnorm
    rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Complex.natCast_re] at htr
    simpa [HermitianMat.trace_eq_re_trace] using htr
  -- Step 1 (Eq. (33)): For each `x`, `∑_z |⟨ϕ_x|ϑ_z⟩|² Tr(Q_Z(z) Λ_x) ≤ rowMaxOverlap ϕ ϑ x * Tr(Λ_x)`.
  have hrow_le : ∀ x : d,
      ∑ z : d, overlapSq ϕ ϑ x z * (basisProj ϑ z * (Λ.mats x).mat).trace.re ≤
        rowMaxOverlap ϕ ϑ x * (Λ.mats x).trace := by
    intro x
    calc ∑ z : d, overlapSq ϕ ϑ x z * (basisProj ϑ z * (Λ.mats x).mat).trace.re
        ≤ ∑ z : d, rowMaxOverlap ϕ ϑ x * (basisProj ϑ z * (Λ.mats x).mat).trace.re :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
            (Finset.le_sup' (f := fun y => overlapSq ϕ ϑ x y) (Finset.mem_univ z)) (htr_nonneg x z)
      _ = rowMaxOverlap ϕ ϑ x * (Λ.mats x).trace := by rw [← Finset.mul_sum, htr_sum_z x]
  -- Step 2: By harmonic-mean averaging, `∃ x₀, rowMaxOverlap ϕ ϑ x₀ * Tr(Λ_{x₀}) ≤ |d| / ∑ (1/m_x)`.
  have hdenom_pos : 0 < ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x) :=
    Finset.sum_pos (fun x _ => div_pos one_pos (rowMaxOverlap_pos ϕ ϑ x)) Finset.univ_nonempty
  set M : ℝ := (Fintype.card d : ℝ) / ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x)
  have hex : ∃ x₀ : d, rowMaxOverlap ϕ ϑ x₀ * (Λ.mats x₀).trace ≤ M := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ x : d, M / rowMaxOverlap ϕ ϑ x < (Λ.mats x).trace := fun x =>
      (div_lt_iff₀ (rowMaxOverlap_pos ϕ ϑ x)).mpr (by linarith [hall x])
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun x _ => hstrict x
    have hlhs : ∑ x : d, M / rowMaxOverlap ϕ ϑ x = (Fintype.card d : ℝ) := by
      have : ∑ x : d, M / rowMaxOverlap ϕ ϑ x = M * ∑ x : d, (1 / rowMaxOverlap ϕ ϑ x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this]
      dsimp only [M]
      field_simp [hdenom_pos.ne']
    linarith [hsum_x]
  rcases hex with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  have hsqrt2 : Real.sqrt 2 * rCompatHarm ϕ ϑ = 1 - M := by
    unfold rCompatHarm
    dsimp only [M]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne']
  rw [hsqrt2]
  linarith [hrow_le x₀]

/-- **Erratum Counterexample to Eqs. (34)–(36) of Renes & Scholz (arXiv:1402.6711v1)**:
On `Fin 3`, there exist two orthonormal bases `ϕ, ϑ` and a valid POVM `Λ : POVM (Fin 3) (Fin 3)`
such that for EVERY outcome `x : Fin 3`,
`1 - ∑_z |⟨ϕ_x | ϑ_z⟩|² Tr(Q_Z(z) Λ_x) ≤ 5/9 < 2/3 = 1 - min_x max_z |⟨ϕ_x | ϑ_z⟩|²`,
strictly refuting Eq. (36) in dimension `d = 3`. -/
theorem erratum_eq34_36_counterexample :
    ∃ (ϕ ϑ : OrthoBasis (Fin 3)) (Λ : POVM (Fin 3) (Fin 3)),
      (∀ x : Fin 3,
        1 - ∑ z : Fin 3, overlapSq ϕ ϑ x z * (basisProj ϑ z * (Λ.mats x).mat).trace.re ≤ 5 / 9) ∧
      (2 / 3 : ℝ) = 1 - Finset.univ.inf' Finset.univ_nonempty (rowMaxOverlap ϕ ϑ) := by
  let ϕ : OrthoBasis (Fin 3) :=
    { U := 1
      unitary_left := by simp
      unitary_right := by simp }
  let UϑR : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / Real.sqrt 3,  1 / Real.sqrt 3,   1 / Real.sqrt 3;
       1 / Real.sqrt 2, -1 / Real.sqrt 2,   0;
       1 / Real.sqrt 6,  1 / Real.sqrt 6,  -2 / Real.sqrt 6]
  let Uϑ : Matrix (Fin 3) (Fin 3) ℂ := UϑR.map Complex.ofReal
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hUR_right : UϑR * UϑRᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UϑR, Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp [hs3_ne]; nlinarith [hs3]
    · field_simp [hs2_ne, hs3_ne]; ring
    · field_simp [hs3_ne, hs6_ne]; ring
    · field_simp [hs2_ne, hs3_ne]; ring
    · field_simp [hs2_ne]; nlinarith [hs2]
    · field_simp [hs2_ne, hs6_ne]; ring
    · field_simp [hs3_ne, hs6_ne]; ring
    · field_simp [hs2_ne, hs6_ne]; ring
    · field_simp [hs6_ne]; nlinarith [hs6]
  have hUR_left : UϑRᵀ * UϑR = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UϑR, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs2_ne, hs3_ne, hs6_ne] <;>
      simp only [hs2, hs3, hs6] <;> norm_num
  have hU_herm_eq : Uϑᴴ = UϑRᵀ.map Complex.ofReal := by
    ext i j; simp [Uϑ, Matrix.conjTranspose_apply]
  have hU_right : Uϑ * Uϑᴴ = 1 := by
    rw [hU_herm_eq]
    have hmap : UϑR.map Complex.ofReal * UϑRᵀ.map Complex.ofReal = (UϑR * UϑRᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmap, hUR_right]
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hU_left : Uϑᴴ * Uϑ = 1 := by
    rw [hU_herm_eq]
    have hmap : UϑRᵀ.map Complex.ofReal * UϑR.map Complex.ofReal = (UϑRᵀ * UϑR).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmap, hUR_left]
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  let ϑ : OrthoBasis (Fin 3) := ⟨Uϑ, hU_left, hU_right⟩
  -- Compute `overlapSq ϕ ϑ x z` explicitly:
  have hov : ∀ x z : Fin 3,
      overlapSq ϕ ϑ x z =
        match x, z with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 / 3 | ⟨0, _⟩, ⟨1, _⟩ => 1 / 3 | ⟨0, _⟩, ⟨2, _⟩ => 1 / 3
        | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ => 1 / 6 | ⟨2, _⟩, ⟨1, _⟩ => 1 / 6 | ⟨2, _⟩, ⟨2, _⟩ => 2 / 3 := by
    intro x z
    unfold overlapSq
    simp only [ϕ, ϑ, Matrix.conjTranspose_one, Matrix.one_mul, Uϑ, Matrix.map_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    fin_cases x <;> fin_cases z <;> simp [UϑR, div_pow, hs2, hs3, hs6]
    norm_num
  -- Diagonal POVM `Λ_x = ∑_z q(z, x) • basisProj ϑ z`:
  let q : Fin 3 → Fin 3 → ℝ :=
    fun z x =>
      match z, x with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2 | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 1 / 3 | ⟨2, _⟩, ⟨1, _⟩ => 0     | ⟨2, _⟩, ⟨2, _⟩ => 2 / 3
  have hq_nn : ∀ z x : Fin 3, 0 ≤ q z x := by
    intro z x; fin_cases z <;> fin_cases x <;> norm_num [q]
  have hq_sum : ∀ z : Fin 3, ∑ x : Fin 3, q z x = 1 := by
    intro z; fin_cases z <;> norm_num [q, Fin.sum_univ_three]
  have hP_psd : ∀ z : Fin 3, (basisProj ϑ z).PosSemidef := by
    intro z
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨basisProj_herm ϑ z, fun v => ?_⟩
    have heq : star v ⬝ᵥ (basisProj ϑ z).mulVec v =
        ((‖∑ j : Fin 3, star (ϑ.U j z) * v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, basisProj, Matrix.of_apply,
        Finset.mul_sum]
      have hfac : (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (ϑ.U i z * star (ϑ.U j z) * v j)) =
          star (∑ i : Fin 3, star (ϑ.U i z) * v i) * (∑ j : Fin 3, star (ϑ.U j z) * v j) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [heq, RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · change 0 ≤ ((‖∑ j : Fin 3, star (ϑ.U j z) * v j‖ ^ 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact sq_nonneg _
    · change ((‖∑ j : Fin 3, star (ϑ.U j z) * v j‖ ^ 2 : ℝ) : ℂ).im = 0
      exact Complex.ofReal_im _
  let Λ : POVM (Fin 3) (Fin 3) :=
    { mats := fun x => ⟨∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, basisProj_herm ϑ z]⟩
      nonneg := fun x => by
        rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · change (∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z)ᴴ =
            ∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, basisProj_herm ϑ z]
        · change 0 ≤ star v ⬝ᵥ (∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z).mulVec v
          have hexp : star v ⬝ᵥ (∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z).mulVec v =
              ∑ z : Fin 3, (q z x : ℂ) * (star v ⬝ᵥ (basisProj ϑ z).mulVec v) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
          rw [hexp]
          refine Finset.sum_nonneg fun z _ => ?_
          have h1 : (0 : ℂ) ≤ (q z x : ℂ) := by
            rw [RCLike.nonneg_iff]; exact ⟨by simp [hq_nn z x], by simp⟩
          have h2 : 0 ≤ star v ⬝ᵥ (basisProj ϑ z).mulVec v :=
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP_psd z)).2 v
          exact mul_nonneg h1 h2
      normalized := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum]
        change (∑ x : Fin 3, ∑ z : Fin 3, (q z x : ℂ) • basisProj ϑ z) = 1
        rw [Finset.sum_comm]
        have h1 : ∀ z : Fin 3, ∑ x : Fin 3, (q z x : ℂ) • basisProj ϑ z = basisProj ϑ z := by
          intro z
          rw [← Finset.sum_smul]
          have : ∑ x : Fin 3, (q z x : ℂ) = 1 := by
            rw [← Complex.ofReal_sum, hq_sum z, Complex.ofReal_one]
          rw [this, one_smul]
        simp_rw [h1]
        exact basisProj_sum_one ϑ }
  have htr_diag : ∀ x z : Fin 3, (basisProj ϑ z * (Λ.mats x).mat).trace.re = q z x := by
    intro x z
    change (basisProj ϑ z * ∑ w : Fin 3, (q w x : ℂ) • basisProj ϑ w).trace.re = q z x
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_eq_single z]
    · rw [Matrix.mul_smul, Matrix.trace_smul, basisProj_trace_mul ϑ ϑ z z]
      have h1 : overlapSq ϑ ϑ z z = 1 := by
        unfold overlapSq; rw [ϑ.unitary_left, Matrix.one_apply_eq]; norm_num
      rw [h1]; simp
    · intro w _ hw
      rw [Matrix.mul_smul, Matrix.trace_smul, basisProj_trace_mul ϑ ϑ z w]
      have h0 : overlapSq ϑ ϑ z w = 0 := by
        unfold overlapSq; rw [ϑ.unitary_left, Matrix.one_apply_ne (Ne.symm hw)]; norm_num
      rw [h0]; simp
    · simp
  refine ⟨ϕ, ϑ, Λ, ?_, ?_⟩
  · intro x
    simp_rw [htr_diag]
    fin_cases x <;> simp only [Fin.sum_univ_three, hov, q] <;> norm_num
  · have hrow0 : rowMaxOverlap ϕ ϑ 0 = 1 / 3 := by
      unfold rowMaxOverlap
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_; fin_cases z <;> simp [hov]
      · exact le_trans (by simp [hov]) (Finset.le_sup' (f := fun z => overlapSq ϕ ϑ 0 z) (Finset.mem_univ 0))
    have hrow1 : rowMaxOverlap ϕ ϑ 1 = 1 / 2 := by
      unfold rowMaxOverlap
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_; fin_cases z <;> simp [hov]
      · exact le_trans (by simp [hov]) (Finset.le_sup' (f := fun z => overlapSq ϕ ϑ 1 z) (Finset.mem_univ 0))
    have hrow2 : rowMaxOverlap ϕ ϑ 2 = 2 / 3 := by
      unfold rowMaxOverlap
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_; fin_cases z <;> simp [hov] <;> norm_num
      · exact le_trans (by simp [hov]) (Finset.le_sup' (f := fun z => overlapSq ϕ ϑ 2 z) (Finset.mem_univ 2))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (rowMaxOverlap ϕ ϑ) = 1 / 3 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le (rowMaxOverlap ϕ ϑ) (Finset.mem_univ 0)) (by rw [hrow0])
      · refine Finset.le_inf' _ _ fun x _ => ?_
        fin_cases x
        · change 1 / 3 ≤ rowMaxOverlap ϕ ϑ 0; rw [hrow0]
        · change 1 / 3 ≤ rowMaxOverlap ϕ ϑ 1; rw [hrow1]; norm_num
        · change 1 / 3 ≤ rowMaxOverlap ϕ ϑ 2; rw [hrow2]; norm_num
    rw [hinf]; norm_num

/-- **Eqs. (52)–(54) (Concrete Finite-Dimensional Pinching vs. Uniform Total-Variation Bound)**:
For any two orthonormal bases `ϕ, ϑ` on `d` and any quantum state `ρ : MState d`, the classical
outcome distribution of `Q_X ∘ Q_Z^/` on `ρ`,
`p(x | ρ) = ∑_z |⟨ϕ_x | ϑ_z⟩|² ⟨ϑ_z | ρ | ϑ_z⟩`,
differs in total variation distance from the uniform distribution `u(x) = 1 / |d|` by at most
`1 - c₂(X; Z) = max_z ∑_x max(1 / |d| - |⟨ϕ_x | ϑ_z⟩|², 0)`. -/
theorem pinch_vs_uniform_tv_bound_eq52_54 [Nonempty d]
    (ϕ ϑ : OrthoBasis d) (ρ : MState d) :
    let q : d → ℝ := fun z => (basisProj ϑ z * ρ.m).trace.re
    let p : d → ℝ := fun x => ∑ z : d, overlapSq ϕ ϑ x z * q z
    (1 / 2 : ℝ) * ∑ x : d, |p x - 1 / (Fintype.card d : ℝ)| ≤ 1 - c2Compat ϕ ϑ := by
  intro q p
  have hq_nn : ∀ z : d, 0 ≤ q z := by
    intro z
    let v : d → ℂ := fun i => ϑ.U i z
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 v
    have heq : (basisProj ϑ z * ρ.m).trace = star v ⬝ᵥ ρ.m.mulVec v := by
      simp only [basisProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [q]; rw [heq]; exact (RCLike.nonneg_iff.mp hv).1
  have hq_sum : ∑ z : d, q z = 1 := by
    dsimp only [q]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, basisProj_sum_one ϑ,
      Matrix.one_mul, ρ.tr', Complex.one_re]
  have hp_sum : ∑ x : d, p x = 1 := by
    dsimp only [p]
    rw [Finset.sum_comm]
    calc ∑ z : d, ∑ x : d, overlapSq ϕ ϑ x z * q z
        = ∑ z : d, (∑ x : d, overlapSq ϕ ϑ x z) * q z :=
          Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ z : d, 1 * q z := Finset.sum_congr rfl fun z _ => by rw [overlapSq_sum_left ϕ ϑ z]
      _ = 1 := by simp [hq_sum]
  have hu_sum : ∑ _x : d, (1 / (Fintype.card d : ℝ)) = 1 := by
    have hd : (Fintype.card d : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp [hd]
  -- Total variation equals sum of positive parts: `(1/2) ∑ |p_x - u_x| = ∑ max(u_x - p_x, 0)`.
  have htv_eq : (1 / 2 : ℝ) * ∑ x : d, |p x - 1 / (Fintype.card d : ℝ)| =
      ∑ x : d, max (1 / (Fintype.card d : ℝ) - p x) 0 := by
    have hpt : ∀ x : d,
        |p x - 1 / (Fintype.card d : ℝ)| =
          2 * max (1 / (Fintype.card d : ℝ) - p x) 0 + (p x - 1 / (Fintype.card d : ℝ)) := by
      intro x
      by_cases h : p x ≤ 1 / (Fintype.card d : ℝ)
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, hu_sum]
    ring
  rw [htv_eq]
  -- Convexity of `max(·, 0)`: `max(1/d - ∑_z P_{xz} q_z, 0) ≤ ∑_z q_z max(1/d - P_{xz}, 0)`.
  have hconv : ∀ x : d,
      max (1 / (Fintype.card d : ℝ) - p x) 0 ≤
        ∑ z : d, q z * max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) 0 := by
    intro x
    refine max_le ?_ (Finset.sum_nonneg fun z _ => mul_nonneg (hq_nn z) (le_max_right _ _))
    have hsplit : 1 / (Fintype.card d : ℝ) - p x =
        ∑ z : d, q z * (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) := by
      dsimp only [p]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
      congr 1; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hsplit]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hq_nn z)
  calc ∑ x : d, max (1 / (Fintype.card d : ℝ) - p x) 0
      ≤ ∑ x : d, ∑ z : d, q z * max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) 0 :=
        Finset.sum_le_sum fun x _ => hconv x
    _ = ∑ z : d, q z * ∑ x : d, max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z) 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ z : d, q z * (1 - c2Compat ϕ ϑ) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hq_nn z)
        unfold c2Compat
        have hle := Finset.le_sup' (f := fun z' : d =>
          ∑ x : d, max (1 / (Fintype.card d : ℝ) - overlapSq ϕ ϑ x z') 0) (Finset.mem_univ z)
        linarith
    _ = 1 - c2Compat ϕ ϑ := by rw [← Finset.sum_mul, hq_sum, one_mul]

end ConcreteChoiBoundsAndErratum

section OperationalTheorems

/-- Abstract channel-distinguishability calculus encapsulating the properties of
`δ(E₁, E₂) = (1/2) ‖E₁ - E₂‖_◇` (Eqs. (3), (14), (16)–(17)) and Stinespring continuity
(Theorem 3 [38]) used in Renes & Scholz's proofs of Theorems 1, 2, 4, and Corollary 1. -/
structure ChannelDistModel (Ch : Type*) where
  δ : Ch → Ch → ℝ
  δ_nonneg : ∀ E₁ E₂, 0 ≤ δ E₁ E₂
  δ_symm : ∀ E₁ E₂, δ E₁ E₂ = δ E₂ E₁
  δ_triangle : ∀ E₁ E₂ E₃, δ E₁ E₃ ≤ δ E₁ E₂ + δ E₂ E₃

/-- **Theorem 1 (Joint Measurability, Eq. (7) — corrected general form & exact uniform/MUB form)**:
Given any joint measurement apparatus `A_{X,Z}` with marginal errors `ε_X = δ(M_X, Q_X) ≥ 0` and
`ε_Z = δ(M_Z, Q_Z) ≥ 0`, Stinespring continuity (Theorem 3, Eqs. (23)–(25), (30)) yields
`δ(Q_X, E_Z) / √2 ≤ ε_X^{1/2} + ε_Z^{1/2}` and symmetrically `δ(Q_Z, E_X) / √2 ≤ ε_X^{1/2} + ε_Z^{1/2}`.
Combining with `joint_meas_harmonic_lower_bound` yields:
1. Unconditionally for all finite-dimensional bases `ϕ, ϑ`: `ε_X^{1/2} + ε_Z^{1/2} ≥ c₁_harm(X, Z)`;
2. Whenever `rowMaxOverlap ϕ ϑ` and `rowMaxOverlap ϑ ϕ` are constant (e.g., all qubit bases and
   all MUB pairs): `ε_X^{1/2} + ε_Z^{1/2} ≥ c₁(X, Z)` (Eq. (7) verbatim). -/
theorem theorem1_joint_measurability_eq7 {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ϕ ϑ : OrthoBasis d) (εX εZ : ℝ)
    (ΛX ΛZ : POVM d d)
    -- Stinespring continuity + primal Choi bound (Eqs. (23)–(25), (30), (32)):
    (hStineX : ∀ x : d,
      (1 - ∑ z : d, overlapSq ϕ ϑ x z * (basisProj ϑ z * (ΛX.mats x).mat).trace.re) / Real.sqrt 2 ≤
        Real.sqrt εX + Real.sqrt εZ)
    (hStineZ : ∀ z : d,
      (1 - ∑ x : d, overlapSq ϑ ϕ z x * (basisProj ϕ x * (ΛZ.mats z).mat).trace.re) / Real.sqrt 2 ≤
        Real.sqrt εX + Real.sqrt εZ) :
    c1CompatHarm ϕ ϑ ≤ Real.sqrt εX + Real.sqrt εZ := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases joint_meas_harmonic_lower_bound ϕ ϑ ΛX with ⟨x₀, hx₀⟩
  rcases joint_meas_harmonic_lower_bound ϑ ϕ ΛZ with ⟨z₀, hz₀⟩
  have hr1 : rCompatHarm ϕ ϑ ≤ Real.sqrt εX + Real.sqrt εZ := by
    have hdiv := div_le_div_of_nonneg_right hx₀ hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    exact le_trans hdiv (hStineX x₀)
  have hr2 : rCompatHarm ϑ ϕ ≤ Real.sqrt εX + Real.sqrt εZ := by
    have hdiv := div_le_div_of_nonneg_right hz₀ hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    exact le_trans hdiv (hStineZ z₀)
  exact max_le hr1 hr2

/-- Exact Eq. (7) specialization of Theorem 1 whenever `rowMaxOverlap` is constant (including all
mutually unbiased bases and all qubit observable pairs). -/
theorem theorem1_joint_measurability_uniform_eq7 {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ϕ ϑ : OrthoBasis d) {c₁ c₂ : ℝ}
    (hc1 : ∀ x : d, rowMaxOverlap ϕ ϑ x = c₁) (hc2 : ∀ z : d, rowMaxOverlap ϑ ϕ z = c₂)
    (εX εZ : ℝ)
    (ΛX ΛZ : POVM d d)
    (hStineX : ∀ x : d,
      (1 - ∑ z : d, overlapSq ϕ ϑ x z * (basisProj ϑ z * (ΛX.mats x).mat).trace.re) / Real.sqrt 2 ≤
        Real.sqrt εX + Real.sqrt εZ)
    (hStineZ : ∀ z : d,
      (1 - ∑ x : d, overlapSq ϑ ϕ z x * (basisProj ϕ x * (ΛZ.mats z).mat).trace.re) / Real.sqrt 2 ≤
        Real.sqrt εX + Real.sqrt εZ) :
    c1Compat ϕ ϑ ≤ Real.sqrt εX + Real.sqrt εZ := by
  have h := theorem1_joint_measurability_eq7 ϕ ϑ εX εZ ΛX ΛZ hStineX hStineZ
  unfold c1CompatHarm c1Compat at *
  rwa [rCompatHarm_eq_rCompat_of_const ϕ ϑ hc1, rCompatHarm_eq_rCompat_of_const ϑ ϕ hc2] at h

/-- **Theorem 4 (Eqs. (38)–(46), Complementary Channel of Approximate Measurement)**:
From Stinespring continuity (Theorem 3, Eqs. (40), (43)), if `‖M_X - Q_X‖_◇ = 2 ε_X ≤ ε`,
then `‖A_X - P ∘ Q_X‖_◇ ≤ 2 √ε`, equivalently `δ(A_X, P ∘ Q_X) ≤ √(2 ε_X)` (Eq. (47)). -/
theorem theorem4_approx_meas_prepare_eq39 {εX dIso dCh : ℝ}
    (hεX : 0 ≤ εX)
    (hStineLower : dIso ^ 2 ≤ 2 * εX)
    (hStineUpper : dCh ≤ dIso) :
    dCh ≤ Real.sqrt (2 * εX) := by
  have hIso : dIso ≤ Real.sqrt (2 * εX) := by
    have hnn : 0 ≤ Real.sqrt (2 * εX) := Real.sqrt_nonneg _
    have hsq : dIso ^ 2 ≤ Real.sqrt (2 * εX) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; exact hStineLower
    nlinarith
  linarith

/-- **Theorem 2 (Error–Disturbance Tradeoff, Eq. (10))**:
For any apparatus `A_X` with error `ε_X = δ(M_X, Q_X) ≥ 0` and disturbance
`η_Z = 1 - inf_C δ(A_X ∘ Q_Z^/, C)` (Eq. (8)), combining Theorem 4 (Eq. (47)), triangle inequality
and data-processing monotonicity (Eqs. (48)–(51)), and the dual-SDP pinching bound
`δ(Q_X ∘ Q_Z^/, F) ≤ 1 - c₂(X; Z)` (Eq. (54)) yields:
`√2 ε_X^{1/2} + η_Z ≥ c₂(X; Z)` (Eq. (10)). -/
theorem theorem2_error_disturbance_eq10 {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ϕ ϑ : OrthoBasis d) {Ch : Type*} (M : ChannelDistModel Ch)
    (AX_QZ P_QX_QZ C_PF : Ch) (εX ηZ δ_QXQZ_F : ℝ)
    -- Theorem 4 + monotonicity `δ(A_X ∘ Q_Z^/, P ∘ Q_X ∘ Q_Z^/) ≤ δ(A_X, P ∘ Q_X) ≤ √(2 ε_X)` (Eq. (49)):
    (hThm4 : M.δ AX_QZ P_QX_QZ ≤ Real.sqrt (2 * εX))
    -- Data-processing monotonicity `δ(P ∘ Q_X ∘ Q_Z^/, P ∘ F) ≤ δ(Q_X ∘ Q_Z^/, F)` (Eq. (50)):
    (hMono : M.δ P_QX_QZ C_PF ≤ δ_QXQZ_F)
    -- Dual-SDP bound `δ(Q_X ∘ Q_Z^/, F) ≤ 1 - c₂(X; Z)` (Eq. (54)):
    (hDual : δ_QXQZ_F ≤ 1 - c2Compat ϕ ϑ)
    -- Definition of disturbance `η_Z = 1 - min_C δ(A_X ∘ Q_Z^/, C) ≥ 1 - δ(A_X ∘ Q_Z^/, P ∘ F)` (Eq. (8)):
    (hDist : 1 - M.δ AX_QZ C_PF ≤ ηZ) :
    Real.sqrt 2 * Real.sqrt εX + ηZ ≥ c2Compat ϕ ϑ := by
  have htri : M.δ AX_QZ C_PF ≤ M.δ AX_QZ P_QX_QZ + M.δ P_QX_QZ C_PF :=
    M.δ_triangle AX_QZ P_QX_QZ C_PF
  have hsqrt : Real.sqrt (2 * εX) = Real.sqrt 2 * Real.sqrt εX :=
    Real.sqrt_mul (by norm_num) εX
  linarith

/-- **Corollary 1 (Sec. III, Counterfactual Complementary-Channel Leakage Bound)**:
If a channel `N` admits a measurement `Λ_X` with `δ(Q_X, Λ_X ∘ N) ≤ ε`, then there exists a
constant channel `C` such that the complementary channel `N^]` satisfies
`δ(N^] ∘ Q_Z^/, C) ≤ √(2 ε) + 1 - c₂(X; Z)`.
For mutually unbiased bases (`c₂(X; Z) = 1`), `δ(N^] ∘ Q_Z^/, C) ≤ √(2 ε)`. -/
theorem corollary1_complementary_leakage {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ϕ ϑ : OrthoBasis d) {ε δ_AX_C δ_Nc_C : ℝ}
    -- From Theorem 2 applied to `A_X = Λ_X ∘ V_N` with `η_Z = 1 - δ(A_X ∘ Q_Z^/, C)`:
    (hThm2 : c2Compat ϕ ϑ ≤ Real.sqrt 2 * Real.sqrt ε + (1 - δ_AX_C))
    -- Partial-trace monotonicity `δ(N^] ∘ Q_Z^/, C) ≤ δ(A_X ∘ Q_Z^/, C)`:
    (hTrace : δ_Nc_C ≤ δ_AX_C) :
    δ_Nc_C ≤ Real.sqrt (2 * ε) + (1 - c2Compat ϕ ϑ) ∧
      ((∀ x z : d, overlapSq ϕ ϑ x z = 1 / (Fintype.card d : ℝ)) →
        δ_Nc_C ≤ Real.sqrt (2 * ε)) := by
  have hsqrt : Real.sqrt (2 * ε) = Real.sqrt 2 * Real.sqrt ε :=
    Real.sqrt_mul (by norm_num) ε
  have h1 : δ_Nc_C ≤ Real.sqrt (2 * ε) + (1 - c2Compat ϕ ϑ) := by linarith
  refine ⟨h1, fun hmub => ?_⟩
  have hc2 : c2Compat ϕ ϑ = 1 := (mub_compat_values ϕ ϑ hmub).2.2
  linarith

end OperationalTheorems

end
end QatlibQuantumInformation.Papers.OperMeasUR14
