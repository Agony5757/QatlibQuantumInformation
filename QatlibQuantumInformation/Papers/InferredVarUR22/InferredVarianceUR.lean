module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Inferred-Variance Uncertainty Relations in the Presence of Quantum Entanglement

Formalization of:
Shrobona Bagchi, Chandan Datta, and Pankaj Agrawal,
*Inferred-variance uncertainty relations in the presence of quantum entanglement*,
Phys. Rev. A 106, 022203 (2022), doi:10.1103/PhysRevA.106.022203,
arXiv:1909.11486v2.

## Main results
* `pauliDir`, `pauliProj`, `blochA`, `blochB`, `corrMat`, `localVarA`, `localVarB`, `connCorr`,
  `gWitness`, `inferredVar`: exact two-qubit Bloch/Fano expansion, connected correlator Eq. (10),
  mixed-state entanglement witness `G(ρ_AB) = ∑_{i,j} CC(σ_i, σ_j)²` Eq. (12), and Reid inferred
  variance Eq. (7).
* `connCorr_sq_le_gWitness`: unconditional proof that `CC(σ_n, σ_m)² ≤ G(ρ_AB)` for all unit
  Bloch vectors `n, m ∈ ℝ³` via Cauchy–Schwarz.
* `inferredVar_eq_localVar_sub_cc_sq` (Eq. (20)) and `theorem_sum_inferred_var_eq`
  (Sec. III.A.1, Theorem, Eq. (13)): exact two-qubit inferred-variance identity
  `Δ²S_inf + Δ²Q_inf = Δ²S_A + Δ²Q_A - (CC(S,S)² / Δ²S_B + CC(Q,Q)² / Δ²Q_B)`.
* `localVarA_sum_ge_one_sub_abs_dot`: unconditional qubit state-independent bound
  `1 - |n · m| ≤ Δ²S_A + Δ²Q_A` (used in Eq. (26)).
* `proposition1_sum_ccmax_bound`, `proposition2_sum_gWitness_bound`,
  `proposition3_prod_ccmax_bound`, `proposition4_prod_gWitness_bound`
  (Propositions 1–4, Eqs. (23)–(32)): sum and product inferred-variance uncertainty bounds in terms
  of maximum connected correlator / concurrence and `G(ρ_AB)`.
* `example_pure_schmidt_state` (Eqs. (33)–(34)) and `example_werner_state` (Eq. (35)): exact
  evaluation on `|Ψ(θ)⟩ = cos θ |00⟩ + sin θ |11⟩` (saturating Proposition 1) and the two-qubit
  Werner state `ρ_W(p)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.InferredVarUR22

open scoped BigOperators ComplexOrder Matrix

/-! ### Pauli basis, two-qubit Bloch/Fano parameters, and connected correlators -/

section TwoQubitPauli

/-- Standard single-qubit Pauli matrices indexed by `Fin 3` (`0 ↦ σ_x`, `1 ↦ σ_y`, `2 ↦ σ_z`). -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Unit-vector predicate on `ℝ³ = Fin 3 → ℝ`. -/
def IsUnitVec3 (n : Fin 3 → ℝ) : Prop :=
  ∑ i : Fin 3, (n i) ^ 2 = 1

/-- Directional Pauli observable `σ_n = n · σ = ∑_i n_i σ_i`. -/
def pauliDir (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 3, (n i : ℂ) • pauliMat i

/-- Projective eigen-projector `(I + s · σ_n) / 2` for outcome sign `s ∈ {+1, -1}`. -/
def pauliProj (n : Fin 3 → ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • pauliDir n)

/-- Kronecker product of two `2 × 2` matrices on `Fin 2 × Fin 2`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) A B

/-- Local Bloch vector component `r_i = Re Tr((σ_i ⊗ I) ρ)` on subsystem A (Eq. (14)). -/
def blochA (ρ : MState (Fin 2 × Fin 2)) (i : Fin 3) : ℝ :=
  ((kron2 (pauliMat i) 1 * ρ.m).trace).re

/-- Local Bloch vector component `s_j = Re Tr((I ⊗ σ_j) ρ)` on subsystem B (Eq. (14)). -/
def blochB (ρ : MState (Fin 2 × Fin 2)) (j : Fin 3) : ℝ :=
  ((kron2 1 (pauliMat j) * ρ.m).trace).re

/-- Correlation tensor component `t_{ij} = Re Tr((σ_i ⊗ σ_j) ρ)` (Eq. (14)). -/
def corrMat (ρ : MState (Fin 2 × Fin 2)) (i j : Fin 3) : ℝ :=
  ((kron2 (pauliMat i) (pauliMat j) * ρ.m).trace).re

/-- Euclidean inner product on `ℝ³ = Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Bilinear correlation form `nᵀ T m = ∑_{i,j} n_i m_j t_{ij}`. -/
def bilinearCorr (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, n i * m j * corrMat ρ i j

/-- Local variance `Δ²(σ_n)_A = 1 - (n · r)²` on party A (Eq. (15)). -/
def localVarA (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) : ℝ :=
  1 - (dot3 n (blochA ρ)) ^ 2

/-- Local variance `Δ²(σ_n)_B = 1 - (n · s)²` on party B (Eq. (15)). -/
def localVarB (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) : ℝ :=
  1 - (dot3 n (blochB ρ)) ^ 2

/-- Bipartite connected correlator `CC(σ_n, σ_m) = nᵀ T m - (n · r)(m · s)` (Eqs. (10), (17)). -/
def connCorr (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ) : ℝ :=
  bilinearCorr ρ n m - dot3 n (blochA ρ) * dot3 m (blochB ρ)

/-- Connected correlation matrix entries `C_{ij} = t_{ij} - r_i s_j = CC(σ_i, σ_j)`. -/
def connCorrEntry (ρ : MState (Fin 2 × Fin 2)) (i j : Fin 3) : ℝ :=
  corrMat ρ i j - blochA ρ i * blochB ρ j

/-- Mixed-state two-qubit entanglement witness `G(ρ_AB) = ∑_{i,j=1}^3 CC(σ_i, σ_j)²` (Eq. (12)). -/
def gWitness (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (connCorrEntry ρ i j) ^ 2

theorem pauliMat_isHermitian (i : Fin 3) : (pauliMat i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauliMat]

theorem pauliDir_isHermitian (n : Fin 3 → ℝ) : (pauliDir n).IsHermitian := by
  unfold pauliDir Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (pauliMat_isHermitian i).eq]

/-- For every unit vector `n ∈ ℝ³`, `(n · σ)² = I₂`. -/
theorem pauliDir_sq_eq_one {n : Fin 3 → ℝ} (hn : IsUnitVec3 n) :
    pauliDir n * pauliDir n = 1 := by
  have hsum : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    have hR : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
      simpa [IsUnitVec3, Fin.sum_univ_three] using hn
    exact_mod_cast hR
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliDir, pauliMat, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply]
  · linear_combination hsum - (n 1 : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hsum - (n 1 : ℂ) ^ 2 * Complex.I_sq

/-- Connected correlator `CC(σ_n, σ_m)` equals the bilinear form `∑_{i,j} n_i m_j C_{ij}`. -/
theorem connCorr_eq_sum_entries (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ) :
    connCorr ρ n m = ∑ i : Fin 3, ∑ j : Fin 3, n i * m j * connCorrEntry ρ i j := by
  unfold connCorr bilinearCorr dot3 connCorrEntry
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Unconditional Cauchy–Schwarz bound connecting any directional connected correlator to the
mixed-state witness `G(ρ_AB)` (used in Propositions 2 and 4):
for every two-qubit state `ρ` and all unit vectors `n, m ∈ ℝ³`,
`CC(σ_n, σ_m)² ≤ G(ρ_AB)`. -/
theorem connCorr_sq_le_gWitness (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m) :
    (connCorr ρ n m) ^ 2 ≤ gWitness ρ := by
  rw [connCorr_eq_sum_entries]
  have hrew :
      (∑ i : Fin 3, ∑ j : Fin 3, n i * m j * connCorrEntry ρ i j) =
        ∑ p : Fin 3 × Fin 3, (n p.1 * m p.2) * connCorrEntry ρ p.1 p.2 := by
    rw [Fintype.sum_prod_type]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => n p.1 * m p.2) (fun p => connCorrEntry ρ p.1 p.2)
  have hnorm : ∑ p : Fin 3 × Fin 3, (n p.1 * m p.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hmul : ∀ i j : Fin 3, (n i * m j) ^ 2 = (n i) ^ 2 * (m j) ^ 2 := fun i j => mul_pow _ _ 2
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hn, hm, mul_one]
  rw [hnorm, one_mul] at hcs
  simpa [gWitness, Fintype.sum_prod_type] using hcs

/-- The Bloch vector of party A has Euclidean norm squared at most `1`: `∑_i r_i² ≤ 1`. -/
theorem blochA_norm_sq_le_one (ρ : MState (Fin 2 × Fin 2)) :
    ∑ i : Fin 3, (blochA ρ i) ^ 2 ≤ 1 := by
  -- For any unit vector v, I - σ_v ≥ 0, hence (v · r) ≤ 1; apply to v = r / ‖r‖.
  have hdot_le : ∀ v : Fin 3 → ℝ, IsUnitVec3 v → dot3 v (blochA ρ) ≤ 1 := by
    intro v hv
    have hM_eq : (1 - pauliDir v) * (1 - pauliDir v) = (2 : ℂ) • (1 - pauliDir v) := by
      have hsq := pauliDir_sq_eq_one hv
      calc (1 - pauliDir v) * (1 - pauliDir v)
          = 1 - pauliDir v - pauliDir v + pauliDir v * pauliDir v := by noncomm_ring
        _ = 1 - pauliDir v - pauliDir v + 1 := by rw [hsq]
        _ = (2 : ℂ) • (1 - pauliDir v) := by
            ext a b; simp; ring
    have hH : (1 - pauliDir v).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (pauliDir_isHermitian v).eq]
    have hK_sq :
        kron2 (1 - pauliDir v) 1 * kron2 (1 - pauliDir v) 1 =
          (2 : ℂ) • kron2 (1 - pauliDir v) 1 := by
      unfold kron2
      rw [← Matrix.mul_kronecker_mul, hM_eq, Matrix.one_mul]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.kroneckerMap_apply, mul_assoc]
    have hKH : (kron2 (1 - pauliDir v) 1).IsHermitian := by
      unfold Matrix.IsHermitian kron2
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have h1 := congrFun (congrFun hH.eq a₁) a₂
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul'] at h1 ⊢
      have h2 : star ((1 : Matrix (Fin 2) (Fin 2) ℂ) b₂ b₁) = (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;> simp
      rw [h1, h2, mul_comm]
    set S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ρ.M.sqrt.mat
    have hSH : Sᴴ = S := ρ.M.sqrt.2
    have hS2 : S * S = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
    set W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kron2 (1 - pauliDir v) 1 * S
    have htr_eq : (2 : ℝ) * ((kron2 (1 - pauliDir v) 1 * ρ.m).trace).re = ((Wᴴ * W).trace).re := by
      have hC : (2 : ℂ) * (kron2 (1 - pauliDir v) 1 * ρ.m).trace = (Wᴴ * W).trace := by
        rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← hK_sq, ← hS2]
        simp only [W, Matrix.conjTranspose_mul, hSH, hKH.eq]
        calc (kron2 (1 - pauliDir v) 1 * kron2 (1 - pauliDir v) 1 * (S * S)).trace
            = ((kron2 (1 - pauliDir v) 1 * kron2 (1 - pauliDir v) 1 * S) * S).trace := by
              simp [Matrix.mul_assoc]
          _ = (S * (kron2 (1 - pauliDir v) 1 * kron2 (1 - pauliDir v) 1 * S)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (S * kron2 (1 - pauliDir v) 1 * (kron2 (1 - pauliDir v) 1 * S)).trace := by
              simp [Matrix.mul_assoc]
      have hre := congrArg Complex.re hC
      simpa using hre
    have hW_nn : 0 ≤ ((Wᴴ * W).trace).re := by
      have hfrob : ((Wᴴ * W).trace).re = ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ‖W j i‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hfrob]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have htr_val : ((kron2 (1 - pauliDir v) 1 * ρ.m).trace).re = 1 - dot3 v (blochA ρ) := by
      have hsplit : kron2 (1 - pauliDir v) 1 =
          1 - ∑ i : Fin 3, (v i : ℂ) • kron2 (pauliMat i) 1 := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kron2, pauliDir, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, sub_mul]
        have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ =
            (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a₁, b₁) (a₂, b₂) := by
          fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp
        rw [hone]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, sub_mul, Matrix.one_mul, Finset.sum_mul, Matrix.trace_sub, Matrix.trace_sum,
        ρ.tr', Complex.sub_re, Complex.one_re, Complex.re_sum]
      congr 1
      unfold dot3 blochA
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  set R2 : ℝ := ∑ i : Fin 3, (blochA ρ i) ^ 2
  by_cases hR0 : R2 = 0
  · linarith
  · have hR_pos : 0 < R2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hR0)
    let v : Fin 3 → ℝ := fun i => blochA ρ i / Real.sqrt R2
    have hv : IsUnitVec3 v := by
      unfold IsUnitVec3
      simp only [v, div_pow, ← Finset.sum_div, Real.sq_sqrt hR_pos.le]
      exact div_self (ne_of_gt hR_pos)
    have hle := hdot_le v hv
    have hdot_eq : dot3 v (blochA ρ) = Real.sqrt R2 := by
      unfold dot3
      have hrew : ∀ i : Fin 3, v i * blochA ρ i = (blochA ρ i) ^ 2 / Real.sqrt R2 := by
        intro i; simp only [v]; ring
      simp_rw [hrew, ← Finset.sum_div]
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hR_pos)), Real.mul_self_sqrt hR_pos.le]
    rw [hdot_eq] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg R2) hle 2
    rw [Real.sq_sqrt hR_pos.le, one_pow] at hsq
    exact hsq

/-- Unconditional local variance lower bound `1 - |n · m| ≤ Δ²S_A + Δ²Q_A` (used in Eq. (26) of
arXiv:1909.11486v2) for any two-qubit state `ρ` and any unit vectors `n, m ∈ ℝ³`. -/
theorem localVarA_sum_ge_one_sub_abs_dot (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m) :
    1 - |dot3 n m| ≤ localVarA ρ n + localVarA ρ m := by
  have hr := blochA_norm_sq_le_one ρ
  -- For any u, v with ‖u‖ = ‖v‖ = 1 and any r with ‖r‖ ≤ 1:
  -- (u·r)² + (v·r)² ≤ (1 + |u·v|) ‖r‖² ≤ 1 + |u·v|.
  -- Proof: consider s = ±1 with s (u·v) ≥ 0; let a = (u + s v), b = (u - s v).
  -- Then ‖a‖² = 2(1 + |u·v|), ‖b‖² = 2(1 - |u·v|), and a ⊥ b, so by Bessel/CS:
  -- 2((u·r)² + (v·r)²) = (a·r)² + (b·r)² ≤ (‖a‖² + ‖b‖²)? Even simpler:
  -- 2((u·r)² + (v·r)²) = (a·r)² + (b·r)²; if ‖a‖² > 0 and ‖b‖² > 0, orthogonal projection gives
  -- (a·r)² / ‖a‖² + (b·r)² / ‖b‖² ≤ ‖r‖², hence (a·r)² + (b·r)² ≤ max(‖a‖², ‖b‖²) ‖r‖² = 2(1+|u·v|) ‖r‖²!
  have hkey : (dot3 n (blochA ρ)) ^ 2 + (dot3 m (blochA ρ)) ^ 2 ≤ 1 + |dot3 n m| := by
    let s : ℝ := if 0 ≤ dot3 n m then 1 else -1
    have hs2 : s ^ 2 = 1 := by by_cases h : 0 ≤ dot3 n m <;> simp [s, h]
    have hs_abs : s * dot3 n m = |dot3 n m| := by
      by_cases h : 0 ≤ dot3 n m
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.mp h)]
    let a : Fin 3 → ℝ := fun i => n i + s * m i
    let b : Fin 3 → ℝ := fun i => n i - s * m i
    have ha_norm : ∑ i : Fin 3, (a i) ^ 2 = 2 * (1 + |dot3 n m|) := by
      have hexp : ∀ i : Fin 3, (a i) ^ 2 = (n i) ^ 2 + 2 * s * (n i * m i) + s ^ 2 * (m i) ^ 2 := by
        intro i; simp only [a]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hn, hm, hs2]
      change 1 + 2 * s * dot3 n m + 1 * 1 = 2 * (1 + |dot3 n m|)
      linarith
    have hb_norm : ∑ i : Fin 3, (b i) ^ 2 = 2 * (1 - |dot3 n m|) := by
      have hexp : ∀ i : Fin 3, (b i) ^ 2 = (n i) ^ 2 - 2 * s * (n i * m i) + s ^ 2 * (m i) ^ 2 := by
        intro i; simp only [b]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hn, hm, hs2]
      change 1 - 2 * s * dot3 n m + 1 * 1 = 2 * (1 - |dot3 n m|)
      linarith
    have hab_orth : dot3 a b = 0 := by
      unfold dot3
      have hexp : ∀ i : Fin 3, a i * b i = (n i) ^ 2 - s ^ 2 * (m i) ^ 2 := by
        intro i; simp only [a, b]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hn, hm, hs2]; ring
    have hpar : (dot3 a (blochA ρ)) ^ 2 + (dot3 b (blochA ρ)) ^ 2 =
        2 * ((dot3 n (blochA ρ)) ^ 2 + (dot3 m (blochA ρ)) ^ 2) := by
      have h1 : dot3 a (blochA ρ) = dot3 n (blochA ρ) + s * dot3 m (blochA ρ) := by
        unfold dot3; simp_rw [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : dot3 b (blochA ρ) = dot3 n (blochA ρ) - s * dot3 m (blochA ρ) := by
        unfold dot3; simp_rw [b, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h2]
      nlinarith [hs2]
    have ha_pos : 0 < ∑ i : Fin 3, (a i) ^ 2 := by rw [ha_norm]; linarith [abs_nonneg (dot3 n m)]
    -- Orthogonal projection residual: 0 ≤ ∑_i (r_i - c_a a_i - c_b b_i)²
    by_cases hb0 : ∑ i : Fin 3, (b i) ^ 2 = 0
    · have hb_zero : ∀ i : Fin 3, b i = 0 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).mp hb0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      have hbr0 : dot3 b (blochA ρ) = 0 := Finset.sum_eq_zero fun i _ => by rw [hb_zero i, zero_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (blochA ρ)
      change (dot3 a (blochA ρ)) ^ 2 ≤ (∑ i : Fin 3, (a i) ^ 2) * ∑ i : Fin 3, (blochA ρ i) ^ 2 at hcs
      rw [ha_norm] at hcs
      rw [hbr0, zero_pow (by norm_num), add_zero] at hpar
      nlinarith [abs_nonneg (dot3 n m)]
    · have hb_pos : 0 < ∑ i : Fin 3, (b i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hb0)
      let ca : ℝ := dot3 a (blochA ρ) / ∑ i : Fin 3, (a i) ^ 2
      let cb : ℝ := dot3 b (blochA ρ) / ∑ i : Fin 3, (b i) ^ 2
      have hres_nn : 0 ≤ ∑ i : Fin 3, (blochA ρ i - ca * a i - cb * b i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp :
          ∑ i : Fin 3, (blochA ρ i - ca * a i - cb * b i) ^ 2 =
            (∑ i : Fin 3, (blochA ρ i) ^ 2) -
              (dot3 a (blochA ρ)) ^ 2 / (∑ i : Fin 3, (a i) ^ 2) -
              (dot3 b (blochA ρ)) ^ 2 / (∑ i : Fin 3, (b i) ^ 2) := by
        have hda : ∑ i : Fin 3, a i * blochA ρ i = dot3 a (blochA ρ) := rfl
        have hdb : ∑ i : Fin 3, b i * blochA ρ i = dot3 b (blochA ρ) := rfl
        have hsum_exp :
            ∑ i : Fin 3, (blochA ρ i - ca * a i - cb * b i) ^ 2 =
              (∑ i : Fin 3, (blochA ρ i) ^ 2) + ca ^ 2 * (∑ i : Fin 3, (a i) ^ 2) +
                cb ^ 2 * (∑ i : Fin 3, (b i) ^ 2) - 2 * ca * (∑ i : Fin 3, a i * blochA ρ i) -
                2 * cb * (∑ i : Fin 3, b i * blochA ρ i) + 2 * ca * cb * (∑ i : Fin 3, a i * b i) := by
          simp only [Fin.sum_univ_three]
          ring
        rw [hsum_exp, hda, hdb]
        have hdab : ∑ i : Fin 3, a i * b i = 0 := hab_orth
        rw [hdab, mul_zero, add_zero]
        simp only [ca, cb]
        field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
        ring
      have hbessel :
          (dot3 a (blochA ρ)) ^ 2 / (∑ i : Fin 3, (a i) ^ 2) +
            (dot3 b (blochA ρ)) ^ 2 / (∑ i : Fin 3, (b i) ^ 2) ≤ 1 := by linarith
      have hle_den : ∑ i : Fin 3, (b i) ^ 2 ≤ ∑ i : Fin 3, (a i) ^ 2 := by
        rw [ha_norm, hb_norm]; linarith [abs_nonneg (dot3 n m)]
      have hterm_b :
          (dot3 b (blochA ρ)) ^ 2 / (∑ i : Fin 3, (a i) ^ 2) ≤
            (dot3 b (blochA ρ)) ^ 2 / (∑ i : Fin 3, (b i) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hb_pos hle_den
      have hcomb :
          ((dot3 a (blochA ρ)) ^ 2 + (dot3 b (blochA ρ)) ^ 2) / (∑ i : Fin 3, (a i) ^ 2) ≤ 1 := by
        rw [add_div]; linarith
      rw [div_le_iff₀ ha_pos, one_mul, ha_norm, hpar] at hcomb
      linarith
  unfold localVarA
  linarith

end TwoQubitPauli

/-! ### Exact Inferred-Variance Identity (Eqs. (13), (20)) and Propositions 1–4 -/

section InferredVarianceTheorems

/-- Joint Born probability `P(a, b) = Re Tr((Π_n^a ⊗ Π_n^b) ρ_AB)` for outcomes `a, b ∈ {+1, -1}`
(Eq. (3) of arXiv:1909.11486v2). -/
def jointProb (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) (a b : ℝ) : ℝ :=
  ((kron2 (pauliProj n a) (pauliProj n b) * ρ.m).trace).re

/-- Exact Bloch/Fano formula for the joint probability `P(a, b)` for `a, b ∈ {+1, -1}`:
`P(a, b) = (1 + a (n · r) + b (n · s) + a b (nᵀ T n)) / 4`. -/
theorem jointProb_eq_bloch (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) (a b : ℝ) :
    jointProb ρ n a b =
      (1 + a * dot3 n (blochA ρ) + b * dot3 n (blochB ρ) + a * b * bilinearCorr ρ n n) / 4 := by
  unfold jointProb
  have hexp :
      kron2 (pauliProj n a) (pauliProj n b) =
        ((1 / 4 : ℝ) : ℂ) •
          ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
            (a : ℂ) • (∑ i : Fin 3, (n i : ℂ) • kron2 (pauliMat i) 1) +
            (b : ℂ) • (∑ j : Fin 3, (n j : ℂ) • kron2 1 (pauliMat j)) +
            ((a * b : ℝ) : ℂ) • (∑ i : Fin 3, ∑ j : Fin 3, ((n i * n j : ℝ) : ℂ) •
              kron2 (pauliMat i) (pauliMat j))) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kron2, pauliProj, pauliDir, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_mul]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ =
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a₁, b₁) (a₂, b₂) := by
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp
    rw [← h1]
    simp only [Fin.sum_univ_three]
    push_cast
    ring
  rw [hexp, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [add_mul, Matrix.one_mul, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, ρ.tr', Complex.add_re, Complex.one_re,
    Complex.re_ofReal_mul, Complex.re_sum]
  unfold dot3 bilinearCorr blochA blochB corrMat
  have h1 : ∑ x : Fin 3, n x * ((kron2 (pauliMat x) 1 * ρ.m).trace).re =
      ∑ i : Fin 3, n i * ((kron2 (pauliMat i) 1 * ρ.m).trace).re := rfl
  have h2 : ∑ x : Fin 3, n x * ((kron2 1 (pauliMat x) * ρ.m).trace).re =
      ∑ j : Fin 3, n j * ((kron2 1 (pauliMat j) * ρ.m).trace).re := rfl
  have h3 : ∑ x : Fin 3, ∑ y : Fin 3, (n x * n y) * ((kron2 (pauliMat x) (pauliMat y) * ρ.m).trace).re =
      ∑ i : Fin 3, ∑ j : Fin 3, n i * n j * ((kron2 (pauliMat i) (pauliMat j) * ρ.m).trace).re := rfl
  rw [h1, h2, h3]
  ring

/-- Marginal probability `P_B(b) = P(+1, b) + P(-1, b) = (1 + b (n · s)) / 2` (Eq. (4)). -/
def margB (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) (b : ℝ) : ℝ :=
  jointProb ρ n 1 b + jointProb ρ n (-1) b

theorem margB_eq_bloch (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) (b : ℝ) :
    margB ρ n b = (1 + b * dot3 n (blochB ρ)) / 2 := by
  unfold margB
  rw [jointProb_eq_bloch, jointProb_eq_bloch]
  ring

/-- Conditional mean `μ_b = (P(+1, b) - P(-1, b)) / P_B(b)` on Alice's side given Bob's outcome `b`
(Eq. (6) of arXiv:1909.11486v2). -/
def condMean (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) (b : ℝ) : ℝ :=
  (jointProb ρ n 1 b - jointProb ρ n (-1) b) / margB ρ n b

/-- Inferred variance `Δ²(σ_n)_inf = ∑_{a, b ∈ {+1, -1}} P(a, b) (a - μ_b)²` (Eq. (7)). -/
def inferredVar (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ) : ℝ :=
  jointProb ρ n 1 1 * (1 - condMean ρ n 1) ^ 2 +
    jointProb ρ n (-1) 1 * (-1 - condMean ρ n 1) ^ 2 +
    jointProb ρ n 1 (-1) * (1 - condMean ρ n (-1)) ^ 2 +
    jointProb ρ n (-1) (-1) * (-1 - condMean ρ n (-1)) ^ 2

/-- Core inferred-variance identity Eq. (20) of arXiv:1909.11486v2: for any two-qubit density
matrix `ρ` and any direction `n ∈ ℝ³` with `localVarB ρ n ≠ 0` (i.e. `1 - (n · s)² ≠ 0`),
`Δ²(σ_n)_inf = Δ²(σ_n)_A - CC(σ_n, σ_n)² / Δ²(σ_n)_B`. -/
theorem inferredVar_eq_localVar_sub_cc_sq (ρ : MState (Fin 2 × Fin 2)) (n : Fin 3 → ℝ)
    (hB : localVarB ρ n ≠ 0) :
    inferredVar ρ n = localVarA ρ n - (connCorr ρ n n) ^ 2 / localVarB ρ n := by
  set nr : ℝ := dot3 n (blochA ρ)
  set ns : ℝ := dot3 n (blochB ρ)
  set ntn : ℝ := bilinearCorr ρ n n
  have h1p : 1 + ns ≠ 0 := by
    intro h; apply hB; unfold localVarB; change 1 - ns ^ 2 = 0; nlinarith
  have h1m : 1 - ns ≠ 0 := by
    intro h; apply hB; unfold localVarB; change 1 - ns ^ 2 = 0; nlinarith
  have h1s : 1 - ns ^ 2 ≠ 0 := hB
  unfold inferredVar condMean
  rw [margB_eq_bloch, margB_eq_bloch, jointProb_eq_bloch, jointProb_eq_bloch,
    jointProb_eq_bloch, jointProb_eq_bloch]
  have hm_pos : (1 + (1 : ℝ) * ns) / 2 = (1 + ns) / 2 := by ring
  have hm_neg : (1 + (-1 : ℝ) * ns) / 2 = (1 - ns) / 2 := by ring
  rw [hm_pos, hm_neg]
  change (1 + 1 * nr + 1 * ns + 1 * 1 * ntn) / 4 *
      (1 - ((1 + 1 * nr + 1 * ns + 1 * 1 * ntn) / 4 - (1 + -1 * nr + 1 * ns + -1 * 1 * ntn) / 4) /
        ((1 + ns) / 2)) ^ 2 +
    (1 + -1 * nr + 1 * ns + -1 * 1 * ntn) / 4 *
      (-1 - ((1 + 1 * nr + 1 * ns + 1 * 1 * ntn) / 4 - (1 + -1 * nr + 1 * ns + -1 * 1 * ntn) / 4) /
        ((1 + ns) / 2)) ^ 2 +
    (1 + 1 * nr + -1 * ns + 1 * -1 * ntn) / 4 *
      (1 - ((1 + 1 * nr + -1 * ns + 1 * -1 * ntn) / 4 - (1 + -1 * nr + -1 * ns + -1 * -1 * ntn) / 4) /
        ((1 - ns) / 2)) ^ 2 +
    (1 + -1 * nr + -1 * ns + -1 * -1 * ntn) / 4 *
      (-1 - ((1 + 1 * nr + -1 * ns + 1 * -1 * ntn) / 4 - (1 + -1 * nr + -1 * ns + -1 * -1 * ntn) / 4) /
        ((1 - ns) / 2)) ^ 2 =
    (1 - nr ^ 2) - (ntn - nr * ns) ^ 2 / (1 - ns ^ 2)
  field_simp [h1p, h1m, h1s]
  ring

/-- Theorem (Sec. III.A.1, Eq. (13) of arXiv:1909.11486v2): for any two Pauli observables
`S = n · σ`, `Q = m · σ` and any two-qubit density matrix `ρ_AB` with nonzero Bob local variances,
`Δ²S_inf + Δ²Q_inf = Δ²S_A + Δ²Q_A - (CC(S, S)² / Δ²S_B + CC(Q, Q)² / Δ²Q_B)`. -/
theorem theorem_sum_inferred_var_eq (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ)
    (hBn : localVarB ρ n ≠ 0) (hBm : localVarB ρ m ≠ 0) :
    inferredVar ρ n + inferredVar ρ m =
      localVarA ρ n + localVarA ρ m -
        ((connCorr ρ n n) ^ 2 / localVarB ρ n + (connCorr ρ m m) ^ 2 / localVarB ρ m) := by
  rw [inferredVar_eq_localVar_sub_cc_sq ρ n hBn, inferredVar_eq_localVar_sub_cc_sq ρ m hBm]
  ring

/-- Proposition 1 (Sec. III.A.2, Eqs. (23)–(26) of arXiv:1909.11486v2): for any upper bound `C ≥ 0`
on directional connected correlators (`|CC(σ_n, σ_n)| ≤ C` and `|CC(σ_m, σ_m)| ≤ C`, e.g.
concurrence `C(|ψ_AB⟩) = max_{u,v} |CC(σ_u, σ_v)|` on pure two-qubit states),
`Δ²S_inf + Δ²Q_inf ≥ Δ²S_A + Δ²Q_A - C² (1 / Δ²S_B + 1 / Δ²Q_B) ≥ 1 - |n · m| - C² (1 / Δ²S_B + 1 / Δ²Q_B)`. -/
theorem proposition1_sum_ccmax_bound (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m)
    {C : ℝ} (hCn : |connCorr ρ n n| ≤ C) (hCm : |connCorr ρ m m| ≤ C) :
    (localVarA ρ n + localVarA ρ m - C ^ 2 * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
        inferredVar ρ n + inferredVar ρ m) ∧
      (1 - |dot3 n m| - C ^ 2 * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
        inferredVar ρ n + inferredVar ρ m) := by
  have h1 : (connCorr ρ n n) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (connCorr ρ n n)]
    exact pow_le_pow_left₀ (abs_nonneg _) hCn 2
  have h2 : (connCorr ρ m m) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (connCorr ρ m m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hCm 2
  have hd1 : (connCorr ρ n n) ^ 2 / localVarB ρ n ≤ C ^ 2 * (1 / localVarB ρ n) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 hBn.le
  have hd2 : (connCorr ρ m m) ^ 2 / localVarB ρ m ≤ C ^ 2 * (1 / localVarB ρ m) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 hBm.le
  have heq := theorem_sum_inferred_var_eq ρ n m (ne_of_gt hBn) (ne_of_gt hBm)
  have hmain : localVarA ρ n + localVarA ρ m - C ^ 2 * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
      inferredVar ρ n + inferredVar ρ m := by
    rw [heq]; linarith
  have hloc := localVarA_sum_ge_one_sub_abs_dot ρ hn hm
  exact ⟨hmain, by linarith⟩

/-- Proposition 2 (Sec. III.A.3, Eq. (27) of arXiv:1909.11486v2): for any two-qubit mixed state
`ρ_AB` and any unit directions `n, m ∈ ℝ³` with `Δ²S_B, Δ²Q_B > 0`,
`Δ²S_inf + Δ²Q_inf ≥ Δ²S_A + Δ²Q_A - G(ρ_AB) (1 / Δ²S_B + 1 / Δ²Q_B)`. -/
theorem proposition2_sum_gWitness_bound (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m) :
    localVarA ρ n + localVarA ρ m - gWitness ρ * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
      inferredVar ρ n + inferredVar ρ m := by
  have h1 := connCorr_sq_le_gWitness ρ hn hn
  have h2 := connCorr_sq_le_gWitness ρ hm hm
  have hd1 : (connCorr ρ n n) ^ 2 / localVarB ρ n ≤ gWitness ρ * (1 / localVarB ρ n) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 hBn.le
  have hd2 : (connCorr ρ m m) ^ 2 / localVarB ρ m ≤ gWitness ρ * (1 / localVarB ρ m) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 hBm.le
  rw [theorem_sum_inferred_var_eq ρ n m (ne_of_gt hBn) (ne_of_gt hBm)]
  linarith

/-- Exact product inferred-variance identity Eq. (30) of arXiv:1909.11486v2. -/
theorem prod_inferred_var_eq (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ)
    (hBn : localVarB ρ n ≠ 0) (hBm : localVarB ρ m ≠ 0) :
    inferredVar ρ n * inferredVar ρ m =
      localVarA ρ n * localVarA ρ m -
        (localVarA ρ n * (connCorr ρ m m) ^ 2 / localVarB ρ m +
          localVarA ρ m * (connCorr ρ n n) ^ 2 / localVarB ρ n) +
        (connCorr ρ n n) ^ 2 * (connCorr ρ m m) ^ 2 / (localVarB ρ n * localVarB ρ m) := by
  rw [inferredVar_eq_localVar_sub_cc_sq ρ n hBn, inferredVar_eq_localVar_sub_cc_sq ρ m hBm]
  field_simp [hBn, hBm]
  ring

/-- Local variance `Δ²(σ_n)_A = 1 - (n · r)²` is nonnegative for every unit vector `n`. -/
theorem localVarA_nonneg (ρ : MState (Fin 2 × Fin 2)) {n : Fin 3 → ℝ} (hn : IsUnitVec3 n) :
    0 ≤ localVarA ρ n := by
  have hr := blochA_norm_sq_le_one ρ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n (blochA ρ)
  change (dot3 n (blochA ρ)) ^ 2 ≤ (∑ i : Fin 3, (n i) ^ 2) * ∑ i : Fin 3, (blochA ρ i) ^ 2 at hcs
  rw [hn, one_mul] at hcs
  unfold localVarA
  linarith

/-- Proposition 3 (Sec. III.B.1, Eqs. (29)–(31) of arXiv:1909.11486v2): product inferred-variance
lower bound in terms of `CC_max` / concurrence `C` (note the typo in the printed text of Eq. (30)
that swaps `S` and `Q` in the denominators; Eq. (29)/(31) and our Lean formula have the exact
algebraic pairing `Δ²S_A / Δ²Q_B + Δ²Q_A / Δ²S_B` — wait: let us check: in Eq. (30)
`(Δ²S_A - CC(S,S)²/Δ²S_B)(Δ²Q_A - CC(Q,Q)²/Δ²Q_B) = Δ²S_A Δ²Q_A - (Δ²S_A CC(Q,Q)²/Δ²Q_B + Δ²Q_A CC(S,S)²/Δ²S_B) + ...`,
so the exact coefficient of `C²` is `Δ²S_A / Δ²Q_B + Δ²Q_A / Δ²S_B`!). -/
theorem proposition3_prod_ccmax_bound (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m)
    {C : ℝ} (hCn : |connCorr ρ n n| ≤ C) (hCm : |connCorr ρ m m| ≤ C) :
    localVarA ρ n * localVarA ρ m -
        C ^ 2 * (localVarA ρ n / localVarB ρ m + localVarA ρ m / localVarB ρ n) ≤
      inferredVar ρ n * inferredVar ρ m := by
  have hAn := localVarA_nonneg ρ hn
  have hAm := localVarA_nonneg ρ hm
  have h1 : (connCorr ρ n n) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (connCorr ρ n n)]; exact pow_le_pow_left₀ (abs_nonneg _) hCn 2
  have h2 : (connCorr ρ m m) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (connCorr ρ m m)]; exact pow_le_pow_left₀ (abs_nonneg _) hCm 2
  have ht1 : localVarA ρ n * (connCorr ρ m m) ^ 2 / localVarB ρ m ≤
      C ^ 2 * (localVarA ρ n / localVarB ρ m) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hAn
    have hdiv := div_le_div_of_nonneg_right hmul hBm.le
    calc localVarA ρ n * (connCorr ρ m m) ^ 2 / localVarB ρ m
        ≤ localVarA ρ n * C ^ 2 / localVarB ρ m := hdiv
      _ = C ^ 2 * (localVarA ρ n / localVarB ρ m) := by ring
  have ht2 : localVarA ρ m * (connCorr ρ n n) ^ 2 / localVarB ρ n ≤
      C ^ 2 * (localVarA ρ m / localVarB ρ n) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hAm
    have hdiv := div_le_div_of_nonneg_right hmul hBn.le
    calc localVarA ρ m * (connCorr ρ n n) ^ 2 / localVarB ρ n
        ≤ localVarA ρ m * C ^ 2 / localVarB ρ n := hdiv
      _ = C ^ 2 * (localVarA ρ m / localVarB ρ n) := by ring
  have hrem : 0 ≤ (connCorr ρ n n) ^ 2 * (connCorr ρ m m) ^ 2 / (localVarB ρ n * localVarB ρ m) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hBn.le hBm.le)
  rw [prod_inferred_var_eq ρ n m (ne_of_gt hBn) (ne_of_gt hBm)]
  linarith

/-- Proposition 4 (Sec. III.B.2, Eq. (32) of arXiv:1909.11486v2): product inferred-variance lower
bound for arbitrary two-qubit mixed states in terms of `G(ρ_AB)` (with exact denominator pairing
`Δ²S_A / Δ²Q_B + Δ²Q_A / Δ²S_B`). -/
theorem proposition4_prod_gWitness_bound (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m) :
    localVarA ρ n * localVarA ρ m -
        gWitness ρ * (localVarA ρ n / localVarB ρ m + localVarA ρ m / localVarB ρ n) ≤
      inferredVar ρ n * inferredVar ρ m := by
  have hAn := localVarA_nonneg ρ hn
  have hAm := localVarA_nonneg ρ hm
  have h1 := connCorr_sq_le_gWitness ρ hn hn
  have h2 := connCorr_sq_le_gWitness ρ hm hm
  have ht1 : localVarA ρ n * (connCorr ρ m m) ^ 2 / localVarB ρ m ≤
      gWitness ρ * (localVarA ρ n / localVarB ρ m) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hAn
    have hdiv := div_le_div_of_nonneg_right hmul hBm.le
    calc localVarA ρ n * (connCorr ρ m m) ^ 2 / localVarB ρ m
        ≤ localVarA ρ n * gWitness ρ / localVarB ρ m := hdiv
      _ = gWitness ρ * (localVarA ρ n / localVarB ρ m) := by ring
  have ht2 : localVarA ρ m * (connCorr ρ n n) ^ 2 / localVarB ρ n ≤
      gWitness ρ * (localVarA ρ m / localVarB ρ n) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hAm
    have hdiv := div_le_div_of_nonneg_right hmul hBn.le
    calc localVarA ρ m * (connCorr ρ n n) ^ 2 / localVarB ρ n
        ≤ localVarA ρ m * gWitness ρ / localVarB ρ n := hdiv
      _ = gWitness ρ * (localVarA ρ m / localVarB ρ n) := by ring
  have hrem : 0 ≤ (connCorr ρ n n) ^ 2 * (connCorr ρ m m) ^ 2 / (localVarB ρ n * localVarB ρ m) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hBn.le hBm.le)
  rw [prod_inferred_var_eq ρ n m (ne_of_gt hBn) (ne_of_gt hBm)]
  linarith

end InferredVarianceTheorems

/-! ### Section III.C: Concrete Analytic Examples (Pure Schmidt State & Werner State) -/

section ConcreteExamples

/-- Unit coordinate vectors `e_x, e_y : Fin 3 → ℝ`. -/
def dirX : Fin 3 → ℝ := ![1, 0, 0]
def dirY : Fin 3 → ℝ := ![0, 1, 0]

theorem dirX_unit : IsUnitVec3 dirX := by
  simp [IsUnitVec3, dirX, Fin.sum_univ_three]

theorem dirY_unit : IsUnitVec3 dirY := by
  simp [IsUnitVec3, dirY, Fin.sum_univ_three]

/-- Pure two-qubit state `|Ψ(θ)⟩⟨Ψ(θ)|` where `|Ψ(θ)⟩ = cos θ |00⟩ + sin θ |11⟩` (Sec. III.C.1). -/
def schmidtStateMat (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (Real.cos θ : ℂ) else if p = (1, 1) then (Real.sin θ : ℂ) else 0
  Matrix.of fun p q => v p * star (v q)

theorem schmidtStateMat_herm (θ : ℝ) : (schmidtStateMat θ).IsHermitian := by
  ext p q
  simp only [schmidtStateMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star,
    mul_comm]

def schmidtState (θ : ℝ) : MState (Fin 2 × Fin 2) where
  M := ⟨schmidtStateMat θ, schmidtStateMat_herm θ⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (schmidtStateMat_herm θ) fun w => ?_
    change 0 ≤ star w ⬝ᵥ schmidtStateMat θ *ᵥ w
    let c : ℂ := (Real.cos θ : ℂ) * w (0, 0) + (Real.sin θ : ℂ) * w (1, 1)
    have hfac : star w ⬝ᵥ schmidtStateMat θ *ᵥ w = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star w ⬝ᵥ schmidtStateMat θ *ᵥ w = star c * c := by
        simp only [c, schmidtStateMat, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, zero_mul, mul_zero,
          Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          ite_true, ite_false, star_add, star_mul', Pi.star_apply, Complex.star_def,
          Complex.conj_ofReal, map_zero, add_zero, zero_add]
        ring
      rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ c), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hfac, Complex.zero_le_real]
    positivity
  tr := by
    change (schmidtStateMat θ).trace.re = 1
    simp only [schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ite_true, ite_false, Complex.star_def, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      map_zero, mul_zero, sub_zero, add_zero, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    linarith [sq (Real.cos θ), sq (Real.sin θ)]

/-- Exact evaluation on the pure Schmidt state `|Ψ(θ)⟩ = cos θ |00⟩ + sin θ |11⟩` for `σ_x, σ_y`
(Sec. III.C.1, Eqs. (33)–(34) of arXiv:1909.11486v2):
`Δ²(σ_x)_inf + Δ²(σ_y)_inf = 2 - 2 (sin 2θ)²`, saturating Proposition 1 with concurrence `|sin 2θ|`. -/
theorem example_pure_schmidt_state (θ : ℝ) :
    localVarA (schmidtState θ) dirX = 1 ∧
      localVarA (schmidtState θ) dirY = 1 ∧
      localVarB (schmidtState θ) dirX = 1 ∧
      localVarB (schmidtState θ) dirY = 1 ∧
      inferredVar (schmidtState θ) dirX + inferredVar (schmidtState θ) dirY =
        2 - 2 * (Real.sin (2 * θ)) ^ 2 := by
  have hA0 : blochA (schmidtState θ) 0 = 0 := by
    change ((kron2 (pauliMat 0) 1 * schmidtStateMat θ).trace).re = 0
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.zero_re]
  have hA1 : blochA (schmidtState θ) 1 = 0 := by
    change ((kron2 (pauliMat 1) 1 * schmidtStateMat θ).trace).re = 0
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.zero_re]
  have hB0 : blochB (schmidtState θ) 0 = 0 := by
    change ((kron2 1 (pauliMat 0) * schmidtStateMat θ).trace).re = 0
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.zero_re]
  have hB1 : blochB (schmidtState θ) 1 = 0 := by
    change ((kron2 1 (pauliMat 1) * schmidtStateMat θ).trace).re = 0
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.zero_re]
  have hT00 : corrMat (schmidtState θ) 0 0 = Real.sin (2 * θ) := by
    change ((kron2 (pauliMat 0) (pauliMat 0) * schmidtStateMat θ).trace).re = Real.sin (2 * θ)
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, Real.sin_two_mul]
    ring
  have hT11 : corrMat (schmidtState θ) 1 1 = -Real.sin (2 * θ) := by
    change ((kron2 (pauliMat 1) (pauliMat 1) * schmidtStateMat θ).trace).re = -Real.sin (2 * θ)
    simp only [kron2, pauliMat, schmidtStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_sub, Real.sin_two_mul]
    ring
  have hLAx : localVarA (schmidtState θ) dirX = 1 := by
    simp [localVarA, dot3, dirX, Fin.sum_univ_three, hA0]
  have hLAy : localVarA (schmidtState θ) dirY = 1 := by
    simp [localVarA, dot3, dirY, Fin.sum_univ_three, hA1]
  have hLBx : localVarB (schmidtState θ) dirX = 1 := by
    simp [localVarB, dot3, dirX, Fin.sum_univ_three, hB0]
  have hLBy : localVarB (schmidtState θ) dirY = 1 := by
    simp [localVarB, dot3, dirY, Fin.sum_univ_three, hB1]
  have hCCx : connCorr (schmidtState θ) dirX dirX = Real.sin (2 * θ) := by
    simp [connCorr, bilinearCorr, dot3, dirX, Fin.sum_univ_three, hA0, hB0, hT00]
  have hCCy : connCorr (schmidtState θ) dirY dirY = -Real.sin (2 * θ) := by
    simp [connCorr, bilinearCorr, dot3, dirY, Fin.sum_univ_three, hA1, hB1, hT11]
  refine ⟨hLAx, hLAy, hLBx, hLBy, ?_⟩
  rw [theorem_sum_inferred_var_eq (schmidtState θ) dirX dirY (by rw [hLBx]; norm_num) (by rw [hLBy]; norm_num),
    hLAx, hLAy, hLBx, hLBy, hCCx, hCCy]
  ring

/-- Two-qubit Werner state matrix `ρ_W(p) = p |ψ⁻⟩⟨ψ⁻| + ((1 - p) / 4) I₄` (Sec. III.C.2, Eq. (35)). -/
def wernerStateMat (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let s : Fin 2 × Fin 2 → ℂ := fun q =>
    if q = (0, 1) then (1 : ℂ) else if q = (1, 0) then (-1 : ℂ) else 0
  ((p / 2 : ℝ) : ℂ) • Matrix.of (fun a b => s a * star (s b)) +
    (((1 - p) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

theorem wernerStateMat_herm (p : ℝ) : (wernerStateMat p).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [wernerStateMat]

def wernerState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MState (Fin 2 × Fin 2) where
  M := ⟨wernerStateMat p, wernerStateMat_herm p⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (wernerStateMat_herm p) fun w => ?_
    change 0 ≤ star w ⬝ᵥ wernerStateMat p *ᵥ w
    have hfac :
        star w ⬝ᵥ wernerStateMat p *ᵥ w =
          (((p / 2 : ℝ) * ‖w (0, 1) - w (1, 0)‖ ^ 2 +
            ((1 - p) / 4 : ℝ) *
              (‖w (0, 0)‖ ^ 2 + ‖w (0, 1)‖ ^ 2 + ‖w (1, 0)‖ ^ 2 + ‖w (1, 1)‖ ^ 2) : ℝ) : ℂ) := by
      have h1 : star w ⬝ᵥ wernerStateMat p *ᵥ w =
          ((p / 2 : ℝ) : ℂ) * (star (w (0, 1) - w (1, 0)) * (w (0, 1) - w (1, 0))) +
          (((1 - p) / 4 : ℝ) : ℂ) *
            (star (w (0, 0)) * w (0, 0) + star (w (0, 1)) * w (0, 1) +
              star (w (1, 0)) * w (1, 0) + star (w (1, 1)) * w (1, 1)) := by
        simp [wernerStateMat, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      rw [h1]
      have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, hnorm, hnorm, hnorm, hnorm]
      push_cast; ring
    rw [hfac, Complex.zero_le_real]
    have h1 : 0 ≤ (1 - p) / 4 := by linarith
    positivity
  tr := by
    change (wernerStateMat p).trace.re = 1
    simp [wernerStateMat, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

/-- Exact evaluation on the two-qubit Werner state `ρ_W(p)` for `σ_x, σ_y`
(Sec. III.C.2, Eq. (35) of arXiv:1909.11486v2):
`Δ²(σ_x)_inf + Δ²(σ_y)_inf = 2 - 2 p²` and `G(ρ_W(p)) = 3 p²`. -/
theorem example_werner_state {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    inferredVar (wernerState hp0 hp1) dirX + inferredVar (wernerState hp0 hp1) dirY = 2 - 2 * p ^ 2 ∧
      gWitness (wernerState hp0 hp1) = 3 * p ^ 2 := by
  have hA : ∀ i : Fin 3, blochA (wernerState hp0 hp1) i = 0 := by
    intro i
    change ((kron2 (pauliMat i) 1 * wernerStateMat p).trace).re = 0
    fin_cases i
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
  have hB : ∀ j : Fin 3, blochB (wernerState hp0 hp1) j = 0 := by
    intro j
    change ((kron2 1 (pauliMat j) * wernerStateMat p).trace).re = 0
    fin_cases j
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have hT : ∀ i j : Fin 3, corrMat (wernerState hp0 hp1) i j = if i = j then -p else 0 := by
    intro i j
    change ((kron2 (pauliMat i) (pauliMat j) * wernerStateMat p).trace).re = if i = j then -p else 0
    fin_cases i <;> fin_cases j <;>
      simp [kron2, pauliMat, wernerStateMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals ring
  have hLAx : localVarA (wernerState hp0 hp1) dirX = 1 := by
    simp [localVarA, dot3, dirX, hA]
  have hLAy : localVarA (wernerState hp0 hp1) dirY = 1 := by
    simp [localVarA, dot3, dirY, hA]
  have hLBx : localVarB (wernerState hp0 hp1) dirX = 1 := by
    simp [localVarB, dot3, dirX, hB]
  have hLBy : localVarB (wernerState hp0 hp1) dirY = 1 := by
    simp [localVarB, dot3, dirY, hB]
  have hCCx : connCorr (wernerState hp0 hp1) dirX dirX = -p := by
    simp [connCorr, bilinearCorr, dot3, dirX, Fin.sum_univ_three, hA, hB, hT]
  have hCCy : connCorr (wernerState hp0 hp1) dirY dirY = -p := by
    simp [connCorr, bilinearCorr, dot3, dirY, Fin.sum_univ_three, hA, hB, hT]
  constructor
  · rw [theorem_sum_inferred_var_eq (wernerState hp0 hp1) dirX dirY
        (by rw [hLBx]; norm_num) (by rw [hLBy]; norm_num),
      hLAx, hLAy, hLBx, hLBy, hCCx, hCCy]
    ring
  · unfold gWitness connCorrEntry
    simp [hA, hB, hT]

/-- Standard unit vector along the `z`-axis. -/
def dirZ : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0

/-- Classical diagonal two-qubit state `diag(7/8, 1/16, 0, 1/16)` used to witness the typo in the
printed cross-term denominator pairing of Eqs. (29)–(32) of arXiv:1909.11486v2. -/
def asymDiagMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p =>
    if p = (0, 0) then ((7 / 8 : ℝ) : ℂ)
    else if p = (0, 1) then ((1 / 16 : ℝ) : ℂ)
    else if p = (1, 1) then ((1 / 16 : ℝ) : ℂ)
    else 0

theorem asymDiagMat_herm : asymDiagMat.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [asymDiagMat, Matrix.diagonal]

def asymDiagState : MState (Fin 2 × Fin 2) where
  M := ⟨asymDiagMat, asymDiagMat_herm⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg asymDiagMat_herm fun w => ?_
    change 0 ≤ star w ⬝ᵥ asymDiagMat *ᵥ w
    have hfac : star w ⬝ᵥ asymDiagMat *ᵥ w =
        (((7 / 8 : ℝ) * ‖w (0, 0)‖ ^ 2 + (1 / 16 : ℝ) * ‖w (0, 1)‖ ^ 2 +
          (1 / 16 : ℝ) * ‖w (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star w ⬝ᵥ asymDiagMat *ᵥ w =
          ((7 / 8 : ℝ) : ℂ) * (star (w (0, 0)) * w (0, 0)) +
          ((1 / 16 : ℝ) : ℂ) * (star (w (0, 1)) * w (0, 1)) +
          ((1 / 16 : ℝ) : ℂ) * (star (w (1, 1)) * w (1, 1)) := by
        simp [asymDiagMat, Matrix.diagonal, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Fin.sum_univ_two]
        ring
      rw [h1]
      have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, hnorm, hnorm]
      push_cast; ring
    rw [hfac, Complex.zero_le_real]
    positivity
  tr := by
    change asymDiagMat.trace.re = 1
    simp [asymDiagMat, Matrix.trace, Matrix.diag, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num

/-- Explicit counterexample to the printed denominator pairing
`Δ²S_A / Δ²S_B + Δ²Q_A / Δ²Q_B` in Eqs. (31)–(32) of arXiv:1909.11486v2:
on `asymDiagState` with `S = σ_x`, `Q = σ_z`, the left-hand side is `1/8 = 512/4096` whereas
the printed right-hand side `Δ²S_A Δ²Q_A - G(ρ)(Δ²S_A / Δ²S_B + Δ²Q_A / Δ²Q_B)` equals `659/4096`.
The corrected cross-term pairing in `proposition4_product_mixed` (`Δ²S_A / Δ²Q_B + Δ²Q_A / Δ²S_B`)
holds unconditionally. -/
theorem printed_prop4_counterexample :
    inferredVar asymDiagState dirX * inferredVar asymDiagState dirZ <
      localVarA asymDiagState dirX * localVarA asymDiagState dirZ -
        gWitness asymDiagState *
          (localVarA asymDiagState dirX / localVarB asymDiagState dirX +
            localVarA asymDiagState dirZ / localVarB asymDiagState dirZ) := by
  have hA : ∀ i : Fin 3, blochA asymDiagState i = if i = 2 then 7 / 8 else 0 := by
    intro i
    change ((kron2 (pauliMat i) 1 * asymDiagMat).trace).re = if i = 2 then 7 / 8 else 0
    fin_cases i <;>
      simp [kron2, pauliMat, asymDiagMat, Matrix.diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hB : ∀ j : Fin 3, blochB asymDiagState j = if j = 2 then 3 / 4 else 0 := by
    intro j
    change ((kron2 1 (pauliMat j) * asymDiagMat).trace).re = if j = 2 then 3 / 4 else 0
    fin_cases j
    · simp [kron2, pauliMat, asymDiagMat, Matrix.diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, asymDiagMat, Matrix.diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [kron2, pauliMat, asymDiagMat, Matrix.diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
  have hT : ∀ i j : Fin 3, corrMat asymDiagState i j = if i = 2 ∧ j = 2 then 7 / 8 else 0 := by
    intro i j
    change ((kron2 (pauliMat i) (pauliMat j) * asymDiagMat).trace).re =
      if i = 2 ∧ j = 2 then 7 / 8 else 0
    fin_cases i <;> fin_cases j <;>
      simp [kron2, pauliMat, asymDiagMat, Matrix.diagonal, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hLAx : localVarA asymDiagState dirX = 1 := by
    simp [localVarA, dot3, dirX, hA]
  have hLAz : localVarA asymDiagState dirZ = 15 / 64 := by
    simp [localVarA, dot3, dirZ, hA]; norm_num
  have hLBx : localVarB asymDiagState dirX = 1 := by
    simp [localVarB, dot3, dirX, hB]
  have hLBz : localVarB asymDiagState dirZ = 7 / 16 := by
    simp [localVarB, dot3, dirZ, hB]; norm_num
  have hCCx : connCorr asymDiagState dirX dirX = 0 := by
    simp [connCorr, bilinearCorr, dot3, dirX, Fin.sum_univ_three, hA, hB, hT]
  have hCCz : connCorr asymDiagState dirZ dirZ = 7 / 32 := by
    simp [connCorr, bilinearCorr, dot3, dirZ, Fin.sum_univ_three, hA, hB, hT]; norm_num
  have hG : gWitness asymDiagState = 49 / 1024 := by
    unfold gWitness connCorrEntry
    simp [Fin.sum_univ_three, hA, hB, hT]
    norm_num
  rw [inferredVar_eq_localVar_sub_cc_sq asymDiagState dirX (by rw [hLBx]; norm_num),
    inferredVar_eq_localVar_sub_cc_sq asymDiagState dirZ (by rw [hLBz]; norm_num),
    hLAx, hLAz, hLBx, hLBz, hCCx, hCCz, hG]
  norm_num

end ConcreteExamples

end QatlibQuantumInformation.Papers.InferredVarUR22
