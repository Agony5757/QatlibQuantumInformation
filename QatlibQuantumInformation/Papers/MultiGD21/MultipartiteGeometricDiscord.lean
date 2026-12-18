module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Papers.MultiGD21.SuddenChangeBoundary

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Multipartite geometric discord and single-qubit phase-flip dynamics

Formalization of Sections II and III of Chen-Lu Zhu, Bin Hu, Bo Li, Zhi-Xi Wang,
and Shao-Ming Fei, *Geometric discord for multiqubit systems*,
arXiv:2104.12344v5 (2021).

We formalize:
1. The `N`-qubit Pauli-correlation state family `ρ = 2⁻ᴺ (I + ∑_{j=1}^3 c_j σ_j^{⊗N})`
   (Eqs. (1), (6), (15)), its trace, Hermiticity, and purity `Tr(ρ²) = 2⁻ᴺ (1 + c₁² + c₂² + c₃²)`
   (Eq. (7) and general `N`).
2. Adaptive sequential local von Neumann measurements on the first `N - 1` qubits,
   including the explicit `SU(2)` parametrization `V = t I + i y⃗ · σ⃗` (Eqs. (8)–(9)),
   completeness and pairwise orthogonality of the resulting `2^(N-1)` branch projectors,
   exact Hilbert–Schmidt distance to any zero-discord classical-quantum state aligned with
   an adaptive strategy, the universal measurement bound (Eq. (13)), and Theorem 1
   `D_G^(N)(ρ) = 2⁻ᴺ (c₁² + c₂² + c₃² - c²)` for every `N ≥ 2` (Eqs. (5), (14), (16), (17)).
3. The single-qubit phase-flip Kraus channel `Γ₀ = diag(1, γ) ⊗ I^{⊗(N-1)}`,
   `Γ₁ = diag(0, √(1 - γ²)) ⊗ I^{⊗(N-1)}` (Sec. III), Kraus completeness, its exact
   action `(c₁, c₂, c₃) ↦ (γ c₁, γ c₂, c₃)`, and the evolved geometric discord formulas
   Eqs. (18)–(20) for all `N ≥ 2`.
4. Exact piecewise sudden-change dynamics under the source's `γ = exp(-τ t / 2)`,
   including confirmation of erratum `e002` (the printed `t₀ = -(2/τ) ln(max{|c₁|,|c₂|}/|c₃|)`
   on pp. 7–8 is strictly negative whenever `max{|c₁|,|c₂|} > |c₃| > 0`) and the repaired
   positive switching time `t₀* = (2/τ) ln(max{|c₁|,|c₂|}/|c₃|)` with exact non-differentiable
   slope jump, independent of `N`.
-/

namespace QatlibQuantumInformation.Papers.MultiGD21

noncomputable section

open BigOperators Matrix

/-! ## Section 1: Single-qubit and `N`-qubit Pauli operators -/

/-- Single-qubit Pauli basis indexed by `Fin 4`: `0 ↦ I`, `1 ↦ σ₁`, `2 ↦ σ₂`, `3 ↦ σ₃`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 1], ![1, 0]]
  | 2 => ![![0, -Complex.I], ![Complex.I, 0]]
  | 3 => ![![1, 0], ![0, -1]]

/-- Every Pauli matrix is Hermitian. -/
theorem pauli_conjTranspose (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

/-- Trace of single-qubit Pauli matrices: `Tr(I) = 2` and `Tr(σ_j) = 0`. -/
theorem pauli_trace (a : Fin 4) : Matrix.trace (pauli a) = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  norm_num

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices: `Tr(σ_a σ_b) = 2 δ_{ab}`. -/
theorem pauli_mul_trace (a b : Fin 4) :
    Matrix.trace (pauli a * pauli b) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- `N`-qubit tensor product of single-qubit matrices acting on `Fin N → Fin 2`. -/
def kronN (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  fun x y => ∏ k : Fin N, A k (x k) (y k)

/-- Multiplication of `N`-qubit product matrices acts factorwise. -/
theorem kronN_mul (N : ℕ) (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    kronN N A * kronN N B = kronN N (fun k => A k * B k) := by
  ext x y
  simp only [Matrix.mul_apply, kronN]
  have hprod :
      (∑ z : Fin N → Fin 2, (∏ k : Fin N, A k (x k) (z k)) * (∏ k : Fin N, B k (z k) (y k))) =
        ∑ z : Fin N → Fin 2, ∏ k : Fin N, A k (x k) (z k) * B k (z k) (y k) := by
    refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  exact (Fintype.prod_sum (fun (k : Fin N) (b : Fin 2) => A k (x k) b * B k b (y k))).symm

/-- Conjugate transpose of an `N`-qubit product matrix acts factorwise. -/
theorem kronN_conjTranspose (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (kronN N A)ᴴ = kronN N (fun k => (A k)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, kronN, star_prod]

/-- Trace of an `N`-qubit product matrix equals the product of local traces. -/
theorem kronN_trace (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (kronN N A) = ∏ k : Fin N, Matrix.trace (A k) := by
  simp only [Matrix.trace, Matrix.diag, kronN]
  exact (Fintype.prod_sum (fun (k : Fin N) (b : Fin 2) => A k b b)).symm

/-- The `N`-qubit identity matrix is `kronN N (fun _ => pauli 0)`. -/
theorem kronN_pauli_zero (N : ℕ) :
    kronN N (fun _ => pauli 0) = (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) := by
  ext x y
  simp only [kronN, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun k _ => ?_
    generalize x k = b
    fin_cases b <;> simp [pauli]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin N, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    generalize hx : x k = a at hk
    generalize hy : y k = b at hk
    fin_cases a <;> fin_cases b <;> simp_all [pauli]

/-- `N`-qubit Pauli string operator `⊗_{k : Fin N} pauli (a k)`. -/
def pauliTensor (N : ℕ) (a : Fin N → Fin 4) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kronN N (fun k => pauli (a k))

/-- Every `N`-qubit Pauli tensor is Hermitian. -/
theorem pauliTensor_conjTranspose (N : ℕ) (a : Fin N → Fin 4) :
    (pauliTensor N a)ᴴ = pauliTensor N a := by
  unfold pauliTensor
  rw [kronN_conjTranspose]
  simp only [pauli_conjTranspose]

/-- Orthogonality of `N`-qubit Pauli strings: `Tr(P_a P_b) = 2^N δ_{ab}`. -/
theorem pauliTensor_mul_trace (N : ℕ) (a b : Fin N → Fin 4) :
    Matrix.trace (pauliTensor N a * pauliTensor N b) = if a = b then (2 : ℂ) ^ N else 0 := by
  unfold pauliTensor
  rw [kronN_mul, kronN_trace]
  simp_rw [pauli_mul_trace]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    have hex : ∃ k : Fin N, a k ≠ b k := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Trace of an `N`-qubit Pauli string: `2^N` for `I^{⊗N}`, and `0` otherwise. -/
theorem pauliTensor_trace (N : ℕ) (a : Fin N → Fin 4) :
    Matrix.trace (pauliTensor N a) = if a = 0 then (2 : ℂ) ^ N else 0 := by
  have h1 : pauliTensor N a = pauliTensor N a * pauliTensor N 0 := by
    change pauliTensor N a = pauliTensor N a * kronN N (fun _ => pauli 0)
    rw [kronN_pauli_zero, Matrix.mul_one]
  rw [h1, pauliTensor_mul_trace]

/-- The `N`-qubit Pauli-correlation state family of Eq. (1):
`ρ = 2⁻ᴺ (I + c₁ σ₁^{⊗N} + c₂ σ₂^{⊗N} + c₃ σ₃^{⊗N})`. -/
def pauliCorrOp (N : ℕ) (c : Fin 3 → ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((2 ^ N : ℝ)⁻¹ : ℂ) •
    (pauliTensor N 0 + ∑ j : Fin 3, (c j : ℂ) • pauliTensor N (fun _ => j.succ))

/-- Every Pauli-correlation operator in Eq. (1) is Hermitian. -/
theorem pauliCorrOp_conjTranspose (N : ℕ) (c : Fin 3 → ℝ) :
    (pauliCorrOp N c)ᴴ = pauliCorrOp N c := by
  unfold pauliCorrOp
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    pauliTensor_conjTranspose, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, pauliTensor_conjTranspose]
  simp

/-- Every Pauli-correlation operator in Eq. (1) has unit trace for `N ≥ 1`. -/
theorem pauliCorrOp_trace (N : ℕ) (hN : 1 ≤ N) (c : Fin 3 → ℝ) :
    Matrix.trace (pauliCorrOp N c) = 1 := by
  unfold pauliCorrOp
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, pauliTensor_trace]
  have h0 : ∀ j : Fin 3, Matrix.trace ((c j : ℂ) • pauliTensor N (fun _ => j.succ)) = 0 := by
    intro j
    rw [Matrix.trace_smul, pauliTensor_trace]
    have hne : (fun _ : Fin N => j.succ) ≠ (0 : Fin N → Fin 4) := by
      intro heq
      have h := congrFun heq ⟨0, hN⟩
      exact Fin.succ_ne_zero j h
    simp [hne]
  simp only [↓reduceIte, h0, Finset.sum_const_zero, add_zero, smul_eq_mul]
  have h2 : ((2 : ℝ) ^ N : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0))
  push_cast
  field_simp

/-- Purity of the `N`-qubit Pauli-correlation state (Eq. (7) for `N = 3`, and general `N ≥ 1`):
`Tr(ρ²) = 2⁻ᴺ (1 + c₁² + c₂² + c₃²)`. -/
theorem pauliCorrOp_sq_trace (N : ℕ) (hN : 1 ≤ N) (c : Fin 3 → ℝ) :
    Matrix.trace (pauliCorrOp N c * pauliCorrOp N c) =
      (((1 + c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) / 2 ^ N : ℝ) : ℂ) := by
  unfold pauliCorrOp
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  have hne0 : ∀ j : Fin 3, (fun _ : Fin N => j.succ) ≠ (0 : Fin N → Fin 4) := by
    intro j heq
    exact Fin.succ_ne_zero j (congrFun heq ⟨0, hN⟩)
  have hne : ∀ j k : Fin 3, j ≠ k →
      (fun _ : Fin N => j.succ) ≠ (fun _ : Fin N => k.succ) := by
    intro j k hjk heq
    exact hjk (Fin.succ_injective _ (congrFun heq ⟨0, hN⟩))
  have hexp :
      Matrix.trace
        ((pauliTensor N 0 + ∑ j : Fin 3, (c j : ℂ) • pauliTensor N (fun _ => j.succ)) *
          (pauliTensor N 0 + ∑ k : Fin 3, (c k : ℂ) • pauliTensor N (fun _ => k.succ))) =
        (2 : ℂ) ^ N * (1 + (c 0 : ℂ) ^ 2 + (c 1 : ℂ) ^ 2 + (c 2 : ℂ) ^ 2) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, pauliTensor_mul_trace,
      ↓reduceIte, smul_eq_mul]
    have h0j : ∀ j : Fin 3, ((0 : Fin N → Fin 4) = fun _ => j.succ) ↔ False :=
      fun j => ⟨fun h => hne0 j h.symm, False.elim⟩
    have hj0 : ∀ j : Fin 3, ((fun _ : Fin N => j.succ) = (0 : Fin N → Fin 4)) ↔ False :=
      fun j => ⟨hne0 j, False.elim⟩
    simp only [h0j, hj0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have hdiag :
        (∑ k : Fin 3, (c k : ℂ) * ∑ j : Fin 3, (c j : ℂ) *
            if (fun _ : Fin N => j.succ) = (fun _ : Fin N => k.succ) then (2 : ℂ) ^ N else 0) =
          ∑ k : Fin 3, (c k : ℂ) ^ 2 * (2 : ℂ) ^ N := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [pow_two, mul_assoc]
      · intro j _ hjk
        simp [hne j k hjk]
      · simp
    rw [hdiag, Fin.sum_univ_three]
    ring
  rw [hexp]
  simp only [smul_eq_mul]
  have h2 : ((2 : ℝ) ^ N : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0))
  push_cast
  field_simp

/-- Squared Hilbert–Schmidt norm `‖A‖₂² = Tr(Aᴴ A)` as a real number (via `.re`). -/
def hsNormSq {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * A)).re

/-- Squared Hilbert–Schmidt norm equals the sum of squared entry moduli, hence is nonnegative. -/
theorem hsNormSq_eq_sum_norm_sq {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    hsNormSq A = ∑ i : α, ∑ j : α, ‖A j i‖ ^ 2 := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (A j i) * A j i = ((‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- Squared Hilbert–Schmidt norm is nonnegative. -/
theorem hsNormSq_nonneg {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For Hermitian matrices, `‖A - B‖₂² = Re Tr(A² - 2 A B + B²)` (Eq. (4)). -/
theorem hsNormSq_sub_hermitian {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    hsNormSq (A - B) = (Matrix.trace (A * A) - 2 * Matrix.trace (A * B) + Matrix.trace (B * B)).re := by
  unfold hsNormSq
  rw [Matrix.conjTranspose_sub, hA, hB, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  congr 1
  ring

/-! ## Section 2: Single-qubit Bloch projectors and SU(2) parametrization (Eqs. (8)–(9)) -/

/-- Rank-one single-qubit projector `(I + (-1)^b (u₁ σ₁ + u₂ σ₂ + u₃ σ₃)) / 2`. -/
def projBloch (u : Fin 3 → ℝ) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) •
    (pauli 0 + ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) •
      ∑ j : Fin 3, (u j : ℂ) • pauli j.succ)

/-- Bloch vector produced from the SU(2) coordinates `(t, y₁, y₂, y₃)` in Sec. II (pp. 3–5). -/
def su2Bloch (t y₁ y₂ y₃ : ℝ) : Fin 3 → ℝ
  | 0 => 2 * (-t * y₂ + y₁ * y₃)
  | 1 => 2 * (t * y₁ + y₂ * y₃)
  | 2 => t ^ 2 - y₁ ^ 2 - y₂ ^ 2 + y₃ ^ 2

/-- The SU(2) unitary `V = t I + i (y₁ σ₁ + y₂ σ₂ + y₃ σ₃)` used in Sec. II. -/
def su2Unitary (t y₁ y₂ y₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t : ℂ) • pauli 0 + (Complex.I * y₁) • pauli 1 +
    (Complex.I * y₂) • pauli 2 + (Complex.I * y₃) • pauli 3

/-- The Bloch vector of any normalized SU(2) tuple lies on the unit sphere (p. 4). -/
theorem su2Bloch_unit {t y₁ y₂ y₃ : ℝ} (h : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    ∑ j : Fin 3, (su2Bloch t y₁ y₂ y₃ j) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  simp only [su2Bloch]
  nlinarith [sq_nonneg (t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 - 1)]

/-- `V = t I + i y⃗ · σ⃗` is unitary whenever `t² + y₁² + y₂² + y₃² = 1`. -/
theorem su2Unitary_unitary {t y₁ y₂ y₃ : ℝ} (h : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1) :
    su2Unitary t y₁ y₂ y₃ * (su2Unitary t y₁ y₂ y₃)ᴴ = 1 ∧
      (su2Unitary t y₁ y₂ y₃)ᴴ * su2Unitary t y₁ y₂ y₃ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Unitary, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    nlinarith [h]

/-- Computational-basis projector `|b⟩⟨b|` on a single qubit. -/
def compProj (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single b b 1

/-- Conjugating computational projectors `|b⟩⟨b|` by `su2Unitary t y₁ y₂ y₃` reproduces
`projBloch (su2Bloch t y₁ y₂ y₃) b`, verifying Eqs. (8)–(9)'s Bloch formulas. -/
theorem su2Unitary_conj_compProj {t y₁ y₂ y₃ : ℝ} (h : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1)
    (b : Fin 2) :
    su2Unitary t y₁ y₂ y₃ * compProj b * (su2Unitary t y₁ y₂ y₃)ᴴ =
      projBloch (su2Bloch t y₁ y₂ y₃) b := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Unitary, compProj, projBloch, su2Bloch, pauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      -Complex.ofReal_pow] <;>
    nlinarith [h]

/-- Every Bloch projector is Hermitian. -/
theorem projBloch_conjTranspose (u : Fin 3 → ℝ) (b : Fin 2) :
    (projBloch u b)ᴴ = projBloch u b := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [projBloch, pauli, Fin.sum_univ_three] <;> ring

/-- Completeness of a single-qubit Bloch projective measurement: `Π₀ + Π₁ = I`. -/
theorem projBloch_sum_eq_one (u : Fin 3 → ℝ) :
    projBloch u 0 + projBloch u 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [projBloch, pauli, Fin.sum_univ_three] <;> ring

/-- Orthogonality and idempotence of unit-Bloch projectors: `Π_b Π_{b'} = δ_{b,b'} Π_b`. -/
theorem projBloch_mul {u : Fin 3 → ℝ} (hu : ∑ j : Fin 3, (u j) ^ 2 = 1) (b₁ b₂ : Fin 2) :
    projBloch u b₁ * projBloch u b₂ = if b₁ = b₂ then projBloch u b₁ else 0 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hu
  fin_cases b₁ <;> fin_cases b₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [projBloch, pauli, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    nlinarith [hu']

/-- Every Bloch projector has unit trace. -/
theorem projBloch_trace (u : Fin 3 → ℝ) (b : Fin 2) :
    Matrix.trace (projBloch u b) = 1 := by
  fin_cases b <;>
    simp [projBloch, pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- Sandwiching a Pauli matrix `σ_{j+1}` by a unit-Bloch projector `Π_b` yields
`(-1)^b u_j Π_b`. This is the single-qubit engine behind Eqs. (8)–(9) and general `N`. -/
theorem projBloch_mul_pauli_mul {u : Fin 3 → ℝ} (hu : ∑ j : Fin 3, (u j) ^ 2 = 1)
    (b : Fin 2) (j : Fin 3) :
    projBloch u b * pauli j.succ * projBloch u b =
      (((if b = 0 then (1 : ℝ) else -1) * u j : ℝ) : ℂ) • projBloch u b := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := ∑ l : Fin 3, (u l : ℂ) • pauli l.succ
  have hanti : S * pauli j.succ + pauli j.succ * S = (2 * (u j : ℂ)) • pauli 0 := by
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
      simp [S, pauli, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hsand : S * pauli j.succ * S =
      (2 * (u j : ℂ)) • S - ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 : ℝ) : ℂ) • pauli j.succ := by
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
      simp [S, pauli, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        -Complex.ofReal_pow] <;> ring
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hu
  rw [hu', Complex.ofReal_one, one_smul] at hsand
  have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [pauli]
  set s : ℂ := ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ)
  have hs2 : s * s = 1 := by fin_cases b <;> simp [s]
  have hproj : projBloch u b = ((2 : ℝ)⁻¹ : ℂ) • (1 + s • S) := by
    unfold projBloch; rw [hp0]
  rw [hproj, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  have hexp : (1 + s • S) * pauli j.succ * (1 + s • S) =
      (2 * s * (u j : ℂ)) • (1 + s • S) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hs2, one_smul, hsand]
    have hmid : s • (pauli j.succ * S) + s • (S * pauli j.succ) =
        (2 * s * (u j : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← smul_add, add_comm (pauli j.succ * S), hanti, hp0, smul_smul]
      congr 1; ring
    calc
      pauli j.succ + s • (S * pauli j.succ) +
          (s • (pauli j.succ * S) + ((2 * (u j : ℂ)) • S - pauli j.succ))
          = (s • (pauli j.succ * S) + s • (S * pauli j.succ)) + (2 * (u j : ℂ)) • S := by abel
      _ = (2 * s * (u j : ℂ)) • 1 + (2 * (u j : ℂ)) • S := by rw [hmid]
      _ = (2 * s * (u j : ℂ)) • (1 + s • S) := by
            rw [smul_add, smul_smul]
            congr 2
            calc (2 * (u j : ℂ)) = (2 * (u j : ℂ)) * (s * s) := by rw [hs2, mul_one]
              _ = 2 * s * (u j : ℂ) * s := by ring
  rw [hexp, smul_smul]
  congr 1
  simp only [Complex.ofReal_mul, s]
  push_cast
  ring

/-! ## Section 3: Adaptive sequential von Neumann measurements & Theorem 1 (general `N ≥ 2`) -/

/-- An adaptive sequential rank-one projective measurement on the first `k` qubits:
the measurement Bloch axis on qubit `i` may depend on all previous outcomes `0, ..., i - 1`. -/
structure AdaptiveProjectiveMeas (k : ℕ) where
  /-- Unit Bloch vector chosen on qubit `i` given earlier outcomes on `0, ..., i - 1`. -/
  bloch : ∀ (i : Fin k), (Fin i.val → Fin 2) → Fin 3 → ℝ
  /-- Unit-norm condition on every adaptive Bloch vector. -/
  unit : ∀ (i : Fin k) (hist : Fin i.val → Fin 2), ∑ j : Fin 3, (bloch i hist j) ^ 2 = 1

/-- Prefix of an outcome string `s : Fin k → Fin 2` before position `i`. -/
def outcomePrefix {k : ℕ} (s : Fin k → Fin 2) (i : Fin k) : Fin i.val → Fin 2 :=
  fun r => s ⟨r.val, lt_trans r.isLt i.isLt⟩

/-- Product rank-one projector `Π_{s_0} ⊗ Π_{s_1|s_0} ⊗ ⋯ ⊗ Π_{s_{k-1}|s_0…s_{k-2}}` on
the first `k` qubits. -/
def projBranch {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  kronN k (fun i => projBloch (M.bloch i (outcomePrefix s i)) (s i))

/-- Tensor product of an operator on the first `k` qubits with an operator on qubit `k`
(the `(k+1)`-th qubit). -/
def tensorLast {k : ℕ} (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ :=
  fun x y => A (fun i => x i.castSucc) (fun i => y i.castSucc) * B (x (Fin.last k)) (y (Fin.last k))

/-- `tensorLast` agrees with `kronN (k + 1)` on factorized operators. -/
theorem tensorLast_kronN {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorLast (kronN k A) B =
      kronN (k + 1) (Fin.snoc A B) := by
  ext x y
  simp only [tensorLast, kronN, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Multiplication of `tensorLast` operators acts factorwise. -/
theorem tensorLast_mul {k : ℕ} (A₁ A₂ : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorLast A₁ B₁ * tensorLast A₂ B₂ = tensorLast (A₁ * A₂) (B₁ * B₂) := by
  ext x y
  simp only [Matrix.mul_apply, tensorLast]
  let e : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 :=
    { toFun := fun z => (fun i => z i.castSucc, z (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      right_inv := fun ⟨u, b⟩ => by
        ext i <;> simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  trans (∑ u : Fin k → Fin 2, ∑ b : Fin 2,
      (A₁ (fun i => x i.castSucc) u * A₂ u (fun i => y i.castSucc)) *
        (B₁ (x (Fin.last k)) b * B₂ b (y (Fin.last k))))
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

/-- Conjugate transpose of `tensorLast` acts factorwise. -/
theorem tensorLast_conjTranspose {k : ℕ} (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorLast A B)ᴴ = tensorLast Aᴴ Bᴴ := by
  ext x y
  simp [tensorLast, star_mul']

/-- Trace of `tensorLast` equals the product of traces. -/
theorem tensorLast_trace {k : ℕ} (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (tensorLast A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, tensorLast]
  let e : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 :=
    { toFun := fun z => (fun i => z i.castSucc, z (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨u, b⟩ => by ext i <;> simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [e]

/-- Branch projectors of an adaptive sequential measurement are Hermitian. -/
theorem projBranch_conjTranspose {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) :
    (projBranch M s)ᴴ = projBranch M s := by
  unfold projBranch
  rw [kronN_conjTranspose]
  simp only [projBloch_conjTranspose]

/-- Branch projectors of an adaptive sequential measurement are pairwise orthogonal and
idempotent: `Π(s) Π(s') = δ_{s,s'} Π(s)`. -/
theorem projBranch_mul {k : ℕ} (M : AdaptiveProjectiveMeas k) (s s' : Fin k → Fin 2) :
    projBranch M s * projBranch M s' = if s = s' then projBranch M s else 0 := by
  unfold projBranch
  rw [kronN_mul]
  by_cases hss : s = s'
  · subst hss
    simp only [↓reduceIte]
    congr 1
    funext i
    rw [projBloch_mul (M.unit i (outcomePrefix s i))]
    simp
  · simp only [hss, ↓reduceIte]
    have hex : ∃ n : ℕ, ∃ hn : n < k, s ⟨n, hn⟩ ≠ s' ⟨n, hn⟩ := by
      by_contra hall
      push Not at hall
      apply hss
      funext i
      exact hall i.val i.isLt
    let n₀ := Nat.find hex
    have hn₀_spec : ∃ hn : n₀ < k, s ⟨n₀, hn⟩ ≠ s' ⟨n₀, hn⟩ := Nat.find_spec hex
    obtain ⟨hn₀_lt, hn₀_ne⟩ := hn₀_spec
    let i₀ : Fin k := ⟨n₀, hn₀_lt⟩
    have hpref : outcomePrefix s i₀ = outcomePrefix s' i₀ := by
      funext r
      have hr : r.val < n₀ := r.isLt
      have hnot := Nat.find_min hex hr
      push Not at hnot
      exact hnot (lt_trans r.isLt hn₀_lt)
    ext x y
    simp only [kronN, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hpref, projBloch_mul (M.unit i₀ (outcomePrefix s' i₀)),
      ite_eq_right_iff.mpr (fun h => absurd h hn₀_ne)]
    rfl

/-- Every adaptive branch projector has unit trace. -/
theorem projBranch_trace {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) :
    Matrix.trace (projBranch M s) = 1 := by
  unfold projBranch
  rw [kronN_trace]
  simp [projBloch_trace]

/-- Completeness of adaptive sequential projective measurements: `∑_s Π(s) = I`. -/
theorem projBranch_sum_eq_one : ∀ (k : ℕ) (M : AdaptiveProjectiveMeas k),
    ∑ s : Fin k → Fin 2, projBranch M s = 1
  | 0, M => by
    ext x y
    have hx : x = y := funext fun i => i.elim0
    subst hx
    simp only [Matrix.sum_apply, projBranch, kronN, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
    · simp
    · intro s _ hs
      exfalso
      exact hs (funext fun i => i.elim0)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | k + 1, M => by
    let M' : AdaptiveProjectiveMeas k :=
      { bloch := fun i hist => M.bloch i.castSucc hist
        unit := fun i hist => M.unit i.castSucc hist }
    have ih := projBranch_sum_eq_one k M'
    let e : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 :=
      { toFun := fun s => (fun i => s i.castSucc, s (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun s => by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨u, b⟩ => by ext i <;> simp }
    have hsplit :
        (∑ s : Fin (k + 1) → Fin 2, projBranch M s) =
          ∑ u : Fin k → Fin 2, ∑ b : Fin 2,
            tensorLast (projBranch M' u)
              (projBloch (M.bloch (Fin.last k) u) b) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
      ext x y
      simp only [projBranch, kronN, tensorLast, Fin.prod_univ_castSucc, e, Equiv.coe_fn_symm_mk,
        Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hp : outcomePrefix (Fin.snoc (α := fun _ => Fin 2) u b) i.castSucc = outcomePrefix u i := by
          funext r
          simp only [outcomePrefix]
          have hcast : (⟨r.val, lt_trans r.isLt i.castSucc.isLt⟩ : Fin (k + 1)) =
              (⟨r.val, lt_trans r.isLt i.isLt⟩ : Fin k).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        simp only [M', hp]
      · have hp : outcomePrefix (Fin.snoc (α := fun _ => Fin 2) u b) (Fin.last k) = u := by
          funext r
          simp only [outcomePrefix]
          have hcast : (⟨r.val, lt_trans r.isLt (Fin.last k).isLt⟩ : Fin (k + 1)) = r.castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        rw [hp]
    rw [hsplit]
    ext x y
    simp only [Matrix.sum_apply, tensorLast, Matrix.one_apply]
    have hsumB : ∀ u : Fin k → Fin 2,
        ∑ b : Fin 2, projBranch M' u (fun i => x i.castSucc) (fun i => y i.castSucc) *
            projBloch (M.bloch (Fin.last k) u) b (x (Fin.last k)) (y (Fin.last k)) =
          projBranch M' u (fun i => x i.castSucc) (fun i => y i.castSucc) *
            (if x (Fin.last k) = y (Fin.last k) then 1 else 0) := by
      intro u
      rw [← Finset.mul_sum, Fin.sum_univ_two]
      congr 1
      have h1 := congrFun (congrFun (projBloch_sum_eq_one (M.bloch (Fin.last k) u))
        (x (Fin.last k))) (y (Fin.last k))
      simpa [Matrix.one_apply] using h1
    simp_rw [hsumB]
    rw [← Finset.sum_mul]
    have hih := congrFun (congrFun ih (fun i => x i.castSucc)) (fun i => y i.castSucc)
    simp only [Matrix.sum_apply, Matrix.one_apply] at hih
    rw [hih]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      by_cases hlast : x (Fin.last k) = y (Fin.last k)
      · have hinit : (fun i : Fin k => x i.castSucc) ≠ (fun i : Fin k => y i.castSucc) := by
          intro h
          apply hxy
          funext i
          refine Fin.lastCases hlast (fun j => congrFun h j) i
        simp [hinit]
      · simp [hlast]

/-- Extended branch projector `Π(s) ⊗ I₂` acting on `k + 1` qubits. -/
def extProjBranch {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) :
    Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ :=
  tensorLast (projBranch M s) 1

/-- Post-measurement state `χ = ∑_s (Π(s) ⊗ I₂) ρ (Π(s) ⊗ I₂)` after an adaptive sequential
von Neumann measurement on the first `k` qubits. -/
def postMeasState {k : ℕ} (M : AdaptiveProjectiveMeas k)
    (ρ : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) :
    Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ :=
  ∑ s : Fin k → Fin 2, extProjBranch M s * ρ * extProjBranch M s

/-- A Hermitian operator `χ` on `k + 1` qubits is zero-discord (classical on the first `k`
qubits) with respect to an adaptive strategy `M` if it is block-diagonal in `M`'s branch basis:
`χ = ∑_s Π(s) ⊗ σ_s` with Hermitian `σ_s`. -/
def IsZeroDiscordFor {k : ℕ} (M : AdaptiveProjectiveMeas k)
    (χ : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) : Prop :=
  ∃ σ : (Fin k → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ s, (σ s)ᴴ = σ s) ∧ χ = ∑ s : Fin k → Fin 2, tensorLast (projBranch M s) (σ s)

/-- The set `Ω_{k+1}` of all zero-discord Hermitian states with respect to some adaptive
sequential von Neumann measurement on the first `k` qubits (Eq. (3)). -/
def IsZeroDiscord (k : ℕ) (χ : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) : Prop :=
  ∃ M : AdaptiveProjectiveMeas k, IsZeroDiscordFor M χ

/-- Multipartite geometric discord of a `(k + 1)`-qubit state (Eq. (3)):
`D_G^{(k+1)}(ρ) = inf_{χ ∈ Ω_{k+1}} ‖ρ - χ‖₂²`. -/
def multipartiteGeometricDiscord (k : ℕ)
    (ρ : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) : ℝ :=
  sInf { d : ℝ | ∃ χ, IsZeroDiscord k χ ∧ d = hsNormSq (ρ - χ) }

/-- Product of adaptive Bloch components along outcome branch `s` for Pauli direction `j`:
`w(s, j) = ∏_{i < k} (-1)^{s_i} u_j(i, s_{<i})`. -/
def branchCoeff {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) (j : Fin 3) : ℝ :=
  ∏ i : Fin k, (if s i = 0 then (1 : ℝ) else -1) * M.bloch i (outcomePrefix s i) j

/-- Exact post-measurement branch operator on `pauliCorrOp (k + 1) c` (generalizing Eqs. (8)–(9)
and the `N = 3, 4` ensembles to arbitrary `k + 1` qubits). -/
theorem extProjBranch_pauliCorrOp {k : ℕ} (M : AdaptiveProjectiveMeas k)
    (c : Fin 3 → ℝ) (s : Fin k → Fin 2) :
    extProjBranch M s * pauliCorrOp (k + 1) c * extProjBranch M s =
      tensorLast (projBranch M s)
        (((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) •
          (pauli 0 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ)) := by
  have hterm : ∀ j : Fin 3,
      extProjBranch M s * pauliTensor (k + 1) (fun _ => j.succ) * extProjBranch M s =
        tensorLast (projBranch M s) (((branchCoeff M s j : ℝ) : ℂ) • pauli j.succ) := by
    intro j
    have hsplit : pauliTensor (k + 1) (fun _ => j.succ) =
        tensorLast (pauliTensor k (fun _ => j.succ)) (pauli j.succ) := by
      unfold pauliTensor
      rw [tensorLast_kronN]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun r => ?_) i <;> simp
    rw [hsplit, extProjBranch, tensorLast_mul, tensorLast_mul, Matrix.one_mul, Matrix.mul_one]
    have hfirst : projBranch M s * pauliTensor k (fun _ => j.succ) * projBranch M s =
        ((branchCoeff M s j : ℝ) : ℂ) • projBranch M s := by
      unfold projBranch pauliTensor
      rw [kronN_mul, kronN_mul]
      ext x y
      simp only [kronN, Matrix.smul_apply, smul_eq_mul, branchCoeff, Complex.ofReal_prod]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hstep := congrFun (congrFun
        (projBloch_mul_pauli_mul (M.unit i (outcomePrefix s i)) (s i) j) (x i)) (y i)
      simpa only [Matrix.smul_apply, smul_eq_mul] using hstep
    rw [hfirst]
    ext x y
    simp only [tensorLast, Matrix.smul_apply, smul_eq_mul]
    ring
  have hzero : extProjBranch M s * pauliTensor (k + 1) 0 * extProjBranch M s =
      tensorLast (projBranch M s) (pauli 0) := by
    change extProjBranch M s * kronN (k + 1) (fun _ => pauli 0) * extProjBranch M s = _
    rw [kronN_pauli_zero, Matrix.mul_one, extProjBranch, tensorLast_mul, projBranch_mul]
    simp only [↓reduceIte, Matrix.one_mul]
    have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
    rw [hp0]
  unfold pauliCorrOp
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul, hzero]
  have hsum :
      (∑ j : Fin 3, extProjBranch M s * ((c j : ℂ) • pauliTensor (k + 1) (fun _ => j.succ)) *
          extProjBranch M s) =
        ∑ j : Fin 3, tensorLast (projBranch M s)
          (((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hterm j]
    ext x y
    simp only [tensorLast, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hsum]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, tensorLast, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => by ring

/-- `postMeasState M (pauliCorrOp (k + 1) c)` belongs to `Ω_{k+1}` (`IsZeroDiscordFor M`). -/
theorem postMeasState_isZeroDiscordFor {k : ℕ} (M : AdaptiveProjectiveMeas k) (c : Fin 3 → ℝ) :
    IsZeroDiscordFor M (postMeasState M (pauliCorrOp (k + 1) c)) := by
  refine ⟨fun s => ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) •
      (pauli 0 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ), ?_, ?_⟩
  · intro s
    dsimp only
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
      pauli_conjTranspose, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, pauli_conjTranspose]
    simp
  · unfold postMeasState
    exact Finset.sum_congr rfl fun s _ => extProjBranch_pauliCorrOp M c s

/-- Pythagorean theorem for Hilbert–Schmidt distance to any zero-discord state aligned with `M`:
`‖ρ - χ‖₂² = ‖ρ - Φ_M(ρ)‖₂² + ‖Φ_M(ρ) - χ‖₂² ≥ ‖ρ - Φ_M(ρ)‖₂²`. -/
theorem hsNormSq_pythagoras_zeroDiscord {k : ℕ} (M : AdaptiveProjectiveMeas k)
    {ρ χ : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ}
    (hρ : ρᴴ = ρ) (hχ : IsZeroDiscordFor M χ) :
    hsNormSq (ρ - χ) =
      hsNormSq (ρ - postMeasState M ρ) + hsNormSq (postMeasState M ρ - χ) := by
  obtain ⟨σ, hσ, rfl⟩ := hχ
  have hχH : (∑ s : Fin k → Fin 2, tensorLast (projBranch M s) (σ s))ᴴ =
      ∑ s : Fin k → Fin 2, tensorLast (projBranch M s) (σ s) := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tensorLast_conjTranspose, projBranch_conjTranspose, hσ s]
  have hΦH : (postMeasState M ρ)ᴴ = postMeasState M ρ := by
    unfold postMeasState
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρ]
    simp [extProjBranch, tensorLast_conjTranspose, projBranch_conjTranspose, Matrix.mul_assoc]
  have hcross : Matrix.trace ((ρ - postMeasState M ρ) *
      (postMeasState M ρ - ∑ s : Fin k → Fin 2, tensorLast (projBranch M s) (σ s))) = 0 := by
    have hcomm_proj : ∀ (s : Fin k → Fin 2) (A : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ),
        extProjBranch M s * (postMeasState M A) = extProjBranch M s * A * extProjBranch M s := by
      intro s A
      unfold postMeasState
      rw [Matrix.mul_sum, Finset.sum_eq_single s]
      · simp only [extProjBranch, ← Matrix.mul_assoc, tensorLast_mul, projBranch_mul,
          ↓reduceIte, Matrix.one_mul]
      · intro s' _ hne
        simp only [extProjBranch, ← Matrix.mul_assoc, tensorLast_mul, projBranch_mul,
          Ne.symm hne, ↓reduceIte, Matrix.one_mul]
        have hz : tensorLast (0 : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
            (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          ext x y; simp [tensorLast]
        rw [hz, Matrix.zero_mul, Matrix.zero_mul]
      · simp
    have htr_eq : ∀ Y : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ,
        (∀ s, extProjBranch M s * Y = Y * extProjBranch M s) →
        Matrix.trace (ρ * Y) = Matrix.trace (postMeasState M ρ * Y) := by
      intro Y hY
      have h1 : Matrix.trace (postMeasState M ρ * Y) =
          ∑ s : Fin k → Fin 2, Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * Y) := by
        unfold postMeasState
        rw [Matrix.sum_mul, Matrix.trace_sum]
      rw [h1]
      have hterm : ∀ s : Fin k → Fin 2,
          Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * Y) =
            Matrix.trace (extProjBranch M s * (ρ * Y)) := by
        intro s
        calc
          Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * Y)
              = Matrix.trace (extProjBranch M s * ρ * (Y * extProjBranch M s)) := by
                  rw [Matrix.mul_assoc, hY s]
          _ = Matrix.trace ((extProjBranch M s * ρ * Y) * extProjBranch M s) := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.trace (extProjBranch M s * (extProjBranch M s * ρ * Y)) := by
                  rw [Matrix.trace_mul_comm]
          _ = Matrix.trace ((extProjBranch M s * extProjBranch M s) * (ρ * Y)) := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.trace (extProjBranch M s * (ρ * Y)) := by
                  have hidem : extProjBranch M s * extProjBranch M s = extProjBranch M s := by
                    simp [extProjBranch, tensorLast_mul, projBranch_mul]
                  rw [hidem]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul]
      have hsum1 : ∑ s : Fin k → Fin 2, extProjBranch M s = 1 := by
        ext x y
        simp only [Matrix.sum_apply, extProjBranch, tensorLast, Matrix.one_apply]
        rw [← Finset.sum_mul]
        have h1 := congrFun (congrFun (projBranch_sum_eq_one k M) (fun i => x i.castSucc))
          (fun i => y i.castSucc)
        simp only [Matrix.sum_apply, Matrix.one_apply] at h1
        rw [h1]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp only [hxy, ↓reduceIte]
          by_cases hlast : x (Fin.last k) = y (Fin.last k)
          · have hinit : (fun i : Fin k => x i.castSucc) ≠ (fun i : Fin k => y i.castSucc) := by
              intro h; apply hxy; funext i
              exact Fin.lastCases hlast (fun j => congrFun h j) i
            simp [hinit]
          · simp [hlast]
      rw [hsum1, Matrix.one_mul]
    have hcomm_Y : ∀ s,
        extProjBranch M s * (postMeasState M ρ - ∑ t, tensorLast (projBranch M t) (σ t)) =
          (postMeasState M ρ - ∑ t, tensorLast (projBranch M t) (σ t)) * extProjBranch M s := by
      intro s
      have h1 : extProjBranch M s * postMeasState M ρ = postMeasState M ρ * extProjBranch M s := by
        rw [hcomm_proj s ρ]
        unfold postMeasState
        rw [Matrix.sum_mul, Finset.sum_eq_single s]
        · simp only [extProjBranch, Matrix.mul_assoc, tensorLast_mul, projBranch_mul,
            ↓reduceIte, Matrix.mul_one]
        · intro s' _ hne
          simp only [extProjBranch, Matrix.mul_assoc, tensorLast_mul, projBranch_mul,
            hne, ↓reduceIte, Matrix.mul_one]
          have hz : tensorLast (0 : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
              (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
            ext x y; simp [tensorLast]
          rw [hz, Matrix.mul_zero, Matrix.mul_zero]
        · simp
      have h2 : extProjBranch M s * (∑ t, tensorLast (projBranch M t) (σ t)) =
          (∑ t, tensorLast (projBranch M t) (σ t)) * extProjBranch M s := by
        rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single s, Finset.sum_eq_single s]
        · simp [extProjBranch, tensorLast_mul, projBranch_mul]
        · intro t _ hne
          simp only [extProjBranch, tensorLast_mul, projBranch_mul, hne, ↓reduceIte]
          ext x y; simp [tensorLast]
        · simp
        · intro t _ hne
          simp only [extProjBranch, tensorLast_mul, projBranch_mul, Ne.symm hne, ↓reduceIte]
          ext x y; simp [tensorLast]
        · simp
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    rw [Matrix.sub_mul, Matrix.trace_sub, htr_eq _ hcomm_Y, sub_self]
  have hsplit : ρ - ∑ s, tensorLast (projBranch M s) (σ s) =
      (ρ - postMeasState M ρ) + (postMeasState M ρ - ∑ s, tensorLast (projBranch M s) (σ s)) := by
    abel
  have hA : (ρ - postMeasState M ρ)ᴴ = ρ - postMeasState M ρ := by
    rw [Matrix.conjTranspose_sub, hρ, hΦH]
  have hB : (postMeasState M ρ - ∑ s, tensorLast (projBranch M s) (σ s))ᴴ =
      postMeasState M ρ - ∑ s, tensorLast (projBranch M s) (σ s) := by
    rw [Matrix.conjTranspose_sub, hΦH, hχH]
  have hcross' : Matrix.trace ((postMeasState M ρ - ∑ s, tensorLast (projBranch M s) (σ s)) *
      (ρ - postMeasState M ρ)) = 0 := by
    rw [Matrix.trace_mul_comm]
    exact hcross
  rw [hsplit]
  unfold hsNormSq
  rw [Matrix.conjTranspose_add, hA, hB, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross, hcross']
  simp only [add_zero, zero_add, Complex.add_re]

/-- Exact trace of `(postMeasState M (pauliCorrOp (k + 1) c))²` (Eq. (11) and general `N`). -/
theorem postMeasState_sq_trace {k : ℕ} (M : AdaptiveProjectiveMeas k) (c : Fin 3 → ℝ) :
    Matrix.trace (postMeasState M (pauliCorrOp (k + 1) c) *
        postMeasState M (pauliCorrOp (k + 1) c)) =
      (((1 + (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2, ∑ j : Fin 3,
          (c j) ^ 2 * (branchCoeff M s j) ^ 2) / 2 ^ (k + 1) : ℝ) : ℂ) := by
  let q : (Fin k → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    pauli 0 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ
  have hΦ : postMeasState M (pauliCorrOp (k + 1) c) =
      ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) • ∑ s : Fin k → Fin 2, tensorLast (projBranch M s) (q s) := by
    unfold postMeasState
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [extProjBranch_pauliCorrOp]
    ext x y
    simp only [tensorLast, Matrix.smul_apply, smul_eq_mul, q]
    ring
  have hq_sq : ∀ s : Fin k → Fin 2,
      Matrix.trace (q s * q s) =
        2 * (1 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) ^ 2) := by
    intro s
    simp only [q, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, pauli_mul_trace,
      ↓reduceIte, smul_eq_mul]
    have h0j : ∀ j : Fin 3, ((0 : Fin 4) = j.succ) ↔ False :=
      fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
    have hj0 : ∀ j : Fin 3, (j.succ = (0 : Fin 4)) ↔ False :=
      fun j => ⟨Fin.succ_ne_zero j, False.elim⟩
    simp only [h0j, hj0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have hdiag :
        (∑ l : Fin 3, ((c l * branchCoeff M s l : ℝ) : ℂ) *
            ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) *
              if j.succ = l.succ then (2 : ℂ) else 0) =
          2 * ∑ l : Fin 3, ((c l * branchCoeff M s l : ℝ) : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single l]
      · simp [pow_two]; ring
      · intro j _ hjl
        simp [Fin.succ_injective _ |>.ne hjl]
      · simp
    rw [hdiag]
    ring
  rw [hΦ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.sum_mul, Matrix.trace_sum]
  have hsum_sq :
      (∑ s : Fin k → Fin 2, Matrix.trace (tensorLast (projBranch M s) (q s) *
          ∑ s' : Fin k → Fin 2, tensorLast (projBranch M s') (q s'))) =
        ∑ s : Fin k → Fin 2, Matrix.trace (q s * q s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single s]
    · rw [tensorLast_mul, projBranch_mul]
      simp only [↓reduceIte, tensorLast_trace, projBranch_trace, one_mul]
    · intro s' _ hne
      rw [tensorLast_mul, projBranch_mul]
      simp only [Ne.symm hne, ↓reduceIte, tensorLast_trace, Matrix.trace_zero, zero_mul]
    · simp
  rw [hsum_sq]
  simp_rw [hq_sq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [smul_eq_mul]
  have h2k : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0))
  push_cast
  simp only [mul_pow]
  rw [pow_succ]
  field_simp

/-- Exact Hilbert–Schmidt squared distance `‖ρ - Φ_M(ρ)‖₂²` for any adaptive strategy `M`
on `k + 1` qubits (generalizing the display below Eq. (11) and p. 6 to arbitrary `N = k + 1`). -/
theorem hsNormSq_pauliCorrOp_postMeasState {k : ℕ} (M : AdaptiveProjectiveMeas k) (c : Fin 3 → ℝ) :
    hsNormSq (pauliCorrOp (k + 1) c - postMeasState M (pauliCorrOp (k + 1) c)) =
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 -
        (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2, ∑ j : Fin 3,
          (c j) ^ 2 * (branchCoeff M s j) ^ 2) / 2 ^ (k + 1) := by
  let ρ := pauliCorrOp (k + 1) c
  let Φ := postMeasState M ρ
  have hρH : ρᴴ = ρ := pauliCorrOp_conjTranspose (k + 1) c
  have hΦH : Φᴴ = Φ := by
    unfold Φ postMeasState
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρH]
    simp [extProjBranch, tensorLast_conjTranspose, projBranch_conjTranspose, Matrix.mul_assoc]
  have htr_cross : Matrix.trace (ρ * Φ) = Matrix.trace (Φ * Φ) := by
    have hpyth := hsNormSq_pythagoras_zeroDiscord M hρH (postMeasState_isZeroDiscordFor M c)
    -- Direct algebraic proof that Tr(ρ Φ) = Tr(Φ²)
    have hidem : ∀ s : Fin k → Fin 2, extProjBranch M s * extProjBranch M s = extProjBranch M s := by
      intro s; simp [extProjBranch, tensorLast_mul, projBranch_mul]
    have horth : ∀ s s' : Fin k → Fin 2, s ≠ s' → extProjBranch M s * extProjBranch M s' = 0 := by
      intro s s' hne
      simp only [extProjBranch, tensorLast_mul, projBranch_mul, hne, ↓reduceIte]
      ext x y; simp [tensorLast]
    unfold Φ postMeasState
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single s]
    · calc
        Matrix.trace (ρ * (extProjBranch M s * ρ * extProjBranch M s))
            = Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * ρ) := by
                rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((extProjBranch M s * extProjBranch M s) * ρ * extProjBranch M s * ρ) := by
                rw [hidem s]
        _ = Matrix.trace (extProjBranch M s * (extProjBranch M s * ρ * extProjBranch M s * ρ)) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((extProjBranch M s * ρ * extProjBranch M s * ρ) * extProjBranch M s) := by
                rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (extProjBranch M s * ρ * (extProjBranch M s * extProjBranch M s) * ρ * extProjBranch M s) := by
                rw [hidem s]
        _ = Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * (extProjBranch M s * ρ * extProjBranch M s)) := by
                simp only [Matrix.mul_assoc]
    · intro s' _ hne
      calc
        Matrix.trace (extProjBranch M s * ρ * extProjBranch M s * (extProjBranch M s' * ρ * extProjBranch M s'))
            = Matrix.trace (extProjBranch M s * ρ * (extProjBranch M s * extProjBranch M s') * ρ * extProjBranch M s') := by
                simp only [Matrix.mul_assoc]
        _ = 0 := by rw [horth s s' hne.symm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    · simp
  rw [hsNormSq_sub_hermitian hρH hΦH, htr_cross]
  have hsub : Matrix.trace (ρ * ρ) - 2 * Matrix.trace (Φ * Φ) + Matrix.trace (Φ * Φ) =
      Matrix.trace (ρ * ρ) - Matrix.trace (Φ * Φ) := by ring
  rw [hsub, pauliCorrOp_sq_trace (k + 1) (Nat.succ_pos k) c, postMeasState_sq_trace M c]
  rw [← Complex.ofReal_sub, Complex.ofReal_re]
  ring

/-- Key norm-contraction lemma: for every adaptive strategy `M` on `k ≥ 1` qubits and every
branch `s`, `∑_{j : Fin 3} (branchCoeff M s j)² ≤ 1`. -/
theorem branchCoeff_sq_sum_le_one : ∀ (k : ℕ), 1 ≤ k →
    ∀ (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2),
      ∑ j : Fin 3, (branchCoeff M s j) ^ 2 ≤ 1
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, M, s => by
    have hunit := M.unit 0 (outcomePrefix s 0)
    have hterm : ∀ j : Fin 3, (branchCoeff M s j) ^ 2 =
        (M.bloch 0 (outcomePrefix s 0) j) ^ 2 := by
      intro j
      unfold branchCoeff
      rw [Fin.prod_univ_one, mul_pow]
      have hsign : (if s 0 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      rw [hsign, one_mul]
    simp_rw [hterm]
    exact le_of_eq hunit
  | k + 2, _, M, s => by
    let M' : AdaptiveProjectiveMeas (k + 1) :=
      { bloch := fun i hist => M.bloch i.castSucc hist
        unit := fun i hist => M.unit i.castSucc hist }
    let s' : Fin (k + 1) → Fin 2 := fun i => s i.castSucc
    have ih := branchCoeff_sq_sum_le_one (k + 1) (Nat.succ_pos k) M' s'
    have hle1 : ∀ j : Fin 3, (branchCoeff M' s' j) ^ 2 ≤ 1 := fun j =>
      le_trans (Finset.single_le_sum (f := fun l : Fin 3 => (branchCoeff M' s' l) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ih
    have hsplit : ∀ j : Fin 3, (branchCoeff M s j) ^ 2 =
        (branchCoeff M' s' j) ^ 2 *
          (M.bloch (Fin.last (k + 1)) (outcomePrefix s (Fin.last (k + 1))) j) ^ 2 := by
      intro j
      unfold branchCoeff
      rw [Fin.prod_univ_castSucc, mul_pow, mul_pow]
      have hsign : (if s (Fin.last (k + 1)) = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      rw [hsign, one_mul]
      rfl
    simp_rw [hsplit]
    calc
      ∑ j : Fin 3, (branchCoeff M' s' j) ^ 2 *
          (M.bloch (Fin.last (k + 1)) (outcomePrefix s (Fin.last (k + 1))) j) ^ 2
          ≤ ∑ j : Fin 3, 1 *
              (M.bloch (Fin.last (k + 1)) (outcomePrefix s (Fin.last (k + 1))) j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hle1 j) (sq_nonneg _)
      _ = 1 := by
            simp only [one_mul]
            exact M.unit (Fin.last (k + 1)) (outcomePrefix s (Fin.last (k + 1)))

/-- Key upper bound generalizing Eq. (13) to arbitrary `k ≥ 1` (i.e. `N = k + 1 ≥ 2`):
`2⁻ᵏ ∑_s ∑_j c_j² w(s, j)² ≤ max{|c₁|, |c₂|, |c₃|}²`. -/
theorem branch_weighted_sum_le_max_sq {k : ℕ} (hk : 1 ≤ k)
    (M : AdaptiveProjectiveMeas k) (c : Fin 3 → ℝ) :
    (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2, ∑ j : Fin 3,
        (c j) ^ 2 * (branchCoeff M s j) ^ 2 ≤
      (max |c 0| (max |c 1| |c 2|)) ^ 2 := by
  set cmax := max |c 0| (max |c 1| |c 2|)
  have hcmax_nonneg : 0 ≤ cmax := le_trans (abs_nonneg _) (le_max_left _ _)
  have hc_le : ∀ j : Fin 3, (c j) ^ 2 ≤ cmax ^ 2 := by
    intro j
    have habs : |c j| ≤ cmax := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [← sq_abs (c j)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hbranch : ∀ s : Fin k → Fin 2,
      ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2 ≤ cmax ^ 2 := by
    intro s
    calc
      ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2
          ≤ ∑ j : Fin 3, cmax ^ 2 * (branchCoeff M s j) ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc_le j) (sq_nonneg _)
      _ = cmax ^ 2 * ∑ j : Fin 3, (branchCoeff M s j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ cmax ^ 2 * 1 := mul_le_mul_of_nonneg_left (branchCoeff_sq_sum_le_one k hk M s) (sq_nonneg _)
      _ = cmax ^ 2 := mul_one _
  have hsum : (∑ s : Fin k → Fin 2, ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2) ≤
      (2 ^ k : ℝ) * cmax ^ 2 := by
    calc
      ∑ s : Fin k → Fin 2, ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2
          ≤ ∑ _s : Fin k → Fin 2, cmax ^ 2 := Finset.sum_le_sum fun s _ => hbranch s
      _ = (2 ^ k : ℝ) * cmax ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
  have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2, ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2
        ≤ (2 ^ k : ℝ)⁻¹ * ((2 ^ k : ℝ) * cmax ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h2k_pos.le)
    _ = cmax ^ 2 := by field_simp [h2k_pos.ne']

/-- Non-adaptive axis-aligned measurement along coordinate axis `j₀ : Fin 3` on all `k` qubits. -/
def axisMeas (k : ℕ) (j₀ : Fin 3) : AdaptiveProjectiveMeas k where
  bloch _ _ j := if j = j₀ then 1 else 0
  unit _ _ := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; simp [hne]
    · simp

/-- Axis-aligned SU(2) witnesses from p. 4 achieve the three standard coordinate axes. -/
theorem su2_axis_witnesses :
    su2Bloch ((Real.sqrt 2)⁻¹) 0 (-(Real.sqrt 2)⁻¹) 0 = (fun j => if j = 0 then 1 else 0) ∧
      su2Bloch ((Real.sqrt 2)⁻¹) ((Real.sqrt 2)⁻¹) 0 0 = (fun j => if j = 1 then 1 else 0) ∧
      su2Bloch 1 0 0 0 = (fun j => if j = 2 then 1 else 0) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · funext j; fin_cases j <;> simp [su2Bloch]; nlinarith [hsq]
  · funext j; fin_cases j <;> simp [su2Bloch]; nlinarith [hsq]
  · funext j; fin_cases j <;> simp [su2Bloch]

/-- Exact Hilbert–Schmidt distance achieved by `axisMeas k j₀` for `k ≥ 1`. -/
theorem hsNormSq_axisMeas (k : ℕ) (hk : 1 ≤ k) (j₀ : Fin 3) (c : Fin 3 → ℝ) :
    hsNormSq (pauliCorrOp (k + 1) c - postMeasState (axisMeas k j₀) (pauliCorrOp (k + 1) c)) =
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - (c j₀) ^ 2) / 2 ^ (k + 1) := by
  rw [hsNormSq_pauliCorrOp_postMeasState]
  have hbc : ∀ (s : Fin k → Fin 2) (j : Fin 3),
      (branchCoeff (axisMeas k j₀) s j) ^ 2 = if j = j₀ then 1 else 0 := by
    intro s j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, branchCoeff, axisMeas, mul_one]
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]
      have h0 : branchCoeff (axisMeas k j₀) s j = 0 := by
        unfold branchCoeff axisMeas
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) ?_
        dsimp only
        simp only [hj, ↓reduceIte, mul_zero]
      rw [h0, zero_pow two_ne_zero]
  simp_rw [hbc]
  have hinner :
      ∑ j : Fin 3, (c j) ^ 2 * (if j = j₀ then (1 : ℝ) else 0) = (c j₀) ^ 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; simp [hne]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp

/-- Theorem 1 of Zhu–Hu–Li–Wang–Fei (Eq. (17)): for every `N = k + 1 ≥ 2`, the multipartite
geometric discord of the Pauli-correlation state `ρ = 2⁻ᴺ (I + ∑ c_j σ_j^{⊗N})` equals
`2⁻ᴺ (c₁² + c₂² + c₃² - max{|c₁|, |c₂|, |c₃|}²)`. -/
theorem theorem1_multipartiteGeometricDiscord (k : ℕ) (hk : 1 ≤ k) (c : Fin 3 → ℝ) :
    multipartiteGeometricDiscord k (pauliCorrOp (k + 1) c) =
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - (max |c 0| (max |c 1| |c 2|)) ^ 2) / 2 ^ (k + 1) := by
  set cmax := max |c 0| (max |c 1| |c 2|)
  set target := (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - cmax ^ 2) / 2 ^ (k + 1)
  have hlower : ∀ d ∈ { d : ℝ | ∃ χ, IsZeroDiscord k χ ∧ d = hsNormSq (pauliCorrOp (k + 1) c - χ) },
      target ≤ d := by
    rintro d ⟨χ, ⟨M, hχM⟩, rfl⟩
    rw [hsNormSq_pythagoras_zeroDiscord M (pauliCorrOp_conjTranspose (k + 1) c) hχM]
    have h1 : target ≤ hsNormSq (pauliCorrOp (k + 1) c - postMeasState M (pauliCorrOp (k + 1) c)) := by
      rw [hsNormSq_pauliCorrOp_postMeasState]
      have hbd := branch_weighted_sum_le_max_sq hk M c
      have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    linarith [hsNormSq_nonneg (postMeasState M (pauliCorrOp (k + 1) c) - χ)]
  have hex_max : ∃ j₀ : Fin 3, (c j₀) ^ 2 = cmax ^ 2 := by
    by_cases h0 : |c 0| ≥ max |c 1| |c 2|
    · refine ⟨0, ?_⟩
      have : cmax = |c 0| := max_eq_left h0
      rw [this, sq_abs]
    · push Not at h0
      have hmax : cmax = max |c 1| |c 2| := max_eq_right h0.le
      by_cases h1 : |c 1| ≥ |c 2|
      · refine ⟨1, ?_⟩
        rw [hmax, max_eq_left h1, sq_abs]
      · push Not at h1
        refine ⟨2, ?_⟩
        rw [hmax, max_eq_right h1.le, sq_abs]
  obtain ⟨j₀, hj₀⟩ := hex_max
  have hmem : target ∈ { d : ℝ | ∃ χ, IsZeroDiscord k χ ∧ d = hsNormSq (pauliCorrOp (k + 1) c - χ) } := by
    refine ⟨postMeasState (axisMeas k j₀) (pauliCorrOp (k + 1) c),
      ⟨axisMeas k j₀, postMeasState_isZeroDiscordFor (axisMeas k j₀) c⟩, ?_⟩
    rw [hsNormSq_axisMeas k hk j₀ c, hj₀]
  exact le_antisymm (csInf_le ⟨target, hlower⟩ hmem) (le_csInf ⟨target, hmem⟩ hlower)

/-- Explicit `N = 2` Bell-diagonal case (Eq. (5)). -/
theorem geometricDiscord_two_qubit (c₁ c₂ c₃ : ℝ) :
    multipartiteGeometricDiscord 1 (pauliCorrOp 2 ![c₁, c₂, c₃]) =
      (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - (max |c₁| (max |c₂| |c₃|)) ^ 2) / 4 := by
  rw [theorem1_multipartiteGeometricDiscord 1 le_rfl ![c₁, c₂, c₃]]
  norm_num

/-- Explicit `N = 3` three-qubit case (Eq. (14)). -/
theorem geometricDiscord_three_qubit (c₁ c₂ c₃ : ℝ) :
    multipartiteGeometricDiscord 2 (pauliCorrOp 3 ![c₁, c₂, c₃]) =
      (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - (max |c₁| (max |c₂| |c₃|)) ^ 2) / 8 := by
  rw [theorem1_multipartiteGeometricDiscord 2 (by omega) ![c₁, c₂, c₃]]
  norm_num

/-- Explicit `N = 4` four-qubit case (Eq. (16)). -/
theorem geometricDiscord_four_qubit (c₁ c₂ c₃ : ℝ) :
    multipartiteGeometricDiscord 3 (pauliCorrOp 4 ![c₁, c₂, c₃]) =
      (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - (max |c₁| (max |c₂| |c₃|)) ^ 2) / 16 := by
  rw [theorem1_multipartiteGeometricDiscord 3 (by omega) ![c₁, c₂, c₃]]
  norm_num

/-! ## Section 4: Single-qubit phase-flip channel (Sec. III, Eqs. (18)–(20)) -/

/-- Single-qubit phase-flip Kraus operator `K₀(γ) = diag(1, γ)`. -/
def phaseFlipK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, (γ : ℂ)]]

/-- Single-qubit phase-flip Kraus operator `K₁(γ) = diag(0, √(1 - γ²))`. -/
def phaseFlipK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, 0], ![0, (Real.sqrt (1 - γ ^ 2) : ℂ)]]

/-- `N`-qubit Kraus operator acting as `K` on qubit `0` and identity on qubits `1, ..., N - 1`. -/
def firstQubitOp (N : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kronN N (fun k => if k.val = 0 then K else pauli 0)

/-- Single-qubit phase-flip channel `ε(ρ) = Γ₀ ρ Γ₀† + Γ₁ ρ Γ₁†` acting on qubit `0` of `N` qubits. -/
def phaseFlipChannel (N : ℕ) (γ : ℝ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  firstQubitOp N (phaseFlipK0 γ) * ρ * (firstQubitOp N (phaseFlipK0 γ))ᴴ +
    firstQubitOp N (phaseFlipK1 γ) * ρ * (firstQubitOp N (phaseFlipK1 γ))ᴴ

/-- Single-qubit phase-flip Kraus completeness `K₀† K₀ + K₁† K₁ = I` for `|γ| ≤ 1`. -/
theorem phaseFlip_single_kraus_complete {γ : ℝ} (hγ : γ ^ 2 ≤ 1) :
    (phaseFlipK0 γ)ᴴ * phaseFlipK0 γ + (phaseFlipK1 γ)ᴴ * phaseFlipK1 γ = 1 := by
  have hsq : ((Real.sqrt (1 - γ ^ 2) : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ)) = ((1 - γ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseFlipK0, phaseFlipK1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [hsq]
  push_cast
  ring

/-- `N`-qubit phase-flip Kraus completeness `Γ₀† Γ₀ + Γ₁† Γ₁ = I` for `N ≥ 1` and `γ² ≤ 1`. -/
theorem phaseFlipChannel_kraus_complete (N : ℕ) (hN : 1 ≤ N) {γ : ℝ} (hγ : γ ^ 2 ≤ 1) :
    (firstQubitOp N (phaseFlipK0 γ))ᴴ * firstQubitOp N (phaseFlipK0 γ) +
      (firstQubitOp N (phaseFlipK1 γ))ᴴ * firstQubitOp N (phaseFlipK1 γ) = 1 := by
  have h0 : (firstQubitOp N (phaseFlipK0 γ))ᴴ * firstQubitOp N (phaseFlipK0 γ) =
      firstQubitOp N ((phaseFlipK0 γ)ᴴ * phaseFlipK0 γ) := by
    unfold firstQubitOp
    rw [kronN_conjTranspose, kronN_mul]
    congr 1
    funext k
    by_cases hk : k.val = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, pauli_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (firstQubitOp N (phaseFlipK1 γ))ᴴ * firstQubitOp N (phaseFlipK1 γ) =
      firstQubitOp N ((phaseFlipK1 γ)ᴴ * phaseFlipK1 γ) := by
    unfold firstQubitOp
    rw [kronN_conjTranspose, kronN_mul]
    congr 1
    funext k
    by_cases hk : k.val = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, pauli_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0, h1, ← kronN_pauli_zero N]
  ext x y
  simp only [Matrix.add_apply, firstQubitOp, kronN]
  let k0 : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
  have herase : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      (∏ k ∈ Finset.univ.erase k0, (if k.val = 0 then M else pauli 0) (x k) (y k)) =
        ∏ k ∈ Finset.univ.erase k0, pauli 0 (x k) (y k) := by
    intro M
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
    simp [hne]
  rw [herase, herase, ← add_mul]
  congr 1
  simp only [k0, ↓reduceIte]
  have hc := congrFun (congrFun (phaseFlip_single_kraus_complete hγ) (x k0)) (y k0)
  have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
  rw [hp0]
  simpa using hc

/-- Single-qubit phase-flip action on the four Pauli matrices:
`I ↦ I`, `σ₁ ↦ γ σ₁`, `σ₂ ↦ γ σ₂`, `σ₃ ↦ σ₃`. -/
theorem phaseFlip_single_pauli {γ : ℝ} (hγ : γ ^ 2 ≤ 1) (a : Fin 4) :
    phaseFlipK0 γ * pauli a * (phaseFlipK0 γ)ᴴ +
      phaseFlipK1 γ * pauli a * (phaseFlipK1 γ)ᴴ =
      (if a = 1 ∨ a = 2 then (γ : ℂ) else 1) • pauli a := by
  have hsq : Real.sqrt (1 - γ ^ 2) * Real.sqrt (1 - γ ^ 2) = 1 - γ ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [phaseFlipK0, phaseFlipK1, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith [hsq]

/-- Exact action of the single-qubit phase-flip channel on any `N`-qubit Pauli-correlation state
(`N ≥ 1`, `γ² ≤ 1`): `(c₁, c₂, c₃) ↦ (γ c₁, γ c₂, c₃)`. -/
theorem phaseFlipChannel_pauliCorrOp (N : ℕ) (hN : 1 ≤ N) {γ : ℝ} (hγ : γ ^ 2 ≤ 1)
    (c₁ c₂ c₃ : ℝ) :
    phaseFlipChannel N γ (pauliCorrOp N ![c₁, c₂, c₃]) =
      pauliCorrOp N ![γ * c₁, γ * c₂, c₃] := by
  have hpauli_act : ∀ a : Fin 4,
      phaseFlipChannel N γ (pauliTensor N (fun _ => a)) =
        (if a = 1 ∨ a = 2 then (γ : ℂ) else 1) • pauliTensor N (fun _ => a) := by
    intro a
    unfold phaseFlipChannel firstQubitOp pauliTensor
    rw [kronN_conjTranspose, kronN_conjTranspose, kronN_mul, kronN_mul, kronN_mul, kronN_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronN]
    let k0 : Fin N := ⟨0, hN⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
    have herase : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
        (∏ k ∈ Finset.univ.erase k0,
            ((if k.val = 0 then K else pauli 0) * pauli a *
              (if k.val = 0 then K else pauli 0)ᴴ) (x k) (y k)) =
          ∏ k ∈ Finset.univ.erase k0, pauli a (x k) (y k) := by
      intro K
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
      simp [hne, hp0]
    rw [herase, herase, ← add_mul, ← mul_assoc]
    congr 1
    simp only [k0, ↓reduceIte]
    have hact := congrFun (congrFun (phaseFlip_single_pauli hγ a) (x k0)) (y k0)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hact
  have hlin : ∀ (α : ℂ) (X Y : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
      phaseFlipChannel N γ (α • (X + Y)) =
        α • (phaseFlipChannel N γ X + phaseFlipChannel N γ Y) := by
    intro α X Y
    unfold phaseFlipChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  have hlin_sum : ∀ (f : Fin 3 → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
      phaseFlipChannel N γ (∑ j : Fin 3, f j) = ∑ j : Fin 3, phaseFlipChannel N γ (f j) := by
    intro f
    unfold phaseFlipChannel
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib]
  have hlin_smul : ∀ (α : ℂ) (X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
      phaseFlipChannel N γ (α • X) = α • phaseFlipChannel N γ X := by
    intro α X
    unfold phaseFlipChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  unfold pauliCorrOp
  rw [hlin, hlin_sum]
  have h0 : phaseFlipChannel N γ (pauliTensor N 0) = pauliTensor N 0 := by
    change phaseFlipChannel N γ (pauliTensor N (fun _ => 0)) = pauliTensor N (fun _ => 0)
    simpa using hpauli_act 0
  rw [h0]
  congr 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hlin_smul]
  have h1 : phaseFlipChannel N γ (pauliTensor N (fun _ => (1 : Fin 4))) =
      (γ : ℂ) • pauliTensor N (fun _ => (1 : Fin 4)) := by simpa using hpauli_act 1
  have h2 : phaseFlipChannel N γ (pauliTensor N (fun _ => (2 : Fin 4))) =
      (γ : ℂ) • pauliTensor N (fun _ => (2 : Fin 4)) := by simpa using hpauli_act 2
  have h3 : phaseFlipChannel N γ (pauliTensor N (fun _ => (3 : Fin 4))) =
      pauliTensor N (fun _ => (3 : Fin 4)) := by simpa using hpauli_act 3
  change (c₁ : ℂ) • phaseFlipChannel N γ (pauliTensor N (fun _ => 1)) +
      (c₂ : ℂ) • phaseFlipChannel N γ (pauliTensor N (fun _ => 2)) +
      (c₃ : ℂ) • phaseFlipChannel N γ (pauliTensor N (fun _ => 3)) =
    ((γ * c₁ : ℝ) : ℂ) • pauliTensor N (fun _ => 1) +
      ((γ * c₂ : ℝ) : ℂ) • pauliTensor N (fun _ => 2) +
      (c₃ : ℂ) • pauliTensor N (fun _ => 3)
  rw [h1, h2, h3, smul_smul, smul_smul]
  simp only [Complex.ofReal_mul, mul_comm]

/-- Exact evolved multipartite geometric discord under single-qubit phase-flip noise for all
`N = k + 1 ≥ 2` and `γ² ≤ 1` (generalizing Eqs. (18), (19), (20)). -/
theorem geometricDiscord_phaseFlip (k : ℕ) (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ^ 2 ≤ 1)
    (c₁ c₂ c₃ : ℝ) :
    multipartiteGeometricDiscord k
        (phaseFlipChannel (k + 1) γ (pauliCorrOp (k + 1) ![c₁, c₂, c₃])) =
      displayedEvolvedDiscord (k + 1) c₁ c₂ c₃ γ := by
  rw [phaseFlipChannel_pauliCorrOp (k + 1) (Nat.succ_pos k) hγ,
    theorem1_multipartiteGeometricDiscord k hk ![γ * c₁, γ * c₂, c₃]]
  simp only [displayedEvolvedDiscord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hmax : (max |γ * c₁| (max |γ * c₂| |c₃|)) ^ 2 =
      max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2) := by
    have hsq_max : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (max a b) ^ 2 = max (a ^ 2) (b ^ 2) := by
      intro a b ha hb
      by_cases hab : a ≤ b
      · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ ha hab 2)]
      · push Not at hab
        rw [max_eq_left hab.le, max_eq_left (pow_le_pow_left₀ hb hab.le 2)]
    rw [hsq_max _ _ (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _)),
      hsq_max _ _ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, sq_abs]
    rw [max_comm ((γ * c₁) ^ 2), max_assoc, max_comm (c₃ ^ 2), ← max_assoc, max_comm ((γ * c₂) ^ 2)]
  rw [hmax]
  ring

/-- Explicit evolved geometric discord formulas for `N = 2` (Eq. (18)), `N = 3` (Eq. (19)),
and `N = 4` (Eq. (20)). -/
theorem geometricDiscord_phaseFlip_eq18_eq19_eq20 {γ : ℝ} (hγ : γ ^ 2 ≤ 1) (c₁ c₂ c₃ : ℝ) :
    multipartiteGeometricDiscord 1 (phaseFlipChannel 2 γ (pauliCorrOp 2 ![c₁, c₂, c₃])) =
        (γ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 -
          max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2)) / 4 ∧
      multipartiteGeometricDiscord 2 (phaseFlipChannel 3 γ (pauliCorrOp 3 ![c₁, c₂, c₃])) =
        (γ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 -
          max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2)) / 8 ∧
      multipartiteGeometricDiscord 3 (phaseFlipChannel 4 γ (pauliCorrOp 4 ![c₁, c₂, c₃])) =
        (γ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 -
          max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2)) / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [geometricDiscord_phaseFlip 1 le_rfl hγ c₁ c₂ c₃]; unfold displayedEvolvedDiscord; norm_num
  · rw [geometricDiscord_phaseFlip 2 (by omega) hγ c₁ c₂ c₃]; unfold displayedEvolvedDiscord; norm_num
  · rw [geometricDiscord_phaseFlip 3 (by omega) hγ c₁ c₂ c₃]; unfold displayedEvolvedDiscord; norm_num

/-! ## Section 5: Exact sudden-change dynamics, erratum `e002`, and repaired switching time -/

/-- The source's printed phase-noise parameter `γ(t) = exp(-τ t / 2)` (Sec. III, p. 7). -/
def printedPhaseParameter (τ t : ℝ) : ℝ := Real.exp (-(τ * t) / 2)

/-- The source's printed sudden-change time `t₀ = -(2 / τ) ln(max{|c₁|, |c₂|} / |c₃|)`
(Sec. III, pp. 7–8). Because it carries both a leading minus sign and the inverted ratio
`max / |c₃| > 1`, it is strictly negative throughout the genuine switching regime. -/
def printedSuddenChangeTime (τ c₁ c₂ c₃ : ℝ) : ℝ :=
  -(2 / τ) * Real.log (max |c₁| |c₂| / |c₃|)

/-- The repaired positive switching time `t₀* = (2 / τ) ln(max{|c₁|, |c₂|} / |c₃|)` for
`γ(t) = exp(-τ t / 2)`. -/
def repairedSuddenChangeTime (τ c₁ c₂ c₃ : ℝ) : ℝ :=
  (2 / τ) * Real.log (max |c₁| |c₂| / |c₃|)

/-- Confirmed erratum `e002`: on pp. 7–8, the printed formula
`t₀ = -(2 / τ) ln(max{|c₁|, |c₂|} / |c₃|)` is strictly negative whenever `τ > 0` and
`0 < |c₃| < max{|c₁|, |c₂|}`, in particular on the paper's Fig. 2(a1)/(b) benchmark
`c₁ = 4/5, c₂ = 2/5, c₃ = 1/2`. -/
theorem erratum_printedSuddenChangeTime_neg {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|) (hstrict : |c₃| < max |c₁| |c₂|) :
    printedSuddenChangeTime τ c₁ c₂ c₃ < 0 := by
  have hgt : 1 < max |c₁| |c₂| / |c₃| := (one_lt_div hc₃).mpr hstrict
  have hlog : 0 < Real.log (max |c₁| |c₂| / |c₃|) := Real.log_pos hgt
  unfold printedSuddenChangeTime
  have hneg : -(2 / τ) < 0 := by
    have : 0 < 2 / τ := div_pos (by norm_num) hτ
    linarith
  exact mul_neg_of_neg_of_pos hneg hlog

/-- Explicit Fig. 2(a1)/(b) witness (`c₁ = 4/5, c₂ = 2/5, c₃ = 1/2`, `τ = 1`) for erratum `e002`:
the printed formula gives `-2 ln(8/5) < 0`, whereas the repaired switching time is `+2 ln(8/5) > 0`. -/
theorem erratum_printedSuddenChangeTime_fig2_witness :
    printedSuddenChangeTime 1 (4 / 5) (2 / 5) (1 / 2) < 0 ∧
      0 < repairedSuddenChangeTime 1 (4 / 5) (2 / 5) (1 / 2) := by
  have hc₃ : (0 : ℝ) < |(1 / 2 : ℝ)| := by norm_num
  have hstrict : |(1 / 2 : ℝ)| < max |(4 / 5 : ℝ)| |(2 / 5 : ℝ)| := by norm_num
  refine ⟨erratum_printedSuddenChangeTime_neg one_pos hc₃ hstrict, ?_⟩
  unfold repairedSuddenChangeTime
  have hgt : (1 : ℝ) < max |(4 / 5 : ℝ)| |(2 / 5 : ℝ)| / |(1 / 2 : ℝ)| := (one_lt_div hc₃).mpr hstrict
  have hlog : 0 < Real.log (max |(4 / 5 : ℝ)| |(2 / 5 : ℝ)| / |(1 / 2 : ℝ)|) := Real.log_pos hgt
  linarith

/-- At the repaired positive switching time `t₀* = (2 / τ) ln(max{|c₁|, |c₂|} / |c₃|)`,
the source's phase parameter `γ(t) = exp(-τ t / 2)` equals `|c₃| / max{|c₁|, |c₂|}`. -/
theorem printedPhaseParameter_at_repairedTime {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|) (hstrict : |c₃| < max |c₁| |c₂|) :
    0 < repairedSuddenChangeTime τ c₁ c₂ c₃ ∧
      printedPhaseParameter τ (repairedSuddenChangeTime τ c₁ c₂ c₃) =
        |c₃| / max |c₁| |c₂| := by
  have hm : 0 < max |c₁| |c₂| := lt_trans hc₃ hstrict
  have hgt : 1 < max |c₁| |c₂| / |c₃| := (one_lt_div hc₃).mpr hstrict
  have hlog : 0 < Real.log (max |c₁| |c₂| / |c₃|) := Real.log_pos hgt
  refine ⟨mul_pos (div_pos (by norm_num) hτ) hlog, ?_⟩
  unfold printedPhaseParameter repairedSuddenChangeTime
  have hexp : -(τ * (2 / τ * Real.log (max |c₁| |c₂| / |c₃|))) / 2 =
      -Real.log (max |c₁| |c₂| / |c₃|) := by
    field_simp [hτ.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos hm hc₃), inv_div]

/-- Regime 1 (`|c₃| ≥ max{|c₁|, |c₂|}`): for every `t ≥ 0` and `τ > 0`, the evolved geometric
discord equals `exp(-τ t) (c₁² + c₂²) / 2^N` and is monotonically nonincreasing in `t`. -/
theorem dynamics_third_dominant (k : ℕ) (hk : 1 ≤ k) {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hdom : max |c₁| |c₂| ≤ |c₃|) :
    (∀ t : ℝ, 0 ≤ t →
      multipartiteGeometricDiscord k
          (phaseFlipChannel (k + 1) (printedPhaseParameter τ t)
            (pauliCorrOp (k + 1) ![c₁, c₂, c₃])) =
        Real.exp (-(τ * t)) * (c₁ ^ 2 + c₂ ^ 2) / 2 ^ (k + 1)) ∧
    AntitoneOn
      (fun t => displayedEvolvedDiscord (k + 1) c₁ c₂ c₃ (printedPhaseParameter τ t))
      (Set.Ici 0) := by
  have hform : ∀ t : ℝ, 0 ≤ t →
      displayedEvolvedDiscord (k + 1) c₁ c₂ c₃ (printedPhaseParameter τ t) =
        Real.exp (-(τ * t)) * (c₁ ^ 2 + c₂ ^ 2) / 2 ^ (k + 1) := by
    intro t ht
    have hγ_le : printedPhaseParameter τ t ≤ 1 := by
      unfold printedPhaseParameter
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hγ_nn : 0 ≤ printedPhaseParameter τ t := (Real.exp_pos _).le
    have hγ_sq : printedPhaseParameter τ t ^ 2 = Real.exp (-(τ * t)) := by
      unfold printedPhaseParameter
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have hmax : max (max ((printedPhaseParameter τ t * c₁) ^ 2)
        ((printedPhaseParameter τ t * c₂) ^ 2)) (c₃ ^ 2) = c₃ ^ 2 := by
      apply max_eq_right
      apply max_le
      · rw [← sq_abs (printedPhaseParameter τ t * c₁), ← sq_abs c₃, abs_mul, abs_of_nonneg hγ_nn]
        refine pow_le_pow_left₀ (mul_nonneg hγ_nn (abs_nonneg _)) ?_ 2
        calc printedPhaseParameter τ t * |c₁| ≤ 1 * |c₁| :=
              mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)
          _ = |c₁| := one_mul _
          _ ≤ max |c₁| |c₂| := le_max_left _ _
          _ ≤ |c₃| := hdom
      · rw [← sq_abs (printedPhaseParameter τ t * c₂), ← sq_abs c₃, abs_mul, abs_of_nonneg hγ_nn]
        refine pow_le_pow_left₀ (mul_nonneg hγ_nn (abs_nonneg _)) ?_ 2
        calc printedPhaseParameter τ t * |c₂| ≤ 1 * |c₂| :=
              mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)
          _ = |c₂| := one_mul _
          _ ≤ max |c₁| |c₂| := le_max_right _ _
          _ ≤ |c₃| := hdom
    rw [displayedEvolvedDiscord_of_third_dominant _ _ _ _ _ hmax, hγ_sq]
  refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ hle => ?_⟩
  · have hγ_sq_le : printedPhaseParameter τ t ^ 2 ≤ 1 := by
      have hle1 : printedPhaseParameter τ t ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn : 0 ≤ printedPhaseParameter τ t := (Real.exp_pos _).le
      nlinarith
    rw [geometricDiscord_phaseFlip k hk hγ_sq_le, hform t ht]
  · dsimp only
    rw [hform t₁ ht₁, hform t₂ ht₂]
    have hexp : Real.exp (-(τ * t₂)) ≤ Real.exp (-(τ * t₁)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hnn : 0 ≤ c₁ ^ 2 + c₂ ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hnn) h2

/-- Regime 2 (`0 < |c₃| < max{|c₁|, |c₂|}`): exact two-branch dynamics before and after the
repaired positive switching time `t₀* = (2 / τ) ln(max{|c₁|, |c₂|} / |c₃|)`, identical across
all `N = k + 1 ≥ 2`. -/
theorem dynamics_sudden_change_piecewise (k : ℕ) (hk : 1 ≤ k) {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|) (hstrict : |c₃| < max |c₁| |c₂|) :
    let t₀ := repairedSuddenChangeTime τ c₁ c₂ c₃
    (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      multipartiteGeometricDiscord k
          (phaseFlipChannel (k + 1) (printedPhaseParameter τ t)
            (pauliCorrOp (k + 1) ![c₁, c₂, c₃])) =
        (Real.exp (-(τ * t)) * min (c₁ ^ 2) (c₂ ^ 2) + c₃ ^ 2) / 2 ^ (k + 1)) ∧
    (∀ t : ℝ, t₀ ≤ t →
      multipartiteGeometricDiscord k
          (phaseFlipChannel (k + 1) (printedPhaseParameter τ t)
            (pauliCorrOp (k + 1) ![c₁, c₂, c₃])) =
        Real.exp (-(τ * t)) * (c₁ ^ 2 + c₂ ^ 2) / 2 ^ (k + 1)) := by
  dsimp only
  set t₀ := repairedSuddenChangeTime τ c₁ c₂ c₃
  obtain ⟨ht₀_pos, hγ_t₀⟩ := printedPhaseParameter_at_repairedTime hτ hc₃ hstrict
  have hm_pos : 0 < max |c₁| |c₂| := lt_trans hc₃ hstrict
  have hmax_sq : max (c₁ ^ 2) (c₂ ^ 2) = (max |c₁| |c₂|) ^ 2 := by
    by_cases h12 : |c₁| ≤ |c₂|
    · rw [max_eq_right h12, sq_abs, max_eq_right]
      rw [← sq_abs c₁, ← sq_abs c₂]
      exact pow_le_pow_left₀ (abs_nonneg _) h12 2
    · push Not at h12
      rw [max_eq_left h12.le, sq_abs, max_eq_left]
      rw [← sq_abs c₁, ← sq_abs c₂]
      exact pow_le_pow_left₀ (abs_nonneg _) h12.le 2
  have hadd_min_max : min (c₁ ^ 2) (c₂ ^ 2) + max (c₁ ^ 2) (c₂ ^ 2) = c₁ ^ 2 + c₂ ^ 2 :=
    min_add_max (c₁ ^ 2) (c₂ ^ 2)
  have hγ_sq_eq : ∀ t : ℝ, printedPhaseParameter τ t ^ 2 = Real.exp (-(τ * t)) := by
    intro t
    unfold printedPhaseParameter
    rw [sq, ← Real.exp_add]
    congr 1; ring
  constructor
  · intro t ht0 htle
    have hγ_le1 : printedPhaseParameter τ t ^ 2 ≤ 1 := by
      rw [hγ_sq_eq]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [geometricDiscord_phaseFlip k hk hγ_le1]
    have hγ_ge : |c₃| / max |c₁| |c₂| ≤ printedPhaseParameter τ t := by
      rw [← hγ_t₀]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hγ_nn : 0 ≤ printedPhaseParameter τ t := (Real.exp_pos _).le
    have hdom : c₃ ^ 2 ≤ max ((printedPhaseParameter τ t * c₁) ^ 2) ((printedPhaseParameter τ t * c₂) ^ 2) := by
      have hfactor : max ((printedPhaseParameter τ t * c₁) ^ 2) ((printedPhaseParameter τ t * c₂) ^ 2) =
          printedPhaseParameter τ t ^ 2 * max (c₁ ^ 2) (c₂ ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_max_of_nonneg _ _ (sq_nonneg _)]
      rw [hfactor, hmax_sq, ← mul_pow, ← sq_abs c₃]
      have hprod : |c₃| ≤ printedPhaseParameter τ t * max |c₁| |c₂| :=
        (div_le_iff₀ hm_pos).mp hγ_ge
      exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
    unfold displayedEvolvedDiscord
    rw [max_eq_left hdom, mul_pow, mul_pow, ← mul_max_of_nonneg _ _ (sq_nonneg _), hγ_sq_eq]
    have hsub : Real.exp (-(τ * t)) * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 -
        Real.exp (-(τ * t)) * max (c₁ ^ 2) (c₂ ^ 2) =
        Real.exp (-(τ * t)) * min (c₁ ^ 2) (c₂ ^ 2) + c₃ ^ 2 := by
      rw [← hadd_min_max]; ring
    rw [hsub]
  · intro t hge
    have ht0 : 0 ≤ t := le_trans ht₀_pos.le hge
    have hγ_le1 : printedPhaseParameter τ t ^ 2 ≤ 1 := by
      rw [hγ_sq_eq]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [geometricDiscord_phaseFlip k hk hγ_le1]
    have hγ_le : printedPhaseParameter τ t ≤ |c₃| / max |c₁| |c₂| := by
      rw [← hγ_t₀]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hγ_nn : 0 ≤ printedPhaseParameter τ t := (Real.exp_pos _).le
    have hdom : max ((printedPhaseParameter τ t * c₁) ^ 2) ((printedPhaseParameter τ t * c₂) ^ 2) ≤ c₃ ^ 2 := by
      have hfactor : max ((printedPhaseParameter τ t * c₁) ^ 2) ((printedPhaseParameter τ t * c₂) ^ 2) =
          printedPhaseParameter τ t ^ 2 * max (c₁ ^ 2) (c₂ ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_max_of_nonneg _ _ (sq_nonneg _)]
      rw [hfactor, hmax_sq, ← mul_pow, ← sq_abs c₃]
      have hprod : printedPhaseParameter τ t * max |c₁| |c₂| ≤ |c₃| :=
        (le_div_iff₀ hm_pos).mp hγ_le
      exact pow_le_pow_left₀ (mul_nonneg hγ_nn hm_pos.le) hprod 2
    rw [displayedEvolvedDiscord_of_third_dominant _ _ _ _ _ (max_eq_right hdom), hγ_sq_eq]

/-- Continuity and strict slope discontinuity (sudden change) at `t₀*`: the left and right
branch formulas agree at `t₀*`, while the right-branch slope is strictly more negative than the
left-branch slope by `-τ c₃² / 2^N < 0`. -/
theorem dynamics_sudden_change_kink (k : ℕ) {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|) (hstrict : |c₃| < max |c₁| |c₂|) :
    let t₀ := repairedSuddenChangeTime τ c₁ c₂ c₃
    (Real.exp (-(τ * t₀)) * min (c₁ ^ 2) (c₂ ^ 2) + c₃ ^ 2) / 2 ^ (k + 1) =
        Real.exp (-(τ * t₀)) * (c₁ ^ 2 + c₂ ^ 2) / 2 ^ (k + 1) ∧
      (-(τ * Real.exp (-(τ * t₀)) * (c₁ ^ 2 + c₂ ^ 2)) / 2 ^ (k + 1)) -
        (-(τ * Real.exp (-(τ * t₀)) * min (c₁ ^ 2) (c₂ ^ 2)) / 2 ^ (k + 1)) =
        -(τ * c₃ ^ 2) / 2 ^ (k + 1) ∧
      -(τ * c₃ ^ 2) / 2 ^ (k + 1) < 0 := by
  dsimp only
  set t₀ := repairedSuddenChangeTime τ c₁ c₂ c₃
  obtain ⟨_, hγ_t₀⟩ := printedPhaseParameter_at_repairedTime hτ hc₃ hstrict
  have hm_pos : 0 < max |c₁| |c₂| := lt_trans hc₃ hstrict
  have hexp_t₀ : Real.exp (-(τ * t₀)) = c₃ ^ 2 / (max |c₁| |c₂|) ^ 2 := by
    have hsq : printedPhaseParameter τ t₀ ^ 2 = Real.exp (-(τ * t₀)) := by
      unfold printedPhaseParameter
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [← hsq, hγ_t₀, div_pow, sq_abs]
  have hmax_sq : max (c₁ ^ 2) (c₂ ^ 2) = (max |c₁| |c₂|) ^ 2 := by
    by_cases h12 : |c₁| ≤ |c₂|
    · rw [max_eq_right h12, sq_abs, max_eq_right]
      rw [← sq_abs c₁, ← sq_abs c₂]
      exact pow_le_pow_left₀ (abs_nonneg _) h12 2
    · push Not at h12
      rw [max_eq_left h12.le, sq_abs, max_eq_left]
      rw [← sq_abs c₁, ← sq_abs c₂]
      exact pow_le_pow_left₀ (abs_nonneg _) h12.le 2
  have hprod : Real.exp (-(τ * t₀)) * max (c₁ ^ 2) (c₂ ^ 2) = c₃ ^ 2 := by
    rw [hexp_t₀, hmax_sq]
    have hne : (max |c₁| |c₂|) ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    field_simp [hne]
  have hadd : min (c₁ ^ 2) (c₂ ^ 2) + max (c₁ ^ 2) (c₂ ^ 2) = c₁ ^ 2 + c₂ ^ 2 :=
    min_add_max (c₁ ^ 2) (c₂ ^ 2)
  have hc₃_sq : 0 < c₃ ^ 2 := by
    rw [← sq_abs]; exact sq_pos_of_pos hc₃
  have h2_pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    rw [← hadd, mul_add, hprod]
  · have hnum :
        (-(τ * Real.exp (-(τ * t₀)) * (c₁ ^ 2 + c₂ ^ 2))) -
          (-(τ * Real.exp (-(τ * t₀)) * min (c₁ ^ 2) (c₂ ^ 2))) = -(τ * c₃ ^ 2) := by
      rw [← hadd]
      calc
        -(τ * Real.exp (-(τ * t₀)) * (min (c₁ ^ 2) (c₂ ^ 2) + max (c₁ ^ 2) (c₂ ^ 2))) -
            -(τ * Real.exp (-(τ * t₀)) * min (c₁ ^ 2) (c₂ ^ 2))
            = -(τ * (Real.exp (-(τ * t₀)) * max (c₁ ^ 2) (c₂ ^ 2))) := by ring
        _ = -(τ * c₃ ^ 2) := by rw [hprod]
    rw [← sub_div, hnum]
  · exact div_neg_of_neg_of_pos (by nlinarith) h2_pos

end

end QatlibQuantumInformation.Papers.MultiGD21
