module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry

/-!
# Quantum Circuit for Optimal Axisymmetric Cloning (Section VI)

Formalization of Section VI (Eqs. (26)–(29)) of K. Bartkiewicz and A. Miranowicz,
"Optimal cloning of qubits given by an arbitrary axisymmetric distribution on the Bloch sphere",
*Phys. Rev. A* **82**, 042330 (2010), arXiv:1007.0780v3.

We define the six-gate three-qubit circuit Eq. (27), prove the controlled-Hadamard decomposition
Eq. (29) `U_CH^(32) = A^(2) U_CNOT^(32) A^(2)` and full circuit unitarity, compute the exact action
on `|000⟩`, `|100⟩`, and arbitrary input `|ψ⟩ ⊗ |00⟩`, and document a confirmed erratum between
Eq. (26) and Eq. (27): the six-gate product in Eq. (27) produces `(I ⊗ I ⊗ X) V |ψ⟩` rather than
`V |ψ⟩` (differing by a bit-flip `X` on ancilla qubit 3), while yielding the exact same two-clone
output state and single-clone reduced states once the ancilla is traced out.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.AxisymClone10

open scoped Matrix BigOperators

/-! ### Single-Qubit Gates (Eqs. (28)–(29)) -/

/-- Single-qubit `R_y(ω)` rotation gate from Eq. (28) of arXiv:1007.0780v3. -/
noncomputable def ryGate (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (ω / 2) : ℂ), -(Real.sin (ω / 2) : ℂ);
     (Real.sin (ω / 2) : ℂ), (Real.cos (ω / 2) : ℂ)]

/-- Single-qubit Pauli-`X` gate. -/
def pauliXGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Single-qubit Hadamard gate `H`. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ);
     ((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- The involutory single-qubit gate `A` from Eq. (29) of arXiv:1007.0780v3, satisfying
`A X A = H`. -/
noncomputable def gateA : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℝ := 1 / Real.sqrt (4 + 2 * Real.sqrt 2)
  !![(c : ℂ), ((c * (1 + Real.sqrt 2) : ℝ) : ℂ);
     ((c * (1 + Real.sqrt 2) : ℝ) : ℂ), -(c : ℂ)]

private theorem sqrt_four_add_two_sqrt_two_sq :
    Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 = 4 + 2 * Real.sqrt 2 :=
  Real.sq_sqrt (by positivity)

private theorem four_add_two_sqrt_two_pos : 0 < 4 + 2 * Real.sqrt 2 := by positivity

private theorem four_add_two_sqrt_two_ne_zero : (4 + 2 * Real.sqrt 2 : ℝ) ≠ 0 :=
  ne_of_gt four_add_two_sqrt_two_pos

private theorem ryGate_unitary (ω : ℝ) : (ryGate ω)ᴴ * ryGate ω = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ryGate,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.star_def, map_neg, Complex.conj_ofReal, zero_ne_one, one_ne_zero, ↓reduceIte]
  · have h := Real.cos_sq_add_sin_sq (ω / 2)
    have hC : ((Real.cos (ω / 2) ^ 2 + Real.sin (ω / 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
    simp only [Complex.ofReal_add, Complex.ofReal_pow] at hC
    linear_combination hC
  · ring
  · ring
  · have h := Real.cos_sq_add_sin_sq (ω / 2)
    have hC : ((Real.cos (ω / 2) ^ 2 + Real.sin (ω / 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
    simp only [Complex.ofReal_add, Complex.ofReal_pow] at hC
    linear_combination hC

/-- Gate `A` in Eq. (29) is Hermitian and involutory (`Aᴴ = A` and `A² = I`). -/
theorem gateA_hermitian_involutory : gateAᴴ = gateA ∧ gateA * gateA = 1 := by
  have hsq : Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 = 4 + 2 * Real.sqrt 2 :=
    sqrt_four_add_two_sqrt_two_sq
  have hne : (4 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := four_add_two_sqrt_two_ne_zero
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm :
      (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) ^ 2 +
        (1 / Real.sqrt (4 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2)) ^ 2 = 1 := by
    have h1 : (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) ^ 2 = 1 / (4 + 2 * Real.sqrt 2) := by
      rw [div_pow, one_pow, hsq]
    have h2' : (1 / Real.sqrt (4 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2)) ^ 2 =
        (1 + Real.sqrt 2) ^ 2 / (4 + 2 * Real.sqrt 2) := by
      rw [mul_pow, div_pow, one_pow, hsq]; ring
    rw [h1, h2', ← add_div, div_eq_iff hne]
    nlinarith [h2]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateA, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, gateA, Fin.sum_univ_two]
    · have hC : (((1 / Real.sqrt (4 + 2 * Real.sqrt 2)) ^ 2 +
          (1 / Real.sqrt (4 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2)) ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast hnorm
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one] at hC
      linear_combination hC
    · ring
    · ring
    · have hC : (((1 / Real.sqrt (4 + 2 * Real.sqrt 2)) ^ 2 +
          (1 / Real.sqrt (4 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2)) ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast hnorm
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one] at hC
      linear_combination hC

private theorem gateA_mul_pauliX_mul_gateA : gateA * pauliXGate * gateA = hadamardGate := by
  have hsq : Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 = 4 + 2 * Real.sqrt 2 :=
    sqrt_four_add_two_sqrt_two_sq
  have hne : (4 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := four_add_two_sqrt_two_ne_zero
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set c : ℝ := 1 / Real.sqrt (4 + 2 * Real.sqrt 2)
  have hc2 : c ^ 2 = 1 / (4 + 2 * Real.sqrt 2) := by
    dsimp [c]; rw [div_pow, one_pow, hsq]
  have hdiag : 2 * c ^ 2 * (1 + Real.sqrt 2) = 1 / Real.sqrt 2 := by
    rw [hc2]
    have hmul : 2 * (1 / (4 + 2 * Real.sqrt 2)) * (1 + Real.sqrt 2) =
        2 * (1 + Real.sqrt 2) / (4 + 2 * Real.sqrt 2) := by ring
    rw [hmul, div_eq_div_iff hne hs2_ne]
    nlinarith [h2]
  have hoff : c ^ 2 * ((1 + Real.sqrt 2) ^ 2 - 1) = 1 / Real.sqrt 2 := by
    rw [hc2]
    have hmul : (1 / (4 + 2 * Real.sqrt 2)) * ((1 + Real.sqrt 2) ^ 2 - 1) =
        ((1 + Real.sqrt 2) ^ 2 - 1) / (4 + 2 * Real.sqrt 2) := by ring
    rw [hmul, div_eq_div_iff hne hs2_ne]
    nlinarith [h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, gateA, pauliXGate, hadamardGate, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · change ((c : ℂ) * 0 + ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 1) * (c : ℂ) +
        ((c : ℂ) * 1 + ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 0) *
          ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hC : ((2 * c ^ 2 * (1 + Real.sqrt 2) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hdiag
    push_cast at hC ⊢
    linear_combination hC
  · change ((c : ℂ) * 0 + ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 1) *
          ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) +
        ((c : ℂ) * 1 + ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 0) * -(c : ℂ) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hC : ((c ^ 2 * ((1 + Real.sqrt 2) ^ 2 - 1) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hoff
    push_cast at hC ⊢
    linear_combination hC
  · change (((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 0 + -(c : ℂ) * 1) * (c : ℂ) +
        (((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 1 + -(c : ℂ) * 0) *
          ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hC : ((c ^ 2 * ((1 + Real.sqrt 2) ^ 2 - 1) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hoff
    push_cast at hC ⊢
    linear_combination hC
  · change (((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 0 + -(c : ℂ) * 1) *
          ((c * (1 + Real.sqrt 2) : ℝ) : ℂ) +
        (((c * (1 + Real.sqrt 2) : ℝ) : ℂ) * 1 + -(c : ℂ) * 0) * -(c : ℂ) =
        -((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hC : ((2 * c ^ 2 * (1 + Real.sqrt 2) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hdiag
    push_cast at hC ⊢
    linear_combination -hC

private theorem hadamardGate_unitary : hadamardGateᴴ * hadamardGate = 1 := by
  have hA := gateA_hermitian_involutory
  have hX : pauliXGateᴴ = pauliXGate ∧ pauliXGate * pauliXGate = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliXGate]
  rw [← gateA_mul_pauliX_mul_gateA]
  simp only [Matrix.conjTranspose_mul, hA.1, hX.1, Matrix.mul_assoc]
  rw [show gateA * (gateA * (pauliXGate * gateA)) = (gateA * gateA) * (pauliXGate * gateA) by
        simp [Matrix.mul_assoc],
      hA.2, one_mul,
      show pauliXGate * (pauliXGate * gateA) = (pauliXGate * pauliXGate) * gateA by
        simp [Matrix.mul_assoc],
      hX.2, one_mul, hA.2]

/-! ### Three-Qubit Gate Embeddings on `Qubit3` (Eq. (27)) -/

/-- Single-qubit gate acting on qubit 2 of `Qubit3`. -/
def onQubit2 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ c = c' then U b b' else 0

/-- Single-qubit gate acting on qubit 3 of `Qubit3`. -/
def onQubit3 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ b = b' then U c c' else 0

/-- Controlled-`R_y(Φ)` with control qubit 1 and target qubit 3 (`U_CRy^(13)`). -/
noncomputable def cry13Gate (Φ : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ b = b' then
      if a = 1 then ryGate Φ c c' else if c = c' then 1 else 0
    else 0

/-- Single-qubit rotation `R_y(ω)` acting on qubit 3 (`U_Ry^(3)`). -/
noncomputable def ry3Gate (ω : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  onQubit3 (ryGate ω)

/-- Controlled-Hadamard gate with control qubit 3 and target qubit 2 (`U_CH^(32)`). -/
noncomputable def ch32Gate : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ c = c' then
      if c = 1 then hadamardGate b b' else if b = b' then 1 else 0
    else 0

/-- Gate `A^(2)` acting on qubit 2. -/
noncomputable def gateA2 : Matrix Qubit3 Qubit3 ℂ :=
  onQubit2 gateA

/-- CNOT gate with control qubit 3 and target qubit 2 (`U_CNOT^(32)`). -/
def cnot32Gate : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ c = c' then
      if c = 1 then pauliXGate b b' else if b = b' then 1 else 0
    else 0

/-- CNOT gate with control qubit 1 and target qubit 3 (`U_CNOT^(13)`). -/
def cnot13Gate : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if a = a' ∧ b = b' then
      if a = 1 then pauliXGate c c' else if c = c' then 1 else 0
    else 0

/-- CNOT gate with control qubit 2 and target qubit 1 (`U_CNOT^(21)`). -/
def cnot21Gate : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun (a, b, c) (a', b', c') =>
    if b = b' ∧ c = c' then
      if b = 1 then pauliXGate a a' else if a = a' then 1 else 0
    else 0

/-- Bit-flip `X` acting on ancilla qubit 3 (`I ⊗ I ⊗ X`). -/
def ancillaX3Gate : Matrix Qubit3 Qubit3 ℂ :=
  onQubit3 pauliXGate

/-- The six-gate cloning circuit Eq. (27) of arXiv:1007.0780v3:
`U_CNOT^(32) U_CNOT^(21) U_CNOT^(13) U_CH^(32) U_Ry^(3)(2α_+) U_CRy^(13)(2(α_- - α_+))`. -/
noncomputable def cloningCircuit (αp αm : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  cnot32Gate * cnot21Gate * cnot13Gate * ch32Gate *
    ry3Gate (2 * αp) * cry13Gate (2 * (αm - αp))

/-- Initial three-qubit input register `|ψ⟩ ⊗ |0⟩ ⊗ |0⟩`. -/
def circuitInputState (ψ : Fin 2 → ℂ) : Qubit3 → ℂ
  | (a, 0, 0) => ψ a
  | _ => 0

/-- Output state produced by applying Eq. (27) to `|ψ⟩ ⊗ |00⟩`. -/
noncomputable def circuitOutputState (αp αm : ℝ) (ψ : Fin 2 → ℂ) : Qubit3 → ℂ :=
  cloningCircuit αp αm *ᵥ circuitInputState ψ

/-- Controlled-Hadamard decomposition Eq. (29) of arXiv:1007.0780v3:
`U_CH^(32) = A^(2) U_CNOT^(32) A^(2)`. -/
theorem ch32_decomp_eq29 : ch32Gate = gateA2 * cnot32Gate * gateA2 := by
  have hA := gateA_hermitian_involutory.2
  have hAXA := gateA_mul_pauliX_mul_gateA
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, ch32Gate, gateA2, onQubit2, cnot32Gate, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hac : a = a' ∧ c = c'
  · rcases hac with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hsum :
        ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
          (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ z₁ : Fin 2,
            (if a = x₁ ∧ c = z₁ then gateA b y₁ else 0) *
            (if x₁ = x ∧ z₁ = z then if z₁ = 1 then pauliXGate y₁ y else if y₁ = y then 1 else 0 else 0)) *
          (if x = a ∧ z = c then gateA y b' else 0)
        = ∑ y : Fin 2, (∑ y₁ : Fin 2, gateA b y₁ *
            (if c = 1 then pauliXGate y₁ y else if y₁ = y then 1 else 0)) * gateA y b' := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single c]
        · simp only [and_self, ↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro z₁ _ hz₁; simp [Ne.symm hz₁]
            · intro h; exact absurd (Finset.mem_univ c) h
          · intro x₁ _ hx₁
            refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun z₁ _ => ?_
            simp [Ne.symm hx₁]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
        simp [hx]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum]
    by_cases hc : c = 1
    · subst hc
      simp only [↓reduceIte]
      have h := congr_fun (congr_fun hAXA b) b'
      simpa [Matrix.mul_apply] using h.symm
    · simp only [hc, ↓reduceIte]
      have h := congr_fun (congr_fun hA b) b'
      have hlhs : ∑ y : Fin 2, (∑ y₁ : Fin 2, gateA b y₁ * if y₁ = y then 1 else 0) * gateA y b' =
          ∑ y : Fin 2, gateA b y * gateA y b' := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.sum_eq_single y]
        · simp
        · intro y₁ _ hy₁; simp [hy₁]
        · intro h'; exact absurd (Finset.mem_univ y) h'
      rw [hlhs]
      simpa [Matrix.mul_apply, Matrix.one_apply] using h.symm
  · simp only [hac, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : x = a' ∧ z = c'
    · rcases hxz with ⟨rfl, rfl⟩
      have h0 : ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ z₁ : Fin 2,
          (if a = x₁ ∧ c = z₁ then gateA b y₁ else 0) *
          (if x₁ = x ∧ z₁ = z then
            if z₁ = 1 then pauliXGate y₁ y else if y₁ = y then 1 else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ =>
          Finset.sum_eq_zero fun z₁ _ => ?_
        by_cases h1 : a = x₁ ∧ c = z₁
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hac]
        · simp [h1]
      rw [h0, zero_mul]
    · simp [hxz]

private theorem onQubit3_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    (onQubit3 U)ᴴ * onQubit3 U = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, onQubit3,
    Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hab : a = a' ∧ b = b'
  · rcases hab with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [and_self, ↓reduceIte, Prod.mk.injEq, true_and]
        have h := congr_fun (congr_fun hU c) c'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · intro y _ hy; refine Finset.sum_eq_zero fun z _ => ?_; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have hne : (a, b, c) ≠ (a', b', c') := by
      intro h; exact hab ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.1) h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x = a ∧ y = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hab]
    · simp [h1]

private theorem cry13Gate_unitary (Φ : ℝ) : (cry13Gate Φ)ᴴ * cry13Gate Φ = 1 := by
  have hU := ryGate_unitary Φ
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, cry13Gate,
    Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hab : a = a' ∧ b = b'
  · rcases hab with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [and_self, ↓reduceIte, Prod.mk.injEq, true_and]
        by_cases ha : a = 1
        · subst ha
          simp only [↓reduceIte]
          have h := congr_fun (congr_fun hU c) c'
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
        · simp only [ha, ↓reduceIte]
          rw [Finset.sum_eq_single c]
          · simp
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ c) h
      · intro y _ hy; refine Finset.sum_eq_zero fun z _ => ?_; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have hne : (a, b, c) ≠ (a', b', c') := by
      intro h; exact hab ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.1) h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x = a ∧ y = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hab]
    · simp [h1]

private theorem ch32Gate_unitary : ch32Gateᴴ * ch32Gate = 1 := by
  have hU := hadamardGate_unitary
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ch32Gate,
    Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hac : a = a' ∧ c = c'
  · rcases hac with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a]
    · refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_eq_single c
        (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ c) h)) ?_
      simp only [and_self, ↓reduceIte, Prod.mk.injEq, true_and, and_true]
      by_cases hc : c = 1
      · subst hc
        simp only [↓reduceIte]
        have h := congr_fun (congr_fun hU b) b'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have hne : (a, b, c) ≠ (a', b', c') := by
      intro h; exact hac ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.2) h⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x = a ∧ z = c
    · rcases h1 with ⟨rfl, rfl⟩; simp [hac]
    · simp [h1]

private theorem cnot32Gate_unitary : cnot32Gateᴴ * cnot32Gate = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cnot32Gate, pauliXGate, Fintype.sum_prod_type]

private theorem cnot13Gate_unitary : cnot13Gateᴴ * cnot13Gate = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cnot13Gate, pauliXGate, Fintype.sum_prod_type]

private theorem cnot21Gate_unitary : cnot21Gateᴴ * cnot21Gate = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cnot21Gate, pauliXGate, Fintype.sum_prod_type]

private theorem mul_unitary {A B : Matrix Qubit3 Qubit3 ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA, one_mul, hB]

/-- The full six-gate circuit Eq. (27) is unitary for all angles `(α_+, α_-)`. -/
theorem cloningCircuit_unitary (αp αm : ℝ) :
    (cloningCircuit αp αm)ᴴ * cloningCircuit αp αm = 1 := by
  unfold cloningCircuit
  exact mul_unitary
    (mul_unitary
      (mul_unitary
        (mul_unitary
          (mul_unitary cnot32Gate_unitary cnot21Gate_unitary)
          cnot13Gate_unitary)
        ch32Gate_unitary)
      (onQubit3_unitary _ (ryGate_unitary _)))
    (cry13Gate_unitary _)

/-! ### Exact Step-by-Step Circuit Action and Confirmed Eq. (27) Ancilla Bit-Flip Erratum -/

private theorem circuit_step_cry13 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    cry13Gate (2 * (αm - αp)) *ᵥ circuitInputState ψ = fun
      | (0, 0, 0) => ψ 0
      | (1, 0, 0) => (Real.cos (αm - αp) : ℂ) * ψ 1
      | (1, 0, 1) => (Real.sin (αm - αp) : ℂ) * ψ 1
      | _ => 0 := by
  have h2 : 2 * (αm - αp) / 2 = αm - αp := by ring
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, cry13Gate, ryGate, circuitInputState,
      Fintype.sum_prod_type, h2]

private theorem circuit_step_ry3 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    ry3Gate (2 * αp) *ᵥ (cry13Gate (2 * (αm - αp)) *ᵥ circuitInputState ψ) = fun
      | (0, 0, 0) => (Real.cos αp : ℂ) * ψ 0
      | (0, 0, 1) => (Real.sin αp : ℂ) * ψ 0
      | (1, 0, 0) => (Real.cos αm : ℂ) * ψ 1
      | (1, 0, 1) => (Real.sin αm : ℂ) * ψ 1
      | _ => 0 := by
  rw [circuit_step_cry13]
  have h2 : 2 * αp / 2 = αp := by ring
  have hcos : Real.cos αp * Real.cos (αm - αp) - Real.sin αp * Real.sin (αm - αp) = Real.cos αm := by
    have h := Real.cos_add αp (αm - αp)
    have harg : αp + (αm - αp) = αm := by ring
    rw [harg] at h
    exact h.symm
  have hsin : Real.sin αp * Real.cos (αm - αp) + Real.cos αp * Real.sin (αm - αp) = Real.sin αm := by
    have h := Real.sin_add αp (αm - αp)
    have harg : αp + (αm - αp) = αm := by ring
    rw [harg] at h
    exact h.symm
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Matrix.mulVec, dotProduct, ry3Gate, onQubit3, ryGate, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, h2, Matrix.cons_val', Matrix.cons_val_fin_one]
  · simp
  · simp
  · simp
  · simp
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    have hC : ((Real.cos αp * Real.cos (αm - αp) - Real.sin αp * Real.sin (αm - αp) : ℝ) : ℂ) =
        (Real.cos αm : ℂ) := by exact_mod_cast hcos
    simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hC
    calc
      (Real.cos αp : ℂ) * ((Real.cos (αm - αp) : ℂ) * ψ 1) +
          -(Real.sin αp : ℂ) * ((Real.sin (αm - αp) : ℂ) * ψ 1)
          = ((Real.cos αp : ℂ) * (Real.cos (αm - αp) : ℂ) -
              (Real.sin αp : ℂ) * (Real.sin (αm - αp) : ℂ)) * ψ 1 := by ring
      _ = (Real.cos αm : ℂ) * ψ 1 := by rw [hC]
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    have hC : ((Real.sin αp * Real.cos (αm - αp) + Real.cos αp * Real.sin (αm - αp) : ℝ) : ℂ) =
        (Real.sin αm : ℂ) := by exact_mod_cast hsin
    simp only [Complex.ofReal_add, Complex.ofReal_mul] at hC
    calc
      (Real.sin αp : ℂ) * ((Real.cos (αm - αp) : ℂ) * ψ 1) +
          (Real.cos αp : ℂ) * ((Real.sin (αm - αp) : ℂ) * ψ 1)
          = ((Real.sin αp : ℂ) * (Real.cos (αm - αp) : ℂ) +
              (Real.cos αp : ℂ) * (Real.sin (αm - αp) : ℂ)) * ψ 1 := by ring
      _ = (Real.sin αm : ℂ) * ψ 1 := by rw [hC]
  · simp
  · simp

private theorem circuit_step_ch32 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    ch32Gate *ᵥ (ry3Gate (2 * αp) *ᵥ (cry13Gate (2 * (αm - αp)) *ᵥ circuitInputState ψ)) = fun
      | (0, 0, 0) => (Real.cos αp : ℂ) * ψ 0
      | (0, 0, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (0, 1, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 0, 0) => (Real.cos αm : ℂ) * ψ 1
      | (1, 0, 1) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | (1, 1, 1) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | _ => 0 := by
  rw [circuit_step_ry3]
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, ch32Gate, hadamardGate, Fintype.sum_prod_type] <;> ring

private theorem circuit_step_cnot13 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    cnot13Gate *ᵥ (ch32Gate *ᵥ (ry3Gate (2 * αp) *ᵥ
      (cry13Gate (2 * (αm - αp)) *ᵥ circuitInputState ψ))) = fun
      | (0, 0, 0) => (Real.cos αp : ℂ) * ψ 0
      | (0, 0, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (0, 1, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 0, 1) => (Real.cos αm : ℂ) * ψ 1
      | (1, 0, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | (1, 1, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | _ => 0 := by
  rw [circuit_step_ch32]
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, cnot13Gate, pauliXGate, Fintype.sum_prod_type]

private theorem circuit_step_cnot21 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    cnot21Gate *ᵥ (cnot13Gate *ᵥ (ch32Gate *ᵥ (ry3Gate (2 * αp) *ᵥ
      (cry13Gate (2 * (αm - αp)) *ᵥ circuitInputState ψ)))) = fun
      | (0, 0, 0) => (Real.cos αp : ℂ) * ψ 0
      | (0, 0, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 1, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 0, 1) => (Real.cos αm : ℂ) * ψ 1
      | (1, 0, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | (0, 1, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | _ => 0 := by
  rw [circuit_step_cnot13]
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, cnot21Gate, pauliXGate, Fintype.sum_prod_type]

/-- Exact output state of the six-gate circuit Eq. (27) on `|ψ⟩ ⊗ |00⟩`:
`cos α_+ ψ_0 |000⟩ + (sin α_+ / √2) ψ_0 (|011⟩ + |101⟩) +
 cos α_- ψ_1 |111⟩ + (sin α_- / √2) ψ_1 (|010⟩ + |100⟩)`. -/
theorem circuitOutputState_eq (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    circuitOutputState αp αm ψ = fun
      | (0, 0, 0) => (Real.cos αp : ℂ) * ψ 0
      | (0, 1, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 0, 1) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
      | (1, 1, 1) => (Real.cos αm : ℂ) * ψ 1
      | (0, 1, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | (1, 0, 0) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
      | _ => 0 := by
  unfold circuitOutputState cloningCircuit
  simp only [← Matrix.mulVec_mulVec]
  rw [circuit_step_cnot21]
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.mulVec, dotProduct, cnot32Gate, pauliXGate, Fintype.sum_prod_type]

/-- Confirmed erratum between Eq. (26) and Eq. (27) of arXiv:1007.0780v3:
the six-gate circuit Eq. (27) implements `(I ⊗ I ⊗ X) V_{α_+, α_-}` rather than Eq. (26)
`V_{α_+, α_-}` directly (differing by an `X` bit-flip on ancilla qubit 3). In particular,
on `|000⟩` at `α_+ = α_- = 0`, Eq. (27) outputs `|000⟩` whereas Eq. (26) specifies `|001⟩`. -/
theorem erratum_eq27_ancilla_bitflip (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    circuitOutputState αp αm ψ = ancillaX3Gate *ᵥ cloningIsometry αp αm ψ ∧
      circuitOutputState 0 0 (blochState 0 0) (0, 0, 1) ≠
        cloningIsometry 0 0 (blochState 0 0) (0, 0, 1) := by
  constructor
  · rw [circuitOutputState_eq]
    ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Matrix.mulVec, dotProduct, ancillaX3Gate, onQubit3, pauliXGate,
        cloningIsometry, Fintype.sum_prod_type]
  · rw [circuitOutputState_eq]
    simp [cloningIsometry, blochState]

/-- Two-clone density matrix obtained from the Eq. (27) circuit after tracing out ancilla 3. -/
noncomputable def circuitTwoCloneState (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun (a, b) (a', b') =>
    ∑ c : Fin 2, circuitOutputState αp αm ψ (a, b, c) * star (circuitOutputState αp αm ψ (a', b', c))

/-- Two-clone density matrix obtained from the Eq. (26) isometry after tracing out ancilla 3. -/
noncomputable def isometryTwoCloneState (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun (a, b) (a', b') =>
    ∑ c : Fin 2, cloningIsometry αp αm ψ (a, b, c) * star (cloningIsometry αp αm ψ (a', b', c))

/-- Single-clone reduced state of clone 1 produced by the Eq. (27) circuit. -/
noncomputable def circuitReducedState1 (αp αm : ℝ) (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ∑ b : Fin 2, ∑ c : Fin 2,
      circuitOutputState αp αm ψ (i, b, c) * star (circuitOutputState αp αm ψ (j, b, c))

/-- Channel equivalence: despite the ancilla bit-flip `X_3` between Eq. (27) and Eq. (26),
tracing out the ancilla yields the exact same two-clone state and single-clone reduced state
for every input qubit `ψ` and every `(α_+, α_-)`. -/
theorem cloningCircuit_channel_equiv (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    circuitTwoCloneState αp αm ψ = isometryTwoCloneState αp αm ψ ∧
      circuitReducedState1 αp αm ψ = cloneReducedState1 αp αm ψ := by
  have hflip : ∀ a b : Fin 2,
      circuitOutputState αp αm ψ (a, b, 0) = cloningIsometry αp αm ψ (a, b, 1) ∧
      circuitOutputState αp αm ψ (a, b, 1) = cloningIsometry αp αm ψ (a, b, 0) := by
    intro a b
    rw [circuitOutputState_eq]
    fin_cases a <;> fin_cases b <;> simp [cloningIsometry]
  constructor
  · ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [circuitTwoCloneState, isometryTwoCloneState, Matrix.of_apply, Fin.sum_univ_two]
    rw [(hflip a b).1, (hflip a' b').1, (hflip a b).2, (hflip a' b').2, add_comm]
  · ext i j
    simp only [circuitReducedState1, cloneReducedState1, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.sum_univ_two]
    rw [(hflip i b).1, (hflip j b).1, (hflip i b).2, (hflip j b).2, add_comm]

end QatlibQuantumInformation.Papers.AxisymClone10
