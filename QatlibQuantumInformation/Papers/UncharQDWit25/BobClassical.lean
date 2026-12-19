module

public import QatlibQuantumInformation.Papers.TwoQuditGD24.PureBoundsAndCounterexamples
public import QatlibQuantumInformation.Papers.UncharQDWit25.DiscordWitness

@[expose] public section

/-!
# Bob-classical states and the boundary of the "either side" symmetry

Continuation of the formalization of Rong Wang, Yao Yao, Zhen-Qiang Yin,
*Quantum Discord Witness With Uncharacterized Devices*, `arXiv:2303.11167v3`.

## Main results
1. **Bob-classical states**: `reindexState χ e` reindexes a state along an equivalence of index
   types, and `Qmat_reindex_prodComm` relates the covariance matrix of a state to that of the
   swapped state. Consequently every covariance determinant with at least `d₂` measurements
   vanishes on a state classical on Bob's side (`det_Qmat_eq_zero_of_qcState`), also up to a local
   unitary on Bob's side (`det_Qmat_eq_zero_of_qcState_conj_unitary`); in particular the
   two-qubit witness vanishes on either side (`det_Qmat_eq_zero_of_qcState_two_qubit`).
2. **Confirmed boundary erratum `e001`**: for `d₁ = 2`, `d₂ = 3` the claim that zero discord on
   *either* side forces the witness to vanish fails. `erratum_e001_bob_classical_witness` exhibits
   a state classical on Bob's side (uniform over three qubit states `|+⟩`, `|-⟩`, `|0⟩`) with
   `W = -4 / (9 * √3)`, hence nonzero.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.UncharQDWit25

open scoped BigOperators ComplexOrder Matrix Kronecker

open QatlibQuantumInformation.Papers.TwoQuditGD24

variable {d d₁ d₂ d₃ m : ℕ}

variable {κ : Type} [Fintype κ] [DecidableEq κ]

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq κ] [DecidableEq ι] in
theorem posSemidef_reindex_of_bijective {f : κ → ι} {g : ι → κ} (hfg : ∀ x, g (f x) = x)
    (hgf : ∀ y, f (g y) = y) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => A (f i) (f j)).PosSemidef := by
  have hf : Function.Bijective f :=
    ⟨fun x y h => by rw [← hfg x, ← hfg y, h], fun y => ⟨g y, hgf y⟩⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    exact ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).1).apply (f i) (f j)
  · have hin : ∀ a : ι, (∑ j, A a (f j) * w j) = ∑ b, A a b * w (g b) := by
      intro a
      rw [← Function.Bijective.sum_comp hf (fun b => A a b * w (g b))]
      exact Finset.sum_congr rfl fun x _ => by rw [hfg x]
    have key : (star w ⬝ᵥ Matrix.of (fun i j => A (f i) (f j)) *ᵥ w) =
        star (fun a => w (g a)) ⬝ᵥ A *ᵥ (fun a => w (g a)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      rw [← Function.Bijective.sum_comp hf (fun a => star (w (g a)) * (∑ b, A a b * w (g b)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      show star w i * (∑ x, A (f i) (f x) * w x) = star w (g (f i)) * (∑ b, A (f i) b * w (g b))
      rw [hfg i, hin (f i)]
    rw [key]
    exact hA.dotProduct_mulVec_nonneg _

/-- Reindex a state along an equivalence of its index type. -/
def reindexState (ρ : MState ι) (e : ι ≃ κ) : MState κ where
  M := ρ.M.reindex e
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
    rw [show ρ.M.mat.reindex e e = Matrix.of fun i j => ρ.m (e.symm i) (e.symm j) from rfl]
    exact posSemidef_reindex_of_bijective (f := (e.symm : κ → ι)) (g := (e : ι → κ))
      (fun x => Equiv.apply_symm_apply e x) (fun y => Equiv.symm_apply_apply e y) ρ.psd
  tr := by
    rw [HermitianMat.trace_reindex]
    exact ρ.tr

theorem reindexState_m_apply (ρ : MState ι) (e : ι ≃ κ) (i j : κ) :
    (reindexState ρ e).m i j = ρ.m (e.symm i) (e.symm j) := rfl

theorem reindexState_prodComm_m_apply (χ : MState (Fin d₁ × Fin d₂)) (i : Fin d₂ × Fin d₁)
    (j : Fin d₂ × Fin d₁) :
    (reindexState χ (Equiv.prodComm (Fin d₁) (Fin d₂))).m i j = χ.m i.swap j.swap := rfl

/-- Swapping the two factors exchanges the roles of the two observables in the trace pairing. -/
theorem trace_reindex_prodComm (χ : MState (Fin d₁ × Fin d₂)) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    ((reindexState χ (Equiv.prodComm (Fin d₁) (Fin d₂))).m * (B ⊗ₖ A)).trace =
      (χ.m * (A ⊗ₖ B)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, reindexState_prodComm_m_apply,
    Matrix.kronecker_apply, Fintype.sum_prod_type, Prod.swap]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b' _ => by ring

theorem covQ_reindex_prodComm (χ : MState (Fin d₁ × Fin d₂)) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    covQ (reindexState χ (Equiv.prodComm (Fin d₁) (Fin d₂))) B A = covQ χ A B := by
  simp only [covQ]
  rw [← trace_mul_kron_one_right, ← trace_mul_one_kron_left,
    trace_reindex_prodComm χ B A,
    trace_reindex_prodComm χ B (1 : Matrix (Fin d₁) (Fin d₁) ℂ),
    trace_reindex_prodComm χ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) A,
    trace_mul_kron_one_right, trace_mul_one_kron_left]
  ring

/-- The covariance matrix of the swapped state is the transpose of the one with the observables
exchanged. -/
theorem Qmat_reindex_prodComm (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (χ : MState (Fin d₂ × Fin d₁))
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian) :
    Qmat B₁ B₂ (reindexState χ (Equiv.prodComm (Fin d₂) (Fin d₁))) As Bs =
      (Qmat B₂ B₁ χ Bs As)ᵀ := by
  ext x y
  rw [Qmat_apply B₁ B₂ hd₁ hd₂ _ As Bs hAs hBs x y]
  simp only [Matrix.transpose_apply]
  rw [Qmat_apply B₂ B₁ hd₂ hd₁ χ Bs As hBs hAs y x]
  exact covQ_reindex_prodComm (d₁ := d₂) (d₂ := d₁) χ (As x) (Bs y)

/-- Every covariance determinant with at least `d₂` measurements vanishes on a state classical on
Bob's side. -/
theorem det_Qmat_eq_zero_of_qcState (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (q : Fin d₂ → ℝ) (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1)
    (ρs : Fin d₂ → MState (Fin d₁)) (hm : d₂ ≤ m) (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) (hAs : ∀ x, (As x).IsHermitian)
    (hBs : ∀ y, (Bs y).IsHermitian) :
    (Qmat B₁ B₂ (reindexState (cqState q hq hqsum ρs) (Equiv.prodComm (Fin d₂) (Fin d₁))) As Bs).det
      = 0 := by
  rw [Qmat_reindex_prodComm B₁ B₂ hd₁ hd₂ _ As Bs hAs hBs, Matrix.det_transpose]
  exact det_Qmat_eq_zero_of_cqState B₂ B₁ q hq hqsum ρs hm Bs As

/-- Two-qubit witness vanishes on states classical on Bob's side (Sec. III, symmetric case). -/
theorem det_Qmat_eq_zero_of_qcState_two_qubit (q : Fin 2 → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqsum : ∑ j, q j = 1) (ρs : Fin 2 → MState (Fin 2)) (As Bs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian) :
    witness pauliBasis pauliBasis
        (reindexState (cqState q hq hqsum ρs) (Equiv.prodComm (Fin 2) (Fin 2))) As Bs = 0 :=
  det_Qmat_eq_zero_of_qcState pauliBasis pauliBasis (by norm_num) (by norm_num) q hq hqsum ρs
    (by omega) As Bs hAs hBs

/-- The covariance matrix is unchanged when the state is conjugated by a local unitary on `B`
and the `B`-observables are conjugated by its adjoint. -/
theorem Qmat_conj_unitary_right (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (χ : MState (Fin d₁ × Fin d₂)) (V : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d₂) ℂ) (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) (hAs : ∀ x, (As x).IsHermitian)
    (hBs : ∀ y, (Bs y).IsHermitian) (ρ : MState (Fin d₁ × Fin d₂))
    (hρ : ρ.m = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ V) * χ.m *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Vᴴ)) :
    Qmat B₁ B₂ ρ As Bs = Qmat B₁ B₂ χ As (fun y => Vᴴ * Bs y * V) := by
  have hVstar : Vᴴ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hV
    simpa only [Matrix.star_eq_conjTranspose] using h
  have hVB : ∀ y, (Vᴴ * Bs y * V).IsHermitian := by
    intro y
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (hBs y).eq, Matrix.mul_assoc]
  have htrace : ∀ K : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ,
      (ρ.m * K).trace =
        (χ.m * (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Vᴴ) * K *
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ V))).trace := by
    intro K
    rw [hρ]
    have h1 : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ V) * χ.m *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Vᴴ) * K =
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ V) *
          (χ.m * (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Vᴴ) * K)) := by
      noncomm_ring
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc]
  ext x y
  rw [Qmat_apply B₁ B₂ hd₁ hd₂ ρ As Bs hAs hBs x y,
    Qmat_apply B₁ B₂ hd₁ hd₂ χ As (fun y => Vᴴ * Bs y * V) hAs hVB x y]
  rw [covQ_eq_trace ρ (As x) (Bs y), covQ_eq_trace χ (As x) (Vᴴ * Bs y * V)]
  rw [htrace, htrace, htrace]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hVstar]

/-- Every covariance determinant with at least `d₂` measurements vanishes on a state classical on
Bob's side up to a local unitary on Bob's side. -/
theorem det_Qmat_eq_zero_of_qcState_conj_unitary (B₁ : TracelessHermBasis d₁)
    (B₂ : TracelessHermBasis d₂) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (q : Fin d₂ → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqsum : ∑ j, q j = 1) (ρs : Fin d₂ → MState (Fin d₁)) (hm : d₂ ≤ m)
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian)
    (V : Matrix (Fin d₂) (Fin d₂) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d₂) ℂ)
    (ρ : MState (Fin d₁ × Fin d₂))
    (hρ : ρ.m = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ V) *
      (reindexState (cqState q hq hqsum ρs) (Equiv.prodComm (Fin d₂) (Fin d₁))).m *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Vᴴ)) :
    (Qmat B₁ B₂ ρ As Bs).det = 0 := by
  rw [Qmat_conj_unitary_right B₁ B₂ hd₁ hd₂ _ V hV As Bs hAs hBs ρ hρ]
  exact det_Qmat_eq_zero_of_qcState B₁ B₂ hd₁ hd₂ q hq hqsum ρs hm As (fun y => Vᴴ * Bs y * V) hAs
    (fun y => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (hBs y).eq, Matrix.mul_assoc])

/-- Two-qubit witness vanishes on states classical on Bob's side up to a local unitary on Bob's
side (Sec. III, symmetric case). -/
theorem det_Qmat_eq_zero_of_qcState_two_qubit_conj_unitary (q : Fin 2 → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqsum : ∑ j, q j = 1) (ρs : Fin 2 → MState (Fin 2)) (As Bs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : MState (Fin 2 × Fin 2))
    (hρ : ρ.m = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V) *
      (reindexState (cqState q hq hqsum ρs) (Equiv.prodComm (Fin 2) (Fin 2))).m *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Vᴴ)) :
    witness pauliBasis pauliBasis ρ As Bs = 0 :=
  det_Qmat_eq_zero_of_qcState_conj_unitary pauliBasis pauliBasis (by norm_num) (by norm_num) q hq hqsum ρs
    (by omega) As Bs hAs hBs V hV ρ hρ

end Reindex


section Erratum

theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
  rw [pow_two, ← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

theorem inv_sqrt_two_mul : ((Real.sqrt 2 : ℝ)⁻¹) * ((Real.sqrt 2 : ℝ)⁻¹) = 1 / 2 := by
  rw [← pow_two]
  exact inv_sqrt_two_sq

theorem inv_sqrt_two_neg_mul : ((Real.sqrt 2 : ℝ)⁻¹) * (-((Real.sqrt 2 : ℝ)⁻¹)) = -(1 / 2) := by
  rw [mul_neg, inv_sqrt_two_mul]

/-- Pure qubit state with real amplitudes `v`. -/
def pureQubit (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) : MState (Fin 2) :=
  MState.pure ⟨![((v 0 : ℝ) : ℂ), ((v 1 : ℝ) : ℂ)], by
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real]
    exact hv⟩

theorem pureQubit_m_apply (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (i j : Fin 2) :
    (pureQubit v hv).m i j = ((v i * v j : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [pureQubit, MState.pure, MState.m, HermitianMat.mat_mk, Ket.apply, Bra.apply,
      Ket.to_bra, Matrix.vecMulVec_apply, Complex.conj_ofReal, Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem pureQubit_trace_mul (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ((pureQubit v hv).m * P).trace =
      ((v 0 * v 0 : ℝ) : ℂ) * P 0 0 + ((v 0 * v 1 : ℝ) : ℂ) * P 1 0 +
        ((v 1 * v 0 : ℝ) : ℂ) * P 0 1 + ((v 1 * v 1 : ℝ) : ℂ) * P 1 1 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureQubit_m_apply,
    add_assoc]

theorem plusState_norm : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 + ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = 1 := by
  rw [inv_sqrt_two_sq]
  norm_num

/-- The qubit state `|+⟩`. -/
def plusState : MState (Fin 2) := pureQubit (fun _ => (Real.sqrt 2 : ℝ)⁻¹) plusState_norm

theorem minusState_norm : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 + (-((Real.sqrt 2 : ℝ)⁻¹)) ^ 2 = 1 := by
  rw [neg_sq, inv_sqrt_two_sq]
  norm_num

/-- The qubit state `|-⟩`. -/
def minusState : MState (Fin 2) :=
  pureQubit (fun i => if i = 0 then (Real.sqrt 2 : ℝ)⁻¹ else -((Real.sqrt 2 : ℝ)⁻¹)) minusState_norm

/-- The qubit state `|0⟩`. -/
def zeroState : MState (Fin 2) := pureQubit (fun i => if i = 0 then 1 else 0) (by norm_num)

theorem plusState_trace (l : Fin 3) : (plusState.m * pauliBasis.op l).trace = ![1, 0, 0] l := by
  unfold plusState
  rw [pureQubit_trace_mul]
  fin_cases l <;>
    norm_num [pauliBasis, inv_sqrt_two_mul, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem minusState_trace (l : Fin 3) : (minusState.m * pauliBasis.op l).trace = ![-1, 0, 0] l := by
  unfold minusState
  rw [pureQubit_trace_mul]
  fin_cases l <;>
    norm_num [pauliBasis, inv_sqrt_two_mul, inv_sqrt_two_neg_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem zeroState_trace (l : Fin 3) : (zeroState.m * pauliBasis.op l).trace = ![0, 0, 1] l := by
  unfold zeroState
  rw [pureQubit_trace_mul]
  fin_cases l <;> norm_num [pauliBasis, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Alice's conditional qubit states in the erratum: `|+⟩`, `|-⟩`, `|0⟩`. -/
def erratumRhos : Fin 3 → MState (Fin 2) := ![plusState, minusState, zeroState]

theorem erratum_pauli_traces (b : Fin 3) (l : Fin 3) :
    ((erratumRhos b).m * pauliBasis.op l).trace = ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 1]] b l := by
  fin_cases b <;> simp [erratumRhos, plusState_trace, minusState_trace, zeroState_trace,
    Matrix.cons_val_zero, Matrix.cons_val_one]


theorem sum_ite_one {n : ℕ} (f : Fin n → ℝ) (a : Fin n) :
    (∑ k, (if a = k then 1 else 0) * f k) = f a := by
  simp [Finset.sum_ite_eq]

theorem sum_ite_one_mul {n : ℕ} (f : Fin n → ℝ) (a : Fin n) :
    (∑ k, f k * (if a = k then 1 else 0)) = f a := by
  simp [Finset.sum_ite_eq]

/-- The erratum state in Bob-first ordering: Bob's register is uniformly classical and Alice's
qubit is `|+⟩`, `|-⟩`, `|0⟩` conditioned on it. -/
def erratumStateB : MState (Fin 3 × Fin 2) :=
  cqState (fun _ => 1 / 3) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) erratumRhos

/-- Gell-Mann index of `diag(1,-1,0)`. -/
def gM2 : Fin (3 ^ 2 - 1) := (2 : Fin 8)

/-- Gell-Mann index of `diag(1,1,-2)/√3`. -/
def gM7 : Fin (3 ^ 2 - 1) := (7 : Fin 8)

/-- Pauli index of `X`. -/
def pM0 : Fin (2 ^ 2 - 1) := (0 : Fin 3)

/-- Pauli index of `Z`. -/
def pM2 : Fin (2 ^ 2 - 1) := (2 : Fin 3)

/-- Bob's observables `diag(1,-1,0)` and `diag(1,1,-2)/√3`, i.e. Gell-Mann basis elements. -/
def erratumBs : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := ![gellMannBasis.op gM2, gellMannBasis.op gM7]

/-- Alice's observables `X` and `Z`. -/
def erratumAs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliBasis.op pM0, pauliBasis.op pM2]

theorem erratumBs_herm (x : Fin 2) : (erratumBs x).IsHermitian := by
  fin_cases x <;> exact gellMannBasis.isHermitian _

theorem erratumAs_herm (x : Fin 2) : (erratumAs x).IsHermitian := by
  fin_cases x <;> exact pauliBasis.isHermitian _

theorem erratum_margB (l : Fin 3) :
    margB pauliBasis
      (cqState (fun _ => 1 / 3) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) erratumRhos)
      l = ![0, 0, 1 / 3] l := by
  rw [margB_cqState pauliBasis _ _ _ _ l]
  fin_cases l <;> norm_num [Fin.sum_univ_three, erratum_pauli_traces]

theorem erratum_diag_two (b : Fin 3) : ((gellMannBasis.op gM2) b b : ℂ).re = ![1, -1, 0] b := by
  fin_cases b <;> rfl

theorem erratum_diag_seven (b : Fin 3) :
    ((gellMannBasis.op gM7) b b : ℂ).re =
      ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -2 / Real.sqrt 3] b := by
  fin_cases b <;> rfl

theorem erratum_shat_two_zero :
    shat gellMannBasis pauliBasis erratumStateB gM2 pM0 = 2 / 3 := by
  rw [erratumStateB, shat_cqState_apply, erratum_margB pM0]
  norm_num [Fin.sum_univ_three, erratum_diag_two, erratum_pauli_traces, pM0]

theorem erratum_shat_two_two : shat gellMannBasis pauliBasis erratumStateB gM2 pM2 = 0 := by
  rw [erratumStateB, shat_cqState_apply, erratum_margB pM2]
  norm_num [Fin.sum_univ_three, erratum_diag_two, erratum_pauli_traces, pM2]

theorem erratum_shat_seven_zero : shat gellMannBasis pauliBasis erratumStateB gM7 pM0 = 0 := by
  rw [erratumStateB, shat_cqState_apply, erratum_margB pM0]
  norm_num [Fin.sum_univ_three, erratum_diag_seven, erratum_pauli_traces, pM0]

theorem erratum_shat_seven_two :
    shat gellMannBasis pauliBasis erratumStateB gM7 pM2 = -2 / (3 * Real.sqrt 3) := by
  rw [erratumStateB, shat_cqState_apply, erratum_margB pM2]
  norm_num [Fin.sum_univ_three, erratum_diag_seven, erratum_pauli_traces, pM2]
  have hr : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hr]
  ring

theorem erratum_vecBs_zero (k : Fin 8) : vecMat gellMannBasis erratumBs 0 k = if gM2 = k then 1 else 0 := by
  simp [erratumBs, vecMat, coeff_op, Matrix.cons_val_zero]

theorem erratum_vecBs_one (k : Fin 8) : vecMat gellMannBasis erratumBs 1 k = if gM7 = k then 1 else 0 := by
  simp [erratumBs, vecMat, coeff_op, Matrix.cons_val_one]

theorem erratum_vecAs_zero (l : Fin 3) : vecMat pauliBasis erratumAs 0 l = if pM0 = l then 1 else 0 := by
  simp [erratumAs, vecMat, coeff_op, Matrix.cons_val_zero]

theorem erratum_vecAs_one (l : Fin 3) : vecMat pauliBasis erratumAs 1 l = if pM2 = l then 1 else 0 := by
  simp [erratumAs, vecMat, coeff_op, Matrix.cons_val_one]

theorem erratum_Qmat_00 :
    Qmat gellMannBasis pauliBasis erratumStateB erratumBs erratumAs 0 0 = 2 / 3 := by
  rw [Qmat_apply']
  simp only [erratum_vecBs_zero, erratum_vecAs_zero, sum_ite_one_mul, sum_ite_one,
    erratum_shat_two_zero]

theorem erratum_Qmat_01 :
    Qmat gellMannBasis pauliBasis erratumStateB erratumBs erratumAs 0 1 = 0 := by
  rw [Qmat_apply']
  simp only [erratum_vecBs_zero, erratum_vecAs_one, sum_ite_one_mul, sum_ite_one,
    erratum_shat_two_two]

theorem erratum_Qmat_10 :
    Qmat gellMannBasis pauliBasis erratumStateB erratumBs erratumAs 1 0 = 0 := by
  rw [Qmat_apply']
  simp only [erratum_vecBs_one, erratum_vecAs_zero, sum_ite_one_mul, sum_ite_one,
    erratum_shat_seven_zero]

theorem erratum_Qmat_11 :
    Qmat gellMannBasis pauliBasis erratumStateB erratumBs erratumAs 1 1 = -2 / (3 * Real.sqrt 3) := by
  rw [Qmat_apply']
  simp only [erratum_vecBs_one, erratum_vecAs_one, sum_ite_one_mul, sum_ite_one,
    erratum_shat_seven_two]

/-- In Bob-first ordering the witness equals `-4 / (9 * √3)`. -/
theorem erratum_witness_B :
    witness gellMannBasis pauliBasis erratumStateB erratumBs erratumAs = -4 / (9 * Real.sqrt 3) := by
  unfold witness
  rw [Matrix.det_fin_two, erratum_Qmat_00, erratum_Qmat_11, erratum_Qmat_01, erratum_Qmat_10]
  have hr : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hr]
  ring

/-- The erratum state in Alice-first ordering; it is classical on Bob's side. -/
def erratumState : MState (Fin 2 × Fin 3) :=
  reindexState erratumStateB (Equiv.prodComm (Fin 3) (Fin 2))

/-- **Erratum `e001`**: for `d_A = 2`, `d_B = 3` a state classical on Bob's side can have a
nonzero witness `W = -4 / (9 * √3)`. -/
theorem erratum_e001_bob_classical_witness :
    witness pauliBasis gellMannBasis erratumState erratumAs erratumBs = -4 / (9 * Real.sqrt 3) := by
  unfold witness
  rw [erratumState,
    Qmat_reindex_prodComm pauliBasis gellMannBasis (by norm_num) (by norm_num) _ erratumAs
      erratumBs erratumAs_herm erratumBs_herm,
    Matrix.det_transpose]
  exact erratum_witness_B

theorem erratum_e001_bob_classical_witness_ne_zero :
    witness pauliBasis gellMannBasis erratumState erratumAs erratumBs ≠ 0 := by
  rw [erratum_e001_bob_classical_witness]
  positivity

end Erratum

end QatlibQuantumInformation.Papers.UncharQDWit25
