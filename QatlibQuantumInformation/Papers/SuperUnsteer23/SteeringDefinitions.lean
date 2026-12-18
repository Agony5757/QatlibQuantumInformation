module

public import QatlibQuantumInformation.Papers.SuperUnsteer23.QuantumModel

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Steering, superlocality, super-unsteerability, and Observation 1

Formalizes Definitions 1--5, Eqs. (1)--(9) and (15), and Observation 1 of
Chellasamy Jebarathinam, Debarshi Das, and R. Srikanth,
*Asymmetric One-Sided Semi-Device-Independent Steerability of Quantum Discordant States*,
Phys. Rev. A 108, 042211 (2023), arXiv:2307.09116v4.

The module provides:
* Binary POVM and projective-measurement interfaces together with quantum steering
  assemblages `σ_{a|x} = Tr_A((M_{a|x} ⊗ I) ρ)` (Eq. (1)).
* Assemblage-level LHS decompositions (Definitions 1 and 5, Eqs. (2) and (15)),
  box-level LHV-LHV decompositions (Definition 3, Eqs. (7) and (18)),
  and fixed-measurement LHV-LHS and LHS-LHV decompositions (Definitions 2 and 4,
  Eqs. (3), (9), and (14)).
* The structural implication that non-superunsteerable boxes (in either direction
  when `d_A = d_B`) are not superlocal.
* Both directions of Observation 1: a bipartite box detects one-sided
  semi-device-independent steerability for Bob's fixed measurement if and only if
  it admits no LHV-LHS decomposition with hidden-variable dimension `d_λ ≤ d_A`.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

open scoped BigOperators Matrix ComplexOrder Kronecker

/-- A two-input, two-output POVM `{M_{b|y}}` on Hilbert space `d`. -/
structure BinaryPOVM (d : Type*) [Fintype d] [DecidableEq d] where
  effect : Fin 2 → Fin 2 → HermitianMat d ℂ
  hnonneg : ∀ y b, (effect y b).mat.PosSemidef
  hsum : ∀ y, ∑ b, (effect y b).mat = 1

/-- A two-input, two-output projective measurement `{Π_{b|y}}` on Hilbert space `d`. -/
structure BinaryProjectiveMeas (d : Type*) [Fintype d] [DecidableEq d] extends BinaryPOVM d where
  hidem : ∀ y b, (effect y b).mat * (effect y b).mat = (effect y b).mat

/-- Born trace of a positive semidefinite Hermitian matrix with a mixed state is real. -/
theorem trace_hermitian_mul_state_eq_re {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (ρ : MState d) :
    (A.mat * ρ.m).trace = (((A.mat * ρ.m).trace.re : ℝ) : ℂ) := by
  have h := (HermitianMat.inner_eq_trace_rc A ρ.M).symm
  simpa [HermitianMat.inner_eq_re_trace] using h

/-- Born trace of two Hermitian matrices is real. -/
theorem trace_hermitian_mul_eq_re {d : Type*} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) :
    (A.mat * B.mat).trace = (((A.mat * B.mat).trace.re : ℝ) : ℂ) := by
  have h := (HermitianMat.inner_eq_trace_rc A B).symm
  simpa [HermitianMat.inner_eq_re_trace] using h

/-- Born probability `Tr(M_{b|y} ρ)` of a POVM effect on a mixed state is nonnegative. -/
theorem BinaryPOVM.prob_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (M : BinaryPOVM d) (ρ : MState d) (y b : Fin 2) :
    0 ≤ ((M.effect y b).mat * ρ.m).trace.re := by
  have h := HermitianMat.inner_ge_zero
    (HermitianMat.zero_le_iff.mpr (M.hnonneg y b)) ρ.nonneg
  simpa [HermitianMat.inner_eq_re_trace] using h

/-- Every mixed state has complex matrix trace equal to one. -/
theorem mstate_trace_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : ρ.m.trace = 1 := by
  have htr : ρ.m.trace = ((ρ.m.trace.re : ℝ) : ℂ) := by simp
  have hre : ρ.m.trace.re = 1 := ρ.tr
  rw [htr, hre]
  simp

/-- Born probabilities of a POVM sum to one for every input `y`. -/
theorem BinaryPOVM.prob_sum {d : Type*} [Fintype d] [DecidableEq d]
    (M : BinaryPOVM d) (ρ : MState d) (y : Fin 2) :
    ∑ b, ((M.effect y b).mat * ρ.m).trace.re = 1 := by
  have hsum : ∑ b, ((M.effect y b).mat * ρ.m).trace = (1 : ℂ) := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, M.hsum y, Matrix.one_mul, mstate_trace_eq_one ρ]
  have hre := congrArg Complex.re hsum
  simpa [Complex.re_sum] using hre

/-- An unnormalized steering assemblage `{σ_{a|x}}` on Bob's Hilbert space `dB`
(Sec. "WJD's form of Quantum Steering", Eq. (1)). -/
structure Assemblage (dB : Type*) [Fintype dB] [DecidableEq dB] where
  op : Fin 2 → Fin 2 → HermitianMat dB ℂ
  hnonneg : ∀ x a, (op x a).mat.PosSemidef
  hmarginal : ∀ x, ∑ a, (op x a).mat = ∑ a, (op 0 a).mat
  htrace : (∑ a, (op 0 a).mat).trace = 1

/-- Partial trace over subsystem `A` of `(M ⊗ I) ρ` (Eq. (1)). -/
def partialTraceLeftMul {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (M : Matrix dA dA ℂ) (ρ : Matrix (dA × dB) (dA × dB) ℂ) : Matrix dB dB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a₁, ∑ a₂, M a₁ a₂ * ρ (a₂, b₁) (a₁, b₂)

/-- Partial trace over `A` of `(M ⊗ I) ρ` is Hermitian when `M` is Hermitian. -/
theorem partialTraceLeftMul_isHermitian {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (M : HermitianMat dA ℂ) (ρ : MState (dA × dB)) :
    (partialTraceLeftMul M.mat ρ.m).IsHermitian := by
  ext b₁ b₂
  simp only [Matrix.conjTranspose_apply, partialTraceLeftMul, Matrix.of_apply, star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  have hM : star (M.mat a₂ a₁) = M.mat a₁ a₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ M.H a₁ a₂
  have hρ : star (ρ.m (a₁, b₂) (a₂, b₁)) = ρ.m (a₂, b₁) (a₁, b₂) := by
    simpa [Matrix.conjTranspose_apply] using
      (show ρ.mᴴ (a₂, b₁) (a₁, b₂) = ρ.m (a₂, b₁) (a₁, b₂) from congrFun₂ ρ.M.H (a₂, b₁) (a₁, b₂))
  rw [hM, hρ, mul_comm]

private theorem vecOuter_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    (w : d → ℂ) : (Matrix.of fun i j => w i * star (w j)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

private theorem vecOuter_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    (w : d → ℂ) : (Matrix.of fun i j => w i * star (w j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecOuter_isHermitian w, fun v => ?_⟩
  have hq : star v ⬝ᵥ (Matrix.of fun i j => w i * star (w j)).mulVec v =
      star (∑ j, star (w j) * v j) * (∑ j, star (w j) * v j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hq]
  have hsq : star (∑ j, star (w j) * v j) * (∑ j, star (w j) * v j) =
      ((‖∑ j, star (w j) * v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]
    exact (RCLike.conj_mul _).trans (Complex.ofReal_pow _ _).symm
  rw [hsq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Partial trace over `A` of `(M ⊗ I) ρ` is positive semidefinite when `M` is PSD. -/
theorem partialTraceLeftMul_posSemidef {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (M : HermitianMat dA ℂ) (hM : M.mat.PosSemidef) (ρ : MState (dA × dB)) :
    (partialTraceLeftMul M.mat ρ.m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialTraceLeftMul_isHermitian M ρ, fun w => ?_⟩
  let Pw : Matrix dB dB ℂ := Matrix.of fun i j => w i * star (w j)
  have hPw : Pw.PosSemidef := vecOuter_posSemidef w
  have hK : (M.mat ⊗ₖ Pw).PosSemidef := hM.PosSemidef_kronecker hPw
  let HK : HermitianMat (dA × dB) ℂ := ⟨M.mat ⊗ₖ Pw, hK.isHermitian⟩
  have hge : 0 ≤ ((HK.mat * ρ.m).trace.re : ℝ) := by
    have h := HermitianMat.inner_ge_zero (HermitianMat.zero_le_iff (A := HK) |>.mpr hK) ρ.nonneg
    simpa [HermitianMat.inner_eq_re_trace] using h
  have htr : (HK.mat * ρ.m).trace = star w ⬝ᵥ (partialTraceLeftMul M.mat ρ.m).mulVec w := by
    change ((M.mat ⊗ₖ Pw) * ρ.m).trace = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, dotProduct, Matrix.mulVec, partialTraceLeftMul,
      Matrix.of_apply, Pi.star_apply, Pw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ b₂ : dB, ∑ a₁ : dA, ∑ b₁ : dB, ∑ a₂ : dA,
        M.mat a₁ a₂ * (w b₂ * star (w b₁)) * ρ.m (a₂, b₁) (a₁, b₂)
    · refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
    · trans ∑ b₂ : dB, ∑ b₁ : dB, ∑ a₁ : dA, ∑ a₂ : dA,
          star (w b₁) * (M.mat a₁ a₂ * ρ.m (a₂, b₁) (a₁, b₂) * w b₂)
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => by ring
      · rw [Finset.sum_comm]
  rw [← htr, trace_hermitian_mul_state_eq_re HK ρ]
  exact Complex.zero_le_real.mpr hge

/-- Eq. (1): the quantum steering assemblage `σ_{a|x} = Tr_A((M_{a|x} ⊗ I) ρ)`
induced by a bipartite state `ρ` and Alice's POVM `MA`. -/
def quantumAssemblage {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (ρ : MState (dA × dB)) (MA : BinaryPOVM dA) : Assemblage dB where
  op x a := ⟨partialTraceLeftMul (MA.effect x a).mat ρ.m,
    partialTraceLeftMul_isHermitian (MA.effect x a) ρ⟩
  hnonneg x a := partialTraceLeftMul_posSemidef (MA.effect x a) (MA.hnonneg x a) ρ
  hmarginal x := by
    change (∑ a : Fin 2, partialTraceLeftMul (MA.effect x a).mat ρ.m) =
      ∑ a : Fin 2, partialTraceLeftMul (MA.effect 0 a).mat ρ.m
    ext b₁ b₂
    simp only [Matrix.sum_apply, partialTraceLeftMul, Matrix.of_apply]
    have hsum : ∀ y : Fin 2,
        (∑ a : Fin 2, ∑ a₁ : dA, ∑ a₂ : dA, (MA.effect y a).mat a₁ a₂ * ρ.m (a₂, b₁) (a₁, b₂)) =
          ∑ a₁ : dA, ρ.m (a₁, b₁) (a₁, b₂) := by
      intro y
      rw [Finset.sum_comm]
      trans ∑ a₁ : dA, ∑ a₂ : dA, (∑ a : Fin 2, (MA.effect y a).mat a₁ a₂) * ρ.m (a₂, b₁) (a₁, b₂)
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        have h1 : ∀ a₂ : dA, (∑ a : Fin 2, (MA.effect y a).mat a₁ a₂) =
            (1 : Matrix dA dA ℂ) a₁ a₂ := fun a₂ => by
          simpa [Matrix.sum_apply] using congrFun₂ (MA.hsum y) a₁ a₂
        simp_rw [h1, Matrix.one_apply]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a₂ _ hne
          simp [Ne.symm hne]
        · simp
    rw [hsum x, hsum 0]
  htrace := by
    have hsum : (∑ a : Fin 2, partialTraceLeftMul (MA.effect 0 a).mat ρ.m) =
        Matrix.of fun b₁ b₂ => ∑ a₁ : dA, ρ.m (a₁, b₁) (a₁, b₂) := by
      ext b₁ b₂
      simp only [Matrix.sum_apply, partialTraceLeftMul, Matrix.of_apply]
      rw [Finset.sum_comm]
      trans ∑ a₁ : dA, ∑ a₂ : dA, (∑ a : Fin 2, (MA.effect 0 a).mat a₁ a₂) * ρ.m (a₂, b₁) (a₁, b₂)
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        have h1 : ∀ a₂ : dA, (∑ a : Fin 2, (MA.effect 0 a).mat a₁ a₂) =
            (1 : Matrix dA dA ℂ) a₁ a₂ := fun a₂ => by
          simpa [Matrix.sum_apply] using congrFun₂ (MA.hsum 0) a₁ a₂
        simp_rw [h1, Matrix.one_apply]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a₂ _ hne
          simp [Ne.symm hne]
        · simp
    change (∑ a : Fin 2, partialTraceLeftMul (MA.effect 0 a).mat ρ.m).trace = 1
    rw [hsum]
    have htr : (Matrix.of fun b₁ b₂ => ∑ a₁ : dA, ρ.m (a₁, b₁) (a₁, b₂)).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [htr]
    exact mstate_trace_eq_one ρ

/-- The correlation box `P(ab|xy) = Tr(M_{b|y} σ_{a|x})` produced by measuring
an assemblage `σ` with Bob's POVM `MB` (Definition 2 and Observation 1). -/
def boxOfAssemblage {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σ : Assemblage dB) (MB : BinaryPOVM dB) : Box := fun x y a b =>
  ((MB.effect y b).mat * (σ.op x a).mat).trace.re

/-- The complex Born trace `Tr(M_{b|y} σ_{a|x})` equals the coerced real box entry. -/
theorem boxOfAssemblage_eq_trace {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σ : Assemblage dB) (MB : BinaryPOVM dB) (x y a b : Fin 2) :
    ((MB.effect y b).mat * (σ.op x a).mat).trace =
      ((boxOfAssemblage σ MB x y a b : ℝ) : ℂ) :=
  trace_hermitian_mul_eq_re (MB.effect y b) (σ.op x a)

/-- Measuring a quantum assemblage reproduces the bipartite Born rule
`Tr((M_{a|x} ⊗ N_{b|y}) ρ)`. -/
theorem boxOfAssemblage_quantumAssemblage {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (ρ : MState (dA × dB)) (MA : BinaryPOVM dA) (MB : BinaryPOVM dB) (x y a b : Fin 2) :
    ((boxOfAssemblage (quantumAssemblage ρ MA) MB x y a b : ℝ) : ℂ) =
      (((MA.effect x a).mat ⊗ₖ (MB.effect y b).mat) * ρ.m).trace := by
  rw [← boxOfAssemblage_eq_trace]
  change ((MB.effect y b).mat * partialTraceLeftMul (MA.effect x a).mat ρ.m).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeftMul, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  trans ∑ b₁ : dB, ∑ a₁ : dA, ∑ b₂ : dB, ∑ a₂ : dA,
      (MB.effect y b).mat b₁ b₂ * ((MA.effect x a).mat a₁ a₂ * ρ.m (a₂, b₂) (a₁, b₁))
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring

/-- Definitions 1 and 5 (Eqs. (2) and (15)): an assemblage-level local hidden state
(LHS) decomposition with hidden-variable type `dEll`. -/
structure AssemblageLHSModel {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σ : Assemblage dB) (dEll : Type*) [Fintype dEll] where
  prob : dEll → ℝ
  respA : dEll → Fin 2 → Fin 2 → ℝ
  state : dEll → MState dB
  hprob_nonneg : ∀ ell, 0 ≤ prob ell
  hprob_sum : ∑ ell, prob ell = 1
  hrespA_nonneg : ∀ ell x a, 0 ≤ respA ell x a
  hrespA_sum : ∀ ell x, ∑ a, respA ell x a = 1
  hmodel : ∀ x a,
    (σ.op x a).mat = ∑ ell, ((prob ell * respA ell x a : ℝ) : ℂ) • (state ell).m

/-- Definition 1: Alice demonstrates WJD steerability to Bob iff the assemblage
has no finite-dimensional LHS decomposition (Eq. (2)). -/
def WJDAssemblageSteerable {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σ : Assemblage dB) : Prop :=
  ∀ dEll : ℕ, IsEmpty (AssemblageLHSModel σ (Fin dEll))

/-- Definition 3 (Eqs. (7) and (18)): an LHV-LHV decomposition of a correlation
box with hidden-variable type `dEll` and arbitrary response distributions. -/
structure LHVModel (P : Box) (dEll : Type*) [Fintype dEll] where
  prob : dEll → ℝ
  respA : dEll → Fin 2 → Fin 2 → ℝ
  respB : dEll → Fin 2 → Fin 2 → ℝ
  hprob_nonneg : ∀ ell, 0 ≤ prob ell
  hprob_sum : ∑ ell, prob ell = 1
  hrespA_nonneg : ∀ ell x a, 0 ≤ respA ell x a
  hrespA_sum : ∀ ell x, ∑ a, respA ell x a = 1
  hrespB_nonneg : ∀ ell y b, 0 ≤ respB ell y b
  hrespB_sum : ∀ ell y, ∑ b, respB ell y b = 1
  hmodel : ∀ x y a b, ∑ ell, prob ell * respA ell x a * respB ell y b = P x y a b

/-- Definition 3: superlocality holds iff `P` admits no LHV-LHV decomposition
with hidden-variable dimension `d_λ ≤ min(dA, dB)`. -/
def Superlocal (P : Box) (dA dB : ℕ) : Prop :=
  ∀ dEll : ℕ, dEll ≤ min dA dB → IsEmpty (LHVModel P (Fin dEll))

/-- Definitions 2 and 4 (Eqs. (3) and (9)): an LHV-LHS decomposition of a box `P`
for Bob's fixed measurement `MB` with hidden-variable type `dEll`. -/
structure LHVLSHBoxModel {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) (dEll : Type*) [Fintype dEll] where
  prob : dEll → ℝ
  respA : dEll → Fin 2 → Fin 2 → ℝ
  state : dEll → MState dB
  hprob_nonneg : ∀ ell, 0 ≤ prob ell
  hprob_sum : ∑ ell, prob ell = 1
  hrespA_nonneg : ∀ ell x a, 0 ≤ respA ell x a
  hrespA_sum : ∀ ell x, ∑ a, respA ell x a = 1
  hmodel : ∀ x y a b,
    ∑ ell, ((prob ell * respA ell x a : ℝ) : ℂ) * ((MB.effect y b).mat * (state ell).m).trace =
      ((P x y a b : ℝ) : ℂ)

/-- Reverse direction (Eq. (14)): an LHS-LHV decomposition of a box `P` for
Alice's fixed measurement `MA` with hidden-variable type `dEll`. -/
structure LHSLHVBoxModel {dA : Type*} [Fintype dA] [DecidableEq dA]
    (P : Box) (MA : BinaryPOVM dA) (dEll : Type*) [Fintype dEll] where
  prob : dEll → ℝ
  state : dEll → MState dA
  respB : dEll → Fin 2 → Fin 2 → ℝ
  hprob_nonneg : ∀ ell, 0 ≤ prob ell
  hprob_sum : ∑ ell, prob ell = 1
  hrespB_nonneg : ∀ ell y b, 0 ≤ respB ell y b
  hrespB_sum : ∀ ell y, ∑ b, respB ell y b = 1
  hmodel : ∀ x y a b,
    ∑ ell, ((prob ell : ℝ) : ℂ) * ((MA.effect x a).mat * (state ell).m).trace *
        ((respB ell y b : ℝ) : ℂ) =
      ((P x y a b : ℝ) : ℂ)

/-- Definition 2: a box detects WJD steerability from Alice to Bob for Bob's
measurement `MB` iff it has no finite-dimensional LHV-LHS decomposition. -/
def BoxDetectsWJDSteering {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) : Prop :=
  ∀ dEll : ℕ, IsEmpty (LHVLSHBoxModel P MB (Fin dEll))

/-- Definition 4 (Eq. (9)): super-unsteerability from Alice to Bob holds iff `P`
admits no LHV-LHS decomposition with `d_λ ≤ dA`. -/
def SuperUnsteerableFromA {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) (dA : ℕ) : Prop :=
  ∀ dEll : ℕ, dEll ≤ dA → IsEmpty (LHVLSHBoxModel P MB (Fin dEll))

/-- Reverse super-unsteerability from Bob to Alice: `P` admits no LHS-LHV
decomposition with `d_λ ≤ dB`. -/
def SuperUnsteerableFromB {dA : Type*} [Fintype dA] [DecidableEq dA]
    (P : Box) (MA : BinaryPOVM dA) (dB : ℕ) : Prop :=
  ∀ dEll : ℕ, dEll ≤ dB → IsEmpty (LHSLHVBoxModel P MA (Fin dEll))

/-- Definition 5 (Eq. (15)): Alice demonstrates one-sided semi-device-independent
steerability to Bob iff the assemblage admits no LHS decomposition with `d_λ ≤ dA`. -/
def OneSidedSDISteerable {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σ : Assemblage dB) (dA : ℕ) : Prop :=
  ∀ dEll : ℕ, dEll ≤ dA → IsEmpty (AssemblageLHSModel σ (Fin dEll))

/-- A box detects one-sided semi-device-independent steerability (Observation 1)
for Bob's measurement `MB` if every assemblage realizing `P` under `MB` is
one-sided semi-device-independently steerable. -/
def BoxDetectsOneSidedSDISteering {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) (dA : ℕ) : Prop :=
  ∀ σ : Assemblage dB, boxOfAssemblage σ MB = P → OneSidedSDISteerable σ dA

/-- Every fixed-measurement LHV-LHS model induces an LHV-LHV model with the same
hidden-variable type. -/
def LHVLSHBoxModel.toLHVModel {dB : Type*} [Fintype dB] [DecidableEq dB]
    {P : Box} {MB : BinaryPOVM dB} {dEll : Type*} [Fintype dEll]
    (m : LHVLSHBoxModel P MB dEll) : LHVModel P dEll where
  prob := m.prob
  respA := m.respA
  respB ell y b := ((MB.effect y b).mat * (m.state ell).m).trace.re
  hprob_nonneg := m.hprob_nonneg
  hprob_sum := m.hprob_sum
  hrespA_nonneg := m.hrespA_nonneg
  hrespA_sum := m.hrespA_sum
  hrespB_nonneg ell y b := MB.prob_nonneg (m.state ell) y b
  hrespB_sum ell y := MB.prob_sum (m.state ell) y
  hmodel x y a b := by
    have h := congrArg Complex.re (m.hmodel x y a b)
    have hre : ∀ ell : dEll,
        ((((m.prob ell * m.respA ell x a : ℝ) : ℂ) *
          ((MB.effect y b).mat * (m.state ell).m).trace).re) =
          m.prob ell * m.respA ell x a * ((MB.effect y b).mat * (m.state ell).m).trace.re := by
      intro ell
      rw [trace_hermitian_mul_state_eq_re (MB.effect y b) (m.state ell)]
      simp
    simpa [Complex.re_sum, hre] using h

/-- Every fixed-measurement LHS-LHV model induces an LHV-LHV model with the same
hidden-variable type. -/
def LHSLHVBoxModel.toLHVModel {dA : Type*} [Fintype dA] [DecidableEq dA]
    {P : Box} {MA : BinaryPOVM dA} {dEll : Type*} [Fintype dEll]
    (m : LHSLHVBoxModel P MA dEll) : LHVModel P dEll where
  prob := m.prob
  respA ell x a := ((MA.effect x a).mat * (m.state ell).m).trace.re
  respB := m.respB
  hprob_nonneg := m.hprob_nonneg
  hprob_sum := m.hprob_sum
  hrespA_nonneg ell x a := MA.prob_nonneg (m.state ell) x a
  hrespA_sum ell x := MA.prob_sum (m.state ell) x
  hrespB_nonneg := m.hrespB_nonneg
  hrespB_sum := m.hrespB_sum
  hmodel x y a b := by
    have h := congrArg Complex.re (m.hmodel x y a b)
    have hre : ∀ ell : dEll,
        ((((m.prob ell : ℝ) : ℂ) * ((MA.effect x a).mat * (m.state ell).m).trace *
          ((m.respB ell y b : ℝ) : ℂ)).re) =
          m.prob ell * ((MA.effect x a).mat * (m.state ell).m).trace.re * m.respB ell y b := by
      intro ell
      rw [trace_hermitian_mul_state_eq_re (MA.effect x a) (m.state ell)]
      simp
    simpa [Complex.re_sum, hre] using h

/-- Every fixed-measurement LHV-LHS model yields an instance of the bundled
`LHVLSHModel` structure from `QuantumModel`. -/
def LHVLSHBoxModel.toLHVLSHModel {dB : Type*} [Fintype dB] [DecidableEq dB]
    {P : Box} {MB : BinaryPOVM dB} {dEll : Type*} [Fintype dEll]
    (m : LHVLSHBoxModel P MB dEll) : @LHVLSHModel dB _ _ P dEll _ where
  prob := m.prob
  respA := m.respA
  state := m.state
  proj := MB.effect
  hprob_nonneg := m.hprob_nonneg
  hprob_sum := m.hprob_sum
  hrespA ell x := ⟨m.hrespA_nonneg ell x 0, by simpa [Fin.sum_univ_two] using m.hrespA_sum ell x⟩
  hproj y b := ⟨MB.hnonneg y b, MB.hsum y⟩
  hmodel x y a b := by
    simpa [Complex.ofReal_mul, mul_assoc] using m.hmodel x y a b

/-- Remark after Theorem 1 (p. 4): when `dA ≤ dB`, a box that is not
super-unsteerable from Alice to Bob is not superlocal. -/
theorem not_superlocal_of_not_superUnsteerableFromA {dB : Type*} [Fintype dB] [DecidableEq dB]
    {P : Box} {MB : BinaryPOVM dB} {dA dBdim : ℕ} (hdim : dA ≤ dBdim)
    (h : ¬ SuperUnsteerableFromA P MB dA) : ¬ Superlocal P dA dBdim := by
  intro hsup
  apply h
  intro dEll hd
  have hdmin : dEll ≤ min dA dBdim := le_min hd (le_trans hd hdim)
  exact ⟨fun m => (hsup dEll hdmin).false m.toLHVModel⟩

/-- Symmetric remark after Theorem 1 (p. 4): when `dB ≤ dA`, a box that is not
super-unsteerable from Bob to Alice is not superlocal. -/
theorem not_superlocal_of_not_superUnsteerableFromB {dA : Type*} [Fintype dA] [DecidableEq dA]
    {P : Box} {MA : BinaryPOVM dA} {dAdim dB : ℕ} (hdim : dB ≤ dAdim)
    (h : ¬ SuperUnsteerableFromB P MA dB) : ¬ Superlocal P dAdim dB := by
  intro hsup
  apply h
  intro dEll hd
  have hdmin : dEll ≤ min dAdim dB := le_min (le_trans hd hdim) hd
  exact ⟨fun m => (hsup dEll hdmin).false m.toLHVModel⟩

/-- Observation 1 (forward/soundness direction): an assemblage-level LHS model
with hidden-variable type `dEll` induces, for every Bob POVM `MB`, a box-level
LHV-LHS model with the same `dEll`. -/
def assemblageLHS_to_boxLHVLSH {dB : Type*} [Fintype dB] [DecidableEq dB]
    {σ : Assemblage dB} {dEll : Type*} [Fintype dEll]
    (m : AssemblageLHSModel σ dEll) (MB : BinaryPOVM dB) :
    LHVLSHBoxModel (boxOfAssemblage σ MB) MB dEll where
  prob := m.prob
  respA := m.respA
  state := m.state
  hprob_nonneg := m.hprob_nonneg
  hprob_sum := m.hprob_sum
  hrespA_nonneg := m.hrespA_nonneg
  hrespA_sum := m.hrespA_sum
  hmodel x y a b := by
    rw [← boxOfAssemblage_eq_trace, m.hmodel x a, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun ell _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private theorem smul_state_posSemidef {dB : Type*} [Fintype dB] [DecidableEq dB]
    {c : ℝ} (hc : 0 ≤ c) (ρ : MState dB) :
    (((c : ℝ) : ℂ) • ρ.m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hρ : (starRingEnd ℂ) (ρ.m j i) = ρ.m i j := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        (show ρ.mᴴ i j = ρ.m i j from congrFun₂ ρ.M.H i j)
    rw [hρ, mul_comm]
  · have hq : star w ⬝ᵥ ((((c : ℝ) : ℂ) • ρ.m).mulVec w) =
        ((c : ℝ) : ℂ) * (star w ⬝ᵥ ρ.m.mulVec w) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hq]
    have hρ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 w
    exact mul_nonneg (Complex.zero_le_real.mpr hc) hρ

private theorem sum_posSemidef {dB : Type*} [Fintype dB] [DecidableEq dB]
    {ι : Type*} [Fintype ι] (f : ι → Matrix dB dB ℂ) (hf : ∀ i, (f i).PosSemidef) :
    (∑ i, f i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun₂ (hf i).isHermitian a b
  · have hq : star w ⬝ᵥ (∑ i : ι, f i).mulVec w = ∑ i : ι, star w ⬝ᵥ (f i).mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      trans ∑ a : dB, ∑ i : ι, ∑ b : dB, star (w a) * (f i a b * w b)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    rw [hq]
    exact Finset.sum_nonneg fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hf i)).2 w

/-- Observation 1 (converse/completeness direction): any box-level LHV-LHS model
with hidden-variable type `dEll` constructs an assemblage with an LHS model of
the same hidden-variable type `dEll` that reproduces `P` under `MB`. -/
theorem boxLHVLSH_to_assemblageLHS {dB : Type*} [Fintype dB] [DecidableEq dB]
    {P : Box} {MB : BinaryPOVM dB} {dEll : Type*} [Fintype dEll]
    (m : LHVLSHBoxModel P MB dEll) :
    ∃ (σ : Assemblage dB),
      Nonempty (AssemblageLHSModel σ dEll) ∧ boxOfAssemblage σ MB = P := by
  have hop_psd : ∀ x a,
      (∑ ell, ((m.prob ell * m.respA ell x a : ℝ) : ℂ) • (m.state ell).m).PosSemidef := by
    intro x a
    refine sum_posSemidef _ fun ell => ?_
    exact smul_state_posSemidef (mul_nonneg (m.hprob_nonneg ell) (m.hrespA_nonneg ell x a))
      (m.state ell)
  let σ : Assemblage dB :=
    { op := fun x a =>
        ⟨∑ ell, ((m.prob ell * m.respA ell x a : ℝ) : ℂ) • (m.state ell).m,
          (hop_psd x a).isHermitian⟩
      hnonneg := hop_psd
      hmarginal := by
        intro x
        have hsum : ∀ y : Fin 2,
            (∑ a : Fin 2, ∑ ell : dEll,
              ((m.prob ell * m.respA ell y a : ℝ) : ℂ) • (m.state ell).m) =
              ∑ ell : dEll, ((m.prob ell : ℝ) : ℂ) • (m.state ell).m := by
          intro y
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ell _ => ?_
          rw [← Finset.sum_smul]
          have hcoef : (∑ a : Fin 2, ((m.prob ell * m.respA ell y a : ℝ) : ℂ)) =
              ((m.prob ell : ℝ) : ℂ) := by
            have hr : (∑ a : Fin 2, m.prob ell * m.respA ell y a) = m.prob ell := by
              rw [← Finset.mul_sum, m.hrespA_sum ell y, mul_one]
            exact_mod_cast hr
          rw [hcoef]
        change (∑ a : Fin 2, ∑ ell : dEll,
          ((m.prob ell * m.respA ell x a : ℝ) : ℂ) • (m.state ell).m) =
          ∑ a : Fin 2, ∑ ell : dEll,
            ((m.prob ell * m.respA ell 0 a : ℝ) : ℂ) • (m.state ell).m
        rw [hsum x, hsum 0]
      htrace := by
        have hsum : (∑ a : Fin 2, ∑ ell : dEll,
            ((m.prob ell * m.respA ell 0 a : ℝ) : ℂ) • (m.state ell).m) =
            ∑ ell : dEll, ((m.prob ell : ℝ) : ℂ) • (m.state ell).m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ell _ => ?_
          rw [← Finset.sum_smul]
          have hr : (∑ a : Fin 2, m.prob ell * m.respA ell 0 a) = m.prob ell := by
            rw [← Finset.mul_sum, m.hrespA_sum ell 0, mul_one]
          have hc : (∑ a : Fin 2, ((m.prob ell * m.respA ell 0 a : ℝ) : ℂ)) =
              ((m.prob ell : ℝ) : ℂ) := by exact_mod_cast hr
          rw [hc]
        change (∑ a : Fin 2, ∑ ell : dEll,
          ((m.prob ell * m.respA ell 0 a : ℝ) : ℂ) • (m.state ell).m).trace = 1
        rw [hsum, Matrix.trace_sum]
        have htr : ∀ ell : dEll, (((m.prob ell : ℝ) : ℂ) • (m.state ell).m).trace =
            ((m.prob ell : ℝ) : ℂ) := by
          intro ell
          rw [Matrix.trace_smul, smul_eq_mul, mstate_trace_eq_one (m.state ell), mul_one]
        simp_rw [htr]
        exact_mod_cast m.hprob_sum }
  refine ⟨σ, ⟨{
    prob := m.prob
    respA := m.respA
    state := m.state
    hprob_nonneg := m.hprob_nonneg
    hprob_sum := m.hprob_sum
    hrespA_nonneg := m.hrespA_nonneg
    hrespA_sum := m.hrespA_sum
    hmodel := fun _ _ => rfl
  }⟩, ?_⟩
  funext x y a b
  have htr : ((MB.effect y b).mat * (σ.op x a).mat).trace = ((P x y a b : ℝ) : ℂ) := by
    change ((MB.effect y b).mat *
      ∑ ell, ((m.prob ell * m.respA ell x a : ℝ) : ℂ) • (m.state ell).m).trace = _
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hstep : ∀ ell : dEll,
        ((MB.effect y b).mat *
          (((m.prob ell * m.respA ell x a : ℝ) : ℂ) • (m.state ell).m)).trace =
          ((m.prob ell * m.respA ell x a : ℝ) : ℂ) *
            ((MB.effect y b).mat * (m.state ell).m).trace := by
      intro ell
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hstep]
    exact m.hmodel x y a b
  have hre := congrArg Complex.re htr
  simpa [boxOfAssemblage] using hre

/-- Observation 1 (pp. 5--6): for Bob's fixed POVM `MB`, a bipartite box detects
one-sided semi-device-independent steerability if and only if it admits no
LHV-LHS decomposition with hidden-variable dimension `d_λ ≤ d_A`. -/
theorem observation1_iff {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) (dA : ℕ) :
    BoxDetectsOneSidedSDISteering P MB dA ↔ SuperUnsteerableFromA P MB dA := by
  constructor
  · intro hdet dEll hd
    refine ⟨fun m => ?_⟩
    rcases boxLHVLSH_to_assemblageLHS m with ⟨σ, ⟨mσ⟩, hbox⟩
    exact (hdet σ hbox dEll hd).false mσ
  · intro hsup σ hbox dEll hd
    refine ⟨fun mσ => ?_⟩
    have hm : LHVLSHBoxModel P MB (Fin dEll) := by
      rw [← hbox]
      exact assemblageLHS_to_boxLHVLSH mσ MB
    exact (hsup dEll hd).false hm

/-- Definition 2 (p. 2): for Bob's fixed POVM `MB`, a bipartite box detects WJD
steerability if and only if it admits no finite-dimensional LHV-LHS model. -/
theorem definition2_wjd_iff {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (MB : BinaryPOVM dB) :
    (∀ σ : Assemblage dB, boxOfAssemblage σ MB = P → WJDAssemblageSteerable σ) ↔
      BoxDetectsWJDSteering P MB := by
  constructor
  · intro hdet dEll
    refine ⟨fun m => ?_⟩
    rcases boxLHVLSH_to_assemblageLHS m with ⟨σ, ⟨mσ⟩, hbox⟩
    exact (hdet σ hbox dEll).false mσ
  · intro hbox_wjd σ hbox dEll
    refine ⟨fun mσ => ?_⟩
    have hm : LHVLSHBoxModel P MB (Fin dEll) := by
      rw [← hbox]
      exact assemblageLHS_to_boxLHVLSH mσ MB
    exact (hbox_wjd dEll).false hm

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
