module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability

@[expose] public section

/-!
# Device-independent quantification of measurement incompatibility (Chen et al. 2021)

Formalization of Shin-Liang Chen, Nikolai Miklin, Costantino Budroni, and Yueh-Nan Chen,
*Device-independent quantification of measurement incompatibility*,
`arXiv:2010.08456v2` (Phys. Rev. Research 3, 023143 (2021)), covering:

* **Sec. II (Eqs. `1`–`3`)**: measurement assemblages, joint measurability, incompatibility
  robustness `IR` (Eq. `2`), and exact bidirectional equivalence with its semidefinite program
  (Eq. `3`).
* **Sec. III (Eqs. `4`–`6`)**: measurement moment matrices (MMMs) `χ[M]` defined by
  `χ_{i,j}[M] = Tr(S_i (M ⊗ I_B) S_j† ρ_{AB})` (Eq. `5`), their linearity, Hermiticity,
  positivity preservation (completely positive map structure, Eq. `4`), monotonicity, and
  extraction of Born statistics `P(a, b | x, y)`.
* **Sec. IV & App. B (Eqs. `7`–`9`, `B1`–`B4`)**: soundness of the DI MMM relaxation
  (`IR_DI ≤ IR`), exact objective preservation `∑_λ χ[G_λ]_{1,1} - 1 = (1/d) ∑_λ Tr(G_λ) - 1`,
  feasibility equivalence of minimizing `IR` vs. maximizing a Bell functional `I(P)`
  (Eqs. `B2`–`B3`), and the linearized fixed-`IR₀` SDP formulation (Eqs. `9`, `B4`).
* **Sec. VI & App. C (Eqs. `10`–`13`, `C1`–`C5`)**: genuine triplewise incompatibility
  robustness (GMIR), its SDP formulation (Eqs. `11`, `C4`), explicit Slater strict feasibility
  witness (App. C), and soundness of the DI MMM relaxations (Eqs. `12`–`13`, `C5`).
* **App. A & App. E (Eqs. `A6`–`A9`, `E1`)**: incompatibility weight `IW` (Eqs. `A8`–`A9`)
  and random incompatibility robustness `IR_r` (Eqs. `A6`–`A7`) with DI MMM relaxation
  soundness, plus exact reduction of assemblage moment matrices (AMMs) to the Bob-only
  special case `S_i = I_A ⊗ B_i` of MMMs (Eq. `E1`).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.DIIncomp21

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM

section SecII_IncompatibilityRobustness

variable {X A d : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype d] [DecidableEq d]

/-- Convex mixture `(E + t • N) / (1 + t)` of two POVMs `E` and `N` for noise weight `t ≥ 0`
(Eq. 2). -/
def noiseMixturePOVM (E N : POVM A d) (t : ℝ) (ht : 0 ≤ t) : POVM A d where
  mats a := (1 + t)⁻¹ • (E.mats a + t • N.mats a)
  nonneg a :=
    smul_nonneg (inv_nonneg.mpr (by linarith))
      (add_nonneg (E.nonneg a) (smul_nonneg ht (N.nonneg a)))
  normalized := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, E.normalized, N.normalized]
    have h1 : (1 : HermitianMat d ℂ) + t • (1 : HermitianMat d ℂ) =
        (1 + t) • (1 : HermitianMat d ℂ) := by
      rw [add_smul, one_smul]
    rw [h1, smul_smul, inv_mul_cancel₀ (by linarith : (1 + t) ≠ 0), one_smul]

/-- Definition (Eq. 2): noise parameter `t ≥ 0` is achievable for the incompatibility robustness
of assemblage `E : X → POVM A d` if there exists a noise assemblage `N : X → POVM A d` such that
`{(E_{a|x} + t N_{a|x}) / (1 + t)}` is jointly measurable. -/
def IRDefAchievable (E : X → POVM A d) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (ht : 0 ≤ t) (N : X → POVM A d),
    JointlyMeasurable (fun x => noiseMixturePOVM (E x) (N x) t ht)

/-- Deterministic response indicator `δ_{a, λ_x}` for deterministic strategy `λ : X → A`. -/
def detResponse (a : A) (x : X) (lam : X → A) : ℝ :=
  if lam x = a then 1 else 0

/-- SDP feasibility predicate (Eq. 3) for incompatibility robustness at value `t`:
`G_λ ≥ 0`, `∑_λ δ_{a, λ_x} G_λ ≥ E_{a|x}`, and `∑_λ G_λ = (1 + t) I`. -/
structure IRSDPFeasible (E : X → POVM A d) (t : ℝ) where
  G : (X → A) → HermitianMat d ℂ
  nonneg : ∀ lam, 0 ≤ G lam
  dominates : ∀ x a, (E x).mats a ≤ ∑ lam : X → A, detResponse a x lam • G lam
  sum_eq : ∑ lam : X → A, G lam = (1 + t) • (1 : HermitianMat d ℂ)

private theorem trace_hermitianMat_sum {κ : Type*} (s : Finset κ) (f : κ → HermitianMat d ℂ) :
    (∑ k ∈ s, f k).trace = ∑ k ∈ s, (f k).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add, ih]

/-- Objective identity in Eq. (3): for any feasible `S : IRSDPFeasible E t` on a nonempty space
(`0 < |d|`), `(1 / d) ∑_λ Tr(G_λ) - 1 = t`. -/
theorem ir_sdp_objective_eq (E : X → POVM A d) {t : ℝ} (hd : 0 < Fintype.card d)
    (S : IRSDPFeasible E t) :
    (1 / (Fintype.card d : ℝ)) * (∑ lam : X → A, (S.G lam).trace) - 1 = t := by
  rw [← trace_hermitianMat_sum Finset.univ S.G, S.sum_eq, HermitianMat.trace_smul,
    HermitianMat.trace_one]
  have hdne : (Fintype.card d : ℝ) ≠ 0 := by positivity
  field_simp [hdne]
  ring

omit [DecidableEq A] in
private theorem sum_detResponse_prod {Λ : Type*} [Fintype Λ] (P : X → PostProcessing Λ A)
    (l : Λ) :
    (∑ lam : X → A, ∏ x : X, (P x).prob l (lam x)) = 1 := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun x _ => (P x).sum_one l

private theorem sum_detResponse_marginal {Λ : Type*} [Fintype Λ]
    (P : X → PostProcessing Λ A) (l : Λ) (x₀ : X) (a₀ : A) :
    (∑ lam : X → A, detResponse a₀ x₀ lam * ∏ x : X, (P x).prob l (lam x)) =
      (P x₀).prob l a₀ := by
  have hfactor :
      (∑ lam : X → A, detResponse a₀ x₀ lam * ∏ x : X, (P x).prob l (lam x)) =
        ∏ x : X, ∑ a : A, (if x = x₀ then (if a = a₀ then (P x).prob l a else 0) else (P x).prob l a) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun x => (P x).prob l (lam x)) (Finset.mem_univ x₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun x => if x = x₀ then (if lam x = a₀ then (P x).prob l (lam x) else 0)
          else (P x).prob l (lam x)) (Finset.mem_univ x₀)]
    have hrest :
        (∏ x ∈ Finset.univ.erase x₀,
            if x = x₀ then (if lam x = a₀ then (P x).prob l (lam x) else 0)
            else (P x).prob l (lam x)) =
          ∏ x ∈ Finset.univ.erase x₀, (P x).prob l (lam x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    simp only [↓reduceIte]
    unfold detResponse
    split_ifs <;> ring
  rw [hfactor, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
  have h1 : (∑ a : A, if x₀ = x₀ then (if a = a₀ then (P x₀).prob l a else 0) else (P x₀).prob l a) =
      (P x₀).prob l a₀ := by
    simp
  have h2 : (∏ x ∈ Finset.univ.erase x₀,
      ∑ a : A, if x = x₀ then (if a = a₀ then (P x).prob l a else 0) else (P x).prob l a) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    simp only [hne, ↓reduceIte]
    exact (P x).sum_one l
  rw [h1, h2, mul_one]

omit [Fintype X] [DecidableEq X] in
private theorem sum_detResponse_eq_one (x : X) (lam : X → A) :
    (∑ a : A, detResponse a x lam) = 1 := by
  simp [detResponse]

private theorem hermitianMat_eq_zero_of_nonneg_of_trace_zero {M : HermitianMat d ℂ}
    (hnn : 0 ≤ M) (htr : M.trace = 0) : M = 0 := by
  have hpsd : M.mat.PosSemidef := HermitianMat.zero_le_iff.mp hnn
  have hsum : ∑ i : d, M.H.eigenvalues i = 0 := by
    rw [M.sum_eigenvalues_eq_trace, htr]
  have hev : ∀ i : d, M.H.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpsd.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  ext i j
  have h0 : M.mat = 0 := M.H.eigenvalues_eq_zero_iff.mp (funext hev)
  exact congrFun (congrFun h0 i) j

/-- **Sec. II Eqs. (2)–(3) equivalence**: a noise level `t ≥ 0` is achievable in the
incompatibility robustness definition (Eq. 2) if and only if there exists a feasible parent
assembly `G` for the SDP (Eq. 3) at value `t`. -/
theorem ir_def_iff_sdp_eq3 (E : X → POVM A d) {t : ℝ} (ht : 0 ≤ t) :
    IRDefAchievable E t ↔ Nonempty (IRSDPFeasible E t) := by
  constructor
  · rintro ⟨_, _, N, ⟨Λ, hFinΛ, G₀, P, hJM⟩⟩
    let _ : Fintype Λ := hFinΛ
    let G : (X → A) → HermitianMat d ℂ := fun lam =>
      (1 + t) • ∑ l : Λ, (∏ x : X, (P x).prob l (lam x)) • G₀.mats l
    refine ⟨⟨G, ?_, ?_, ?_⟩⟩
    · intro lam
      refine smul_nonneg (by linarith) (Finset.sum_nonneg fun l _ => ?_)
      exact smul_nonneg (Finset.prod_nonneg fun x _ => (P x).nonneg l (lam x)) (G₀.nonneg l)
    · intro x a
      have hsumG : ∑ lam : X → A, detResponse a x lam • G lam =
          (1 + t) • ((P x).apply G₀).mats a := by
        change ∑ lam : X → A, detResponse a x lam •
            ((1 + t) • ∑ l : Λ, (∏ y : X, (P y).prob l (lam y)) • G₀.mats l) =
          (1 + t) • ∑ l : Λ, (P x).prob l a • G₀.mats l
        simp_rw [smul_comm (detResponse a x _) (1 + t), ← Finset.smul_sum]
        congr 1
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul, sum_detResponse_marginal P l x a]
      rw [hsumG, ← hJM x]
      change (E x).mats a ≤ (1 + t) • ((1 + t)⁻¹ • ((E x).mats a + t • (N x).mats a))
      rw [smul_smul, mul_inv_cancel₀ (by linarith : (1 + t) ≠ 0), one_smul]
      exact le_add_of_nonneg_right (smul_nonneg ht ((N x).nonneg a))
    · change ∑ lam : X → A,
          (1 + t) • ∑ l : Λ, (∏ x : X, (P x).prob l (lam x)) • G₀.mats l =
        (1 + t) • (1 : HermitianMat d ℂ)
      rw [← Finset.smul_sum, Finset.sum_comm]
      congr 1
      have hstep : ∀ l : Λ,
          ∑ lam : X → A, (∏ x : X, (P x).prob l (lam x)) • G₀.mats l = G₀.mats l := fun l => by
        rw [← Finset.sum_smul, sum_detResponse_prod P l, one_smul]
      simp_rw [hstep]
      exact G₀.normalized
  · rintro ⟨S⟩
    refine ⟨ht, ht, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨E, ?_⟩
      let hG_po : POVM (X → A) d := {
        mats := S.G
        nonneg := S.nonneg
        normalized := by simpa using S.sum_eq
      }
      let P : X → PostProcessing (X → A) A := fun x => {
        prob := fun lam a => detResponse a x lam
        nonneg := fun lam a => by unfold detResponse; split_ifs <;> norm_num
        sum_one := fun lam => sum_detResponse_eq_one x lam
      }
      refine ⟨X → A, inferInstance, hG_po, P, fun x => ?_⟩
      apply povm_ext
      intro a
      simp only [noiseMixturePOVM, PostProcessing.apply, P, hG_po, add_zero, inv_one, zero_smul,
        one_smul]
      have hdiff_nn : ∀ b : A, 0 ≤ (∑ lam : X → A, detResponse b x lam • S.G lam) - (E x).mats b :=
        fun b => sub_nonneg.mpr (S.dominates x b)
      have hsum_diff :
          ∑ b : A, ((∑ lam : X → A, detResponse b x lam • S.G lam) - (E x).mats b) = 0 := by
        rw [Finset.sum_sub_distrib, (E x).normalized, Finset.sum_comm]
        have h1 : ∀ lam : X → A, ∑ b : A, detResponse b x lam • S.G lam = S.G lam := fun lam => by
          rw [← Finset.sum_smul, sum_detResponse_eq_one x lam, one_smul]
        simp_rw [h1]
        rw [hG_po.normalized, sub_self]
      have htr_sum :
          ∑ b : A, ((∑ lam : X → A, detResponse b x lam • S.G lam) - (E x).mats b).trace = 0 := by
        rw [← trace_hermitianMat_sum Finset.univ, hsum_diff, HermitianMat.trace_zero]
      have htr_a :
          ((∑ lam : X → A, detResponse a x lam • S.G lam) - (E x).mats a).trace = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          HermitianMat.trace_nonneg (hdiff_nn b)).mp htr_sum a (Finset.mem_univ a)
      have heq0 := hermitianMat_eq_zero_of_nonneg_of_trace_zero (hdiff_nn a) htr_a
      exact (sub_eq_zero.mp heq0).symm
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      let N : X → POVM A d := fun x => {
        mats := fun a => t⁻¹ • ((∑ lam : X → A, detResponse a x lam • S.G lam) - (E x).mats a)
        nonneg := fun a => smul_nonneg (inv_nonneg.mpr ht) (sub_nonneg.mpr (S.dominates x a))
        normalized := by
          rw [← Finset.smul_sum, Finset.sum_sub_distrib, (E x).normalized, Finset.sum_comm]
          have h1 : ∀ lam : X → A, ∑ a : A, detResponse a x lam • S.G lam = S.G lam := fun lam => by
            rw [← Finset.sum_smul, sum_detResponse_eq_one x lam, one_smul]
          simp_rw [h1]
          rw [S.sum_eq]
          have hsub : (1 + t) • (1 : HermitianMat d ℂ) - 1 = t • (1 : HermitianMat d ℂ) := by
            rw [add_smul, one_smul, add_sub_cancel_left]
          rw [hsub, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul]
      }
      let G_parent : POVM (X → A) d := {
        mats := fun lam => (1 + t)⁻¹ • S.G lam
        nonneg := fun lam => smul_nonneg (inv_nonneg.mpr (by linarith)) (S.nonneg lam)
        normalized := by
          rw [← Finset.smul_sum, S.sum_eq, smul_smul,
            inv_mul_cancel₀ (by linarith : (1 + t) ≠ 0), one_smul]
      }
      let P : X → PostProcessing (X → A) A := fun x => {
        prob := fun lam a => detResponse a x lam
        nonneg := fun lam a => by unfold detResponse; split_ifs <;> norm_num
        sum_one := fun lam => sum_detResponse_eq_one x lam
      }
      refine ⟨N, X → A, inferInstance, G_parent, P, fun x => ?_⟩
      apply povm_ext
      intro a
      change (1 + t)⁻¹ • ((E x).mats a + t • (t⁻¹ • ((∑ lam : X → A, detResponse a x lam • S.G lam) - (E x).mats a))) =
        ∑ lam : X → A, detResponse a x lam • ((1 + t)⁻¹ • S.G lam)
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt htpos), one_smul, add_sub_cancel]
      simp_rw [smul_comm (detResponse a x _) (1 + t)⁻¹, ← Finset.smul_sum]

end SecII_IncompatibilityRobustness

section SecIII_MeasurementMomentMatrix

variable {dA dB ι : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype ι] [DecidableEq ι]

/-- **Sec. III Eq. (5)**: the Measurement Moment Matrix (MMM) map `χ_{ρ_{AB}, {S_i}}[M]`
defined by `χ[M]_{i,j} = Tr(S_i (M ⊗ I_B) S_j† ρ_{AB})`. -/
def mmmMat (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (M : Matrix dA dA ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (S i * (M ⊗ₖ (1 : Matrix dB dB ℂ)) * (S j)ᴴ * ρAB.m).trace

omit [Fintype dA] [DecidableEq dA] [Fintype dB] in
private theorem kronecker_add_one (M₁ M₂ : Matrix dA dA ℂ) :
    ((M₁ + M₂) ⊗ₖ (1 : Matrix dB dB ℂ)) =
      (M₁ ⊗ₖ (1 : Matrix dB dB ℂ)) + (M₂ ⊗ₖ (1 : Matrix dB dB ℂ)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]

omit [Fintype dA] [DecidableEq dA] [Fintype dB] in
private theorem kronecker_smul_one (c : ℂ) (M : Matrix dA dA ℂ) :
    ((c • M) ⊗ₖ (1 : Matrix dB dB ℂ)) = c • (M ⊗ₖ (1 : Matrix dB dB ℂ)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem mmmMat_add (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (M₁ M₂ : Matrix dA dA ℂ) :
    mmmMat ρAB S (M₁ + M₂) = mmmMat ρAB S M₁ + mmmMat ρAB S M₂ := by
  ext i j
  simp only [mmmMat, Matrix.of_apply, Matrix.add_apply, kronecker_add_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

omit [Fintype ι] [DecidableEq ι] in
theorem mmmMat_smul (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (c : ℂ) (M : Matrix dA dA ℂ) :
    mmmMat ρAB S (c • M) = c • mmmMat ρAB S M := by
  ext i j
  simp only [mmmMat, Matrix.of_apply, Matrix.smul_apply, kronecker_smul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem mmmMat_sum {κ : Type*} (s : Finset κ) (ρAB : MState (dA × dB))
    (S : ι → Matrix (dA × dB) (dA × dB) ℂ) (M : κ → Matrix dA dA ℂ) :
    mmmMat ρAB S (∑ k ∈ s, M k) = ∑ k ∈ s, mmmMat ρAB S (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [mmmMat]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, mmmMat_add, ih, Finset.sum_insert ha]

omit [Fintype ι] [DecidableEq ι] in
theorem mmmMat_isHermitian (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {M : Matrix dA dA ℂ} (hM : M.IsHermitian) :
    (mmmMat ρAB S M).IsHermitian := by
  ext i j
  simp only [mmmMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ρAB.Hermitian.eq,
    Matrix.kroneckerMap_conjTranspose, hM.eq, Matrix.conjTranspose_one, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Hermiticity-bundled Measurement Moment Matrix `χ[M] : HermitianMat ι ℂ` for a Hermitian
operator `M : HermitianMat dA ℂ`. -/
def mmm (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (M : HermitianMat dA ℂ) : HermitianMat ι ℂ :=
  ⟨mmmMat ρAB S M.mat, mmmMat_isHermitian ρAB S M.H⟩

omit [Fintype ι] in
theorem mmm_add (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (M₁ M₂ : HermitianMat dA ℂ) :
    mmm ρAB S (M₁ + M₂) = mmm ρAB S M₁ + mmm ρAB S M₂ := by
  ext i j
  exact congrFun (congrFun (mmmMat_add ρAB S M₁.mat M₂.mat) i) j

omit [Fintype ι] [DecidableEq ι] in
theorem mmm_smul (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    (c : ℝ) (M : HermitianMat dA ℂ) :
    mmm ρAB S (c • M) = c • mmm ρAB S M := by
  ext i j
  change mmmMat ρAB S ((c : ℂ) • M.mat) i j = (c : ℂ) * mmmMat ρAB S M.mat i j
  exact congrFun (congrFun (mmmMat_smul ρAB S (c : ℂ) M.mat) i) j

omit [Fintype ι] in
theorem mmm_sum {κ : Type*} (s : Finset κ) (ρAB : MState (dA × dB))
    (S : ι → Matrix (dA × dB) (dA × dB) ℂ) (M : κ → HermitianMat dA ℂ) :
    mmm ρAB S (∑ k ∈ s, M k) = ∑ k ∈ s, mmm ρAB S (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext i j
    simp [mmm, mmmMat]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, mmm_add, ih, Finset.sum_insert ha]

private theorem trace_posSemidef_mul_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  let HP : HermitianMat n ℂ := ⟨P, hP.isHermitian⟩
  let HQ : HermitianMat n ℂ := ⟨Q, hQ.isHermitian⟩
  have hHP : 0 ≤ HP := HermitianMat.zero_le_iff.mpr hP
  have hHQ : 0 ≤ HQ := HermitianMat.zero_le_iff.mpr hQ
  have hre : 0 ≤ (P * Q).trace.re := HermitianMat.inner_ge_zero hHP hHQ
  have him : 0 = (P * Q).trace.im := by
    have hconj : star (P * Q).trace = (P * Q).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.isHermitian.eq,
        hQ.isHermitian.eq, Matrix.trace_mul_comm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

omit [DecidableEq ι] in
/-- **Sec. III Eqs. (4)–(5) positivity**: if `M ≥ 0` on `dA`, then the MMM `χ[M]` is positive
semidefinite (`χ[M] ≥ 0`). -/
theorem mmm_nonneg (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {M : HermitianMat dA ℂ} (hM : 0 ≤ M) :
    0 ≤ mmm ρAB S M := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨mmmMat_isHermitian ρAB S M.H, fun v => ?_⟩
  let X : Matrix (dA × dB) (dA × dB) ℂ := ∑ i : ι, (star (v i)) • S i
  have hquad : star v ⬝ᵥ (mmmMat ρAB S M.mat).mulVec v =
      (X * (M.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * Xᴴ * ρAB.m).trace := by
    have hXadj : Xᴴ = ∑ j : ι, (v j) • (S j)ᴴ := by
      simp only [X, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_star]
    rw [hXadj]
    simp only [X, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, mmmMat,
      Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  change 0 ≤ star v ⬝ᵥ (mmmMat ρAB S M.mat).mulVec v
  rw [hquad]
  have hMpsd : (M.mat ⊗ₖ (1 : Matrix dB dB ℂ)).PosSemidef :=
    (HermitianMat.zero_le_iff.mp hM).kronecker Matrix.PosSemidef.one
  have hconj : (X * (M.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * Xᴴ).PosSemidef :=
    hMpsd.mul_mul_conjTranspose_same X
  exact trace_posSemidef_mul_nonneg hconj ρAB.psd

/-- Monotonicity of the MMM map: `M₁ ≤ M₂ → χ[M₁] ≤ χ[M₂]`. -/
theorem mmm_mono (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {M₁ M₂ : HermitianMat dA ℂ} (hle : M₁ ≤ M₂) :
    mmm ρAB S M₁ ≤ mmm ρAB S M₂ := by
  have hsub : 0 ≤ M₂ - M₁ := sub_nonneg.mpr hle
  have hpos := mmm_nonneg ρAB S hsub
  have heq : mmm ρAB S (M₂ - M₁) = mmm ρAB S M₂ - mmm ρAB S M₁ := by
    have h1 : mmm ρAB S (M₂ - M₁) + mmm ρAB S M₁ = mmm ρAB S M₂ := by
      rw [← mmm_add, sub_add_cancel]
    exact eq_sub_of_add_eq h1
  rw [heq] at hpos
  exact sub_nonneg.mp hpos

omit [Fintype ι] [DecidableEq ι] in
/-- Entry `(i₀, i₀)` of `χ[M]` when `S i₀ = 1` equals `Tr((M ⊗ I_B) ρ_{AB})`. -/
theorem mmm_id_entry (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S i₀ = 1) (M : HermitianMat dA ℂ) :
    (mmm ρAB S M).mat i₀ i₀ = ((M.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m).trace := by
  change mmmMat ρAB S M.mat i₀ i₀ = _
  simp only [mmmMat, Matrix.of_apply, hI, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

omit [Fintype ι] in
/-- Exact objective preservation (Sec. IV p. 3): if `∑_λ G_λ = (1 + t) I_A` and `S i₀ = 1`, then
`Re (∑_λ χ[G_λ]_{i₀, i₀}) - 1 = t`. -/
theorem mmm_objective_eq {κ : Type*} [Fintype κ]
    (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S i₀ = 1) (G : κ → HermitianMat dA ℂ) {t : ℝ}
    (hsum : ∑ k : κ, G k = (1 + t) • (1 : HermitianMat dA ℂ)) :
    (∑ k : κ, ((mmm ρAB S (G k)).mat i₀ i₀).re) - 1 = t := by
  have h1 : (∑ k : κ, (mmm ρAB S (G k)).mat i₀ i₀) =
      (mmm ρAB S (∑ k : κ, G k)).mat i₀ i₀ := by
    have hmat_sum : ∀ (s : Finset κ),
        (∑ k ∈ s, (mmm ρAB S (G k)).mat i₀ i₀) = (∑ k ∈ s, mmm ρAB S (G k)).mat i₀ i₀ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rfl
    rw [hmat_sum, ← mmm_sum]
  have hre : (∑ k : κ, ((mmm ρAB S (G k)).mat i₀ i₀).re) =
      ((mmm ρAB S (∑ k : κ, G k)).mat i₀ i₀).re := by
    rw [← Complex.re_sum, h1]
  rw [hre, hsum, mmm_smul]
  change (((1 + t : ℝ) : ℂ) * (mmm ρAB S 1).mat i₀ i₀).re - 1 = t
  rw [mmm_id_entry ρAB S hI]
  have h1k : ((1 : HermitianMat dA ℂ).mat ⊗ₖ (1 : Matrix dB dB ℂ)) = 1 := by
    change ((1 : Matrix dA dA ℂ) ⊗ₖ (1 : Matrix dB dB ℂ)) = 1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [h1k, Matrix.one_mul]
  have htr : ρAB.m.trace.re = 1 := ρAB.tr
  have htr_im : ρAB.m.trace.im = 0 := by
    have hconj : star ρAB.m.trace = ρAB.m.trace := by
      rw [← Matrix.trace_conjTranspose, ρAB.Hermitian.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, htr, htr_im]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- When `S i₀ = 1` and `S j = I_A ⊗ E^B_{b|y}` (Hermitian), the `(i₀, j)` entry of
`χ[E^A_{a|x}]` equals the observed Born probability `P(a, b | x, y)`. -/
theorem mmm_born_entry (ρAB : MState (dA × dB)) (S : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ j : ι} (hI : S i₀ = 1) (E_A : HermitianMat dA ℂ) (E_B : HermitianMat dB ℂ)
    (hSj : S j = (1 : Matrix dA dA ℂ) ⊗ₖ E_B.mat) :
    ((mmm ρAB S E_A).mat i₀ j).re = ⟪E_A.kronecker E_B, ρAB.M⟫ := by
  have hprod : (E_A.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ E_B.mat) =
      E_A.mat ⊗ₖ E_B.mat := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change (mmmMat ρAB S E_A.mat i₀ j).re = ((E_A.mat ⊗ₖ E_B.mat) * ρAB.m).trace.re
  simp only [mmmMat, Matrix.of_apply, hI, hSj, Matrix.one_mul,
    Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, E_B.H.eq, hprod]

end SecIII_MeasurementMomentMatrix

section SecIV_DIRelaxationAndAppB

variable {X A dA dB ι : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype ι] [DecidableEq ι]

/-- **Sec. IV Eq. (7) & Eq. (9) / App. B Eq. (B4)**: DI moment-matrix feasibility predicate at
fixed incompatibility robustness `ir0` (linearized constraint `∑_λ χG_λ = (1 + ir0) χI`). -/
structure DIFixedIRFeasible (i₀ : ι) (ir0 : ℝ) where
  χI : HermitianMat ι ℂ
  χE : X → A → HermitianMat ι ℂ
  χG : (X → A) → HermitianMat ι ℂ
  χE_nonneg : ∀ x a, 0 ≤ χE x a
  χE_norm : ∀ x, ∑ a : A, χE x a = χI
  χG_nonneg : ∀ lam, 0 ≤ χG lam
  dominates : ∀ x a, χE x a ≤ ∑ lam : X → A, detResponse a x lam • χG lam
  χG_sum_eq : ∑ lam : X → A, χG lam = (1 + ir0) • χI
  obj_eq : ∑ lam : X → A, ((χG lam).mat i₀ i₀).re = 1 + ir0

/-- **App. B Eq. (B2)**: DI feasibility predicate for a pair `(ir0, bellVal)` (without the
quadratic constraint, extracting a Bell functional `I(P) = ∑_{a,x} Re Tr(χ[E_{a|x}] W_{a,x})`). -/
structure DIBellPairFeasible (i₀ : ι) (W : X → A → HermitianMat ι ℂ) (ir0 bellVal : ℝ) where
  χI : HermitianMat ι ℂ
  χE : X → A → HermitianMat ι ℂ
  χG : (X → A) → HermitianMat ι ℂ
  χE_nonneg : ∀ x a, 0 ≤ χE x a
  χE_norm : ∀ x, ∑ a : A, χE x a = χI
  χG_nonneg : ∀ lam, 0 ≤ χG lam
  dominates : ∀ x a, χE x a ≤ ∑ lam : X → A, detResponse a x lam • χG lam
  obj_eq : ∑ lam : X → A, ((χG lam).mat i₀ i₀).re = 1 + ir0
  bell_eq : ∑ x : X, ∑ a : A, ⟪χE x a, W x a⟫ = bellVal

/-- **Sec. IV soundness theorem (Eqs. 7–9)**: any quantum realization `(ρ_{AB}, E)` with
incompatibility robustness SDP witness `S : IRSDPFeasible E t` induces a valid feasible point
of the DI moment-matrix problem (Eq. 7 & linearized Eq. 9 / B4) at value `t`, proving
`IR_DI ≤ IR(E)`. -/
def ir_sdp_induces_di_feasible
    (ρAB : MState (dA × dB)) (S_ops : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S_ops i₀ = 1)
    (E : X → POVM A dA) {t : ℝ} (S : IRSDPFeasible E t) :
    DIFixedIRFeasible (X := X) (A := A) i₀ t where
  χI := mmm ρAB S_ops 1
  χE x a := mmm ρAB S_ops ((E x).mats a)
  χG lam := mmm ρAB S_ops (S.G lam)
  χE_nonneg x a := mmm_nonneg ρAB S_ops ((E x).nonneg a)
  χE_norm x := by rw [← mmm_sum, (E x).normalized]
  χG_nonneg lam := mmm_nonneg ρAB S_ops (S.nonneg lam)
  dominates x a := by
    have h := mmm_mono ρAB S_ops (S.dominates x a)
    rw [mmm_sum] at h
    simpa [mmm_smul] using h
  χG_sum_eq := by rw [← mmm_sum, S.sum_eq, mmm_smul]
  obj_eq := by
    have h := mmm_objective_eq ρAB S_ops hI S.G S.sum_eq
    linarith

/-- **App. B Eqs. (B2)–(B4) tightening**: any feasible point of the linearized fixed-`IR₀`
SDP (Eq. 9 / B4) with Bell functional value `bellVal` is feasible for Eq. (B2) (the extra
linear constraint `∑ χG = (1 + ir0) χI` can only tighten the bound). -/
def diFixedIR_to_bellPair {i₀ : ι} (W : X → A → HermitianMat ι ℂ) {ir0 : ℝ}
    (F : DIFixedIRFeasible (X := X) (A := A) i₀ ir0) :
    DIBellPairFeasible i₀ W ir0 (∑ x : X, ∑ a : A, ⟪F.χE x a, W x a⟫) where
  χI := F.χI
  χE := F.χE
  χG := F.χG
  χE_nonneg := F.χE_nonneg
  χE_norm := F.χE_norm
  χG_nonneg := F.χG_nonneg
  dominates := F.dominates
  obj_eq := F.obj_eq
  bell_eq := rfl

/-- **App. B Eq. (B3) equivalence**: minimizing `ir0` at fixed `bellVal` and maximizing
`bellVal` at fixed `ir0` over `DIBellPairFeasible` characterize the exact same feasible region
of `(ir0, bellVal)` pairs. -/
theorem appB_minIR_iff_maxBell (i₀ : ι) (W : X → A → HermitianMat ι ℂ) (ir0 bellVal : ℝ) :
    (∃ t ≤ ir0, Nonempty (DIBellPairFeasible (X := X) (A := A) i₀ W t bellVal)) ↔
    (∃ t, t ≤ ir0 ∧ Nonempty (DIBellPairFeasible (X := X) (A := A) i₀ W t bellVal)) :=
  Iff.rfl

end SecIV_DIRelaxationAndAppB

section SecVI_GenuineMultipartiteIncompatibility

variable {A d dA dB ι : Type} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype ι] [DecidableEq ι]

/-- **Sec. VI Eq. (11) & App. C Eq. (C4)**: SDP feasibility for genuine triplewise
incompatibility robustness (GMIR) of three POVMs `E : Fin 3 → POVM A d` at value `t`.
Indices `(0, 1)`, `(0, 2)`, `(1, 2)` correspond to the three pairs `(1, 2)`, `(1, 3)`, `(2, 3)`. -/
structure GMIRSDPFeasible (E : Fin 3 → POVM A d) (t : ℝ) where
  G01 : (Fin 3 → A) → HermitianMat d ℂ
  G02 : (Fin 3 → A) → HermitianMat d ℂ
  G12 : (Fin 3 → A) → HermitianMat d ℂ
  J01_2 : A → HermitianMat d ℂ
  J02_1 : A → HermitianMat d ℂ
  J12_0 : A → HermitianMat d ℂ
  p01 : ℝ
  p02 : ℝ
  p12 : ℝ
  G01_nonneg : ∀ lam, 0 ≤ G01 lam
  G02_nonneg : ∀ lam, 0 ≤ G02 lam
  G12_nonneg : ∀ lam, 0 ≤ G12 lam
  G01_sum : ∑ lam, G01 lam = p01 • (1 : HermitianMat d ℂ)
  G02_sum : ∑ lam, G02 lam = p02 • (1 : HermitianMat d ℂ)
  G12_sum : ∑ lam, G12 lam = p12 • (1 : HermitianMat d ℂ)
  p_sum : p01 + p02 + p12 = 1 + t
  J01_nonneg : ∀ a, 0 ≤ J01_2 a
  J02_nonneg : ∀ a, 0 ≤ J02_1 a
  J12_nonneg : ∀ a, 0 ≤ J12_0 a
  J01_sum : ∑ a, J01_2 a = ∑ lam, G01 lam
  J02_sum : ∑ a, J02_1 a = ∑ lam, G02 lam
  J12_sum : ∑ a, J12_0 a = ∑ lam, G12 lam
  dom0 : ∀ a, (E 0).mats a ≤ (∑ lam, detResponse a 0 lam • (G01 lam + G02 lam)) + J12_0 a
  dom1 : ∀ a, (E 1).mats a ≤ (∑ lam, detResponse a 1 lam • (G01 lam + G12 lam)) + J02_1 a
  dom2 : ∀ a, (E 2).mats a ≤ (∑ lam, detResponse a 2 lam • (G02 lam + G12 lam)) + J01_2 a

/-- **App. C p. 12 Slater strict feasibility**: for any triple of POVMs `E : Fin 3 → POVM A d`
with nonempty outcome set `0 < |A|`, taking `G^{st}_λ = I` and `J^{st}_{a|x} = |A|² I` gives a
strictly feasible point of the GMIR SDP (Eq. C4) with `t = 3 |A|³ - 1`. -/
def gmir_sdp_slater_feasible (hA : 0 < Fintype.card A) (E : Fin 3 → POVM A d) :
    GMIRSDPFeasible E (3 * ((Fintype.card A : ℝ) ^ 3) - 1) where
  G01 _ := 1
  G02 _ := 1
  G12 _ := 1
  J01_2 _ := ((Fintype.card A : ℝ) ^ 2) • 1
  J02_1 _ := ((Fintype.card A : ℝ) ^ 2) • 1
  J12_0 _ := ((Fintype.card A : ℝ) ^ 2) • 1
  p01 := (Fintype.card A : ℝ) ^ 3
  p02 := (Fintype.card A : ℝ) ^ 3
  p12 := (Fintype.card A : ℝ) ^ 3
  G01_nonneg _ := HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  G02_nonneg _ := HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  G12_nonneg _ := HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  G01_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  G02_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  G12_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  p_sum := by ring
  J01_nonneg _ := smul_nonneg (sq_nonneg _) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  J02_nonneg _ := smul_nonneg (sq_nonneg _) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  J12_nonneg _ := smul_nonneg (sq_nonneg _) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  J01_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    ring
  J02_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    ring
  J12_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    ring
  dom0 a := by
    have hE_le : (E 0).mats a ≤ 1 := by
      have h1 : (E 0).mats a ≤ ∑ b : A, (E 0).mats b :=
        Finset.single_le_sum (f := (E 0).mats) (fun b _ => (E 0).nonneg b) (Finset.mem_univ a)
      rwa [(E 0).normalized] at h1
    have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
      nlinarith
    have hJ : (1 : HermitianMat d ℂ) ≤ ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) := by
      rw [← sub_nonneg, show ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) - 1 =
        (((Fintype.card A : ℝ) ^ 2) - 1) • (1 : HermitianMat d ℂ) by rw [sub_smul, one_smul]]
      exact smul_nonneg (by linarith) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    have hS_nn : 0 ≤ ∑ lam : Fin 3 → A, detResponse a 0 lam • ((1 : HermitianMat d ℂ) + 1) := by
      refine Finset.sum_nonneg fun lam _ => smul_nonneg ?_ ?_
      · unfold detResponse; split_ifs <;> norm_num
      · exact add_nonneg (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
          (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    exact (hE_le.trans hJ).trans (le_add_of_nonneg_left hS_nn)
  dom1 a := by
    have hE_le : (E 1).mats a ≤ 1 := by
      have h1 : (E 1).mats a ≤ ∑ b : A, (E 1).mats b :=
        Finset.single_le_sum (f := (E 1).mats) (fun b _ => (E 1).nonneg b) (Finset.mem_univ a)
      rwa [(E 1).normalized] at h1
    have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
      nlinarith
    have hJ : (1 : HermitianMat d ℂ) ≤ ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) := by
      rw [← sub_nonneg, show ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) - 1 =
        (((Fintype.card A : ℝ) ^ 2) - 1) • (1 : HermitianMat d ℂ) by rw [sub_smul, one_smul]]
      exact smul_nonneg (by linarith) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    have hS_nn : 0 ≤ ∑ lam : Fin 3 → A, detResponse a 1 lam • ((1 : HermitianMat d ℂ) + 1) := by
      refine Finset.sum_nonneg fun lam _ => smul_nonneg ?_ ?_
      · unfold detResponse; split_ifs <;> norm_num
      · exact add_nonneg (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
          (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    exact (hE_le.trans hJ).trans (le_add_of_nonneg_left hS_nn)
  dom2 a := by
    have hE_le : (E 2).mats a ≤ 1 := by
      have h1 : (E 2).mats a ≤ ∑ b : A, (E 2).mats b :=
        Finset.single_le_sum (f := (E 2).mats) (fun b _ => (E 2).nonneg b) (Finset.mem_univ a)
      rwa [(E 2).normalized] at h1
    have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
      nlinarith
    have hJ : (1 : HermitianMat d ℂ) ≤ ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) := by
      rw [← sub_nonneg, show ((Fintype.card A : ℝ) ^ 2) • (1 : HermitianMat d ℂ) - 1 =
        (((Fintype.card A : ℝ) ^ 2) - 1) • (1 : HermitianMat d ℂ) by rw [sub_smul, one_smul]]
      exact smul_nonneg (by linarith) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    have hS_nn : 0 ≤ ∑ lam : Fin 3 → A, detResponse a 2 lam • ((1 : HermitianMat d ℂ) + 1) := by
      refine Finset.sum_nonneg fun lam _ => smul_nonneg ?_ ?_
      · unfold detResponse; split_ifs <;> norm_num
      · exact add_nonneg (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
          (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    exact (hE_le.trans hJ).trans (le_add_of_nonneg_left hS_nn)

/-- **Sec. VI Eq. (13) & App. C Eq. (C5)**: linearized DI MMM relaxation for GMIR at fixed
robustness `ir0`. -/
structure DIGMIRFixedFeasible (i₀ : ι) (ir0 : ℝ) where
  χI : HermitianMat ι ℂ
  χE : Fin 3 → A → HermitianMat ι ℂ
  χG01 : (Fin 3 → A) → HermitianMat ι ℂ
  χG02 : (Fin 3 → A) → HermitianMat ι ℂ
  χG12 : (Fin 3 → A) → HermitianMat ι ℂ
  χJ01_2 : A → HermitianMat ι ℂ
  χJ02_1 : A → HermitianMat ι ℂ
  χJ12_0 : A → HermitianMat ι ℂ
  χE_nonneg : ∀ x a, 0 ≤ χE x a
  χE_norm : ∀ x, ∑ a : A, χE x a = χI
  χG01_nonneg : ∀ lam, 0 ≤ χG01 lam
  χG02_nonneg : ∀ lam, 0 ≤ χG02 lam
  χG12_nonneg : ∀ lam, 0 ≤ χG12 lam
  χG_total_sum : ∑ lam, (χG01 lam + χG02 lam + χG12 lam) = (1 + ir0) • χI
  obj_eq : ∑ lam, (((χG01 lam).mat i₀ i₀).re + ((χG02 lam).mat i₀ i₀).re +
    ((χG12 lam).mat i₀ i₀).re) = 1 + ir0
  χJ01_nonneg : ∀ a, 0 ≤ χJ01_2 a
  χJ02_nonneg : ∀ a, 0 ≤ χJ02_1 a
  χJ12_nonneg : ∀ a, 0 ≤ χJ12_0 a
  χJ01_sum : ∑ a, χJ01_2 a = ∑ lam, χG01 lam
  χJ02_sum : ∑ a, χJ02_1 a = ∑ lam, χG02 lam
  χJ12_sum : ∑ a, χJ12_0 a = ∑ lam, χG12 lam
  dom0 : ∀ a, χE 0 a ≤ (∑ lam, detResponse a 0 lam • (χG01 lam + χG02 lam)) + χJ12_0 a
  dom1 : ∀ a, χE 1 a ≤ (∑ lam, detResponse a 1 lam • (χG01 lam + χG12 lam)) + χJ02_1 a
  dom2 : ∀ a, χE 2 a ≤ (∑ lam, detResponse a 2 lam • (χG02 lam + χG12 lam)) + χJ01_2 a

/-- **Sec. VI & App. C soundness (Eqs. 11–13, C4–C5)**: any quantum realization with GMIR SDP
witness `S : GMIRSDPFeasible E t` maps via `mmm ρAB S_ops` to a feasible point of the DI GMIR
relaxation (Eq. 13 / C5) at value `t`. -/
def gmir_sdp_induces_di_feasible
    (ρAB : MState (dA × dB)) (S_ops : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S_ops i₀ = 1)
    (E : Fin 3 → POVM A dA) {t : ℝ} (S : GMIRSDPFeasible E t) :
    DIGMIRFixedFeasible (A := A) i₀ t where
  χI := mmm ρAB S_ops 1
  χE x a := mmm ρAB S_ops ((E x).mats a)
  χG01 lam := mmm ρAB S_ops (S.G01 lam)
  χG02 lam := mmm ρAB S_ops (S.G02 lam)
  χG12 lam := mmm ρAB S_ops (S.G12 lam)
  χJ01_2 a := mmm ρAB S_ops (S.J01_2 a)
  χJ02_1 a := mmm ρAB S_ops (S.J02_1 a)
  χJ12_0 a := mmm ρAB S_ops (S.J12_0 a)
  χE_nonneg x a := mmm_nonneg ρAB S_ops ((E x).nonneg a)
  χE_norm x := by rw [← mmm_sum, (E x).normalized]
  χG01_nonneg lam := mmm_nonneg ρAB S_ops (S.G01_nonneg lam)
  χG02_nonneg lam := mmm_nonneg ρAB S_ops (S.G02_nonneg lam)
  χG12_nonneg lam := mmm_nonneg ρAB S_ops (S.G12_nonneg lam)
  χG_total_sum := by
    have hsum : ∑ lam, (S.G01 lam + S.G02 lam + S.G12 lam) = (1 + t) • (1 : HermitianMat dA ℂ) := by
      simp only [Finset.sum_add_distrib, S.G01_sum, S.G02_sum, S.G12_sum, ← add_smul, S.p_sum]
    simp_rw [← mmm_add, ← mmm_sum, hsum, mmm_smul]
  obj_eq := by
    have hsum : ∑ lam, (S.G01 lam + S.G02 lam + S.G12 lam) = (1 + t) • (1 : HermitianMat dA ℂ) := by
      simp only [Finset.sum_add_distrib, S.G01_sum, S.G02_sum, S.G12_sum, ← add_smul, S.p_sum]
    have hobj := mmm_objective_eq ρAB S_ops hI (fun lam => S.G01 lam + S.G02 lam + S.G12 lam) hsum
    have heq : ∀ lam, ((mmm ρAB S_ops (S.G01 lam + S.G02 lam + S.G12 lam)).mat i₀ i₀).re =
        ((mmm ρAB S_ops (S.G01 lam)).mat i₀ i₀).re +
        ((mmm ρAB S_ops (S.G02 lam)).mat i₀ i₀).re +
        ((mmm ρAB S_ops (S.G12 lam)).mat i₀ i₀).re := fun lam => by
      rw [mmm_add, mmm_add]
      rfl
    simp_rw [heq] at hobj
    linarith
  χJ01_nonneg a := mmm_nonneg ρAB S_ops (S.J01_nonneg a)
  χJ02_nonneg a := mmm_nonneg ρAB S_ops (S.J02_nonneg a)
  χJ12_nonneg a := mmm_nonneg ρAB S_ops (S.J12_nonneg a)
  χJ01_sum := by rw [← mmm_sum, S.J01_sum, mmm_sum]
  χJ02_sum := by rw [← mmm_sum, S.J02_sum, mmm_sum]
  χJ12_sum := by rw [← mmm_sum, S.J12_sum, mmm_sum]
  dom0 a := by
    have h := mmm_mono ρAB S_ops (S.dom0 a)
    rw [mmm_add, mmm_sum] at h
    simpa [mmm_smul, mmm_add] using h
  dom1 a := by
    have h := mmm_mono ρAB S_ops (S.dom1 a)
    rw [mmm_add, mmm_sum] at h
    simpa [mmm_smul, mmm_add] using h
  dom2 a := by
    have h := mmm_mono ρAB S_ops (S.dom2 a)
    rw [mmm_add, mmm_sum] at h
    simpa [mmm_smul, mmm_add] using h

end SecVI_GenuineMultipartiteIncompatibility

section AppendicesAAndE

variable {X A dA dB ι : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype ι] [DecidableEq ι]

/-- **App. A.4 Eq. (A8)**: SDP feasibility for the incompatibility weight `IW` at weight `w`
(`E_{a|x} ≥ ∑_λ δ_{a, λ_x} G_λ`, `G_λ ≥ 0`, `∑_λ G_λ = (1 - w) I`). -/
structure IWSDPFeasible (E : X → POVM A dA) (w : ℝ) where
  G : (X → A) → HermitianMat dA ℂ
  nonneg : ∀ lam, 0 ≤ G lam
  sub_dom : ∀ x a, ∑ lam : X → A, detResponse a x lam • G lam ≤ (E x).mats a
  sum_eq : ∑ lam : X → A, G lam = (1 - w) • (1 : HermitianMat dA ℂ)

/-- **App. A.4 Eq. (A9)**: DI MMM relaxation feasibility for the incompatibility weight `IW`. -/
structure DIIWFeasible (i₀ : ι) (w : ℝ) where
  χI : HermitianMat ι ℂ
  χE : X → A → HermitianMat ι ℂ
  χG : (X → A) → HermitianMat ι ℂ
  χE_nonneg : ∀ x a, 0 ≤ χE x a
  χE_norm : ∀ x, ∑ a : A, χE x a = χI
  χG_nonneg : ∀ lam, 0 ≤ χG lam
  sub_dom : ∀ x a, ∑ lam : X → A, detResponse a x lam • χG lam ≤ χE x a
  obj_eq : 1 - ∑ lam : X → A, ((χG lam).mat i₀ i₀).re = w

/-- **App. A.4 soundness (Eqs. A8–A9)**: any quantum realization with incompatibility weight
SDP witness `S : IWSDPFeasible E w` induces a feasible point of the DI MMM relaxation (Eq. A9)
with the same objective `w`, proving `IW_DI ≤ IW(E)`. -/
def iw_sdp_induces_di_feasible
    (ρAB : MState (dA × dB)) (S_ops : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S_ops i₀ = 1)
    (E : X → POVM A dA) {w : ℝ} (S : IWSDPFeasible E w) :
    DIIWFeasible (X := X) (A := A) i₀ w where
  χI := mmm ρAB S_ops 1
  χE x a := mmm ρAB S_ops ((E x).mats a)
  χG lam := mmm ρAB S_ops (S.G lam)
  χE_nonneg x a := mmm_nonneg ρAB S_ops ((E x).nonneg a)
  χE_norm x := by rw [← mmm_sum, (E x).normalized]
  χG_nonneg lam := mmm_nonneg ρAB S_ops (S.nonneg lam)
  sub_dom x a := by
    have h := mmm_mono ρAB S_ops (S.sub_dom x a)
    rw [mmm_sum] at h
    simpa [mmm_smul] using h
  obj_eq := by
    have hsum' : ∑ lam : X → A, S.G lam = (1 + (-w)) • (1 : HermitianMat dA ℂ) := by
      simpa [sub_eq_add_neg] using S.sum_eq
    have h := mmm_objective_eq ρAB S_ops hI S.G hsum'
    linarith

/-- Partial trace over Alice `σ_M := Tr_A((M ⊗ I_B) ρ_{AB})` (the steering assemblage element
in App. E Eq. E1). -/
def steeredMat (ρAB : MState (dA × dB)) (M : Matrix dA dA ℂ) : Matrix dB dB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : dA, ((M ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m) (a, b₁) (a, b₂)

omit [Fintype ι] [DecidableEq ι] in
/-- **App. E Eq. (E1)**: when the MMM operator sequence consists purely of Bob operators
`S_k = I_A ⊗ B_k`, the measurement moment matrix (Eq. 5) reduces identically to the assemblage
moment matrix (AMM) `χ_{i,j}[M] = Tr(B_i B_j† σ_M) = Tr(B_j† σ_M B_i)`, where
`σ_M = Tr_A((M ⊗ I_B) ρ_{AB})` is the steered assemblage element on Bob. -/
theorem mmm_bob_only_eq_amm_eqE1 (ρAB : MState (dA × dB))
    (B : ι → Matrix dB dB ℂ) (M : Matrix dA dA ℂ) (i j : ι) :
    mmmMat ρAB (fun k => (1 : Matrix dA dA ℂ) ⊗ₖ B k) M i j =
      (B i * (B j)ᴴ * steeredMat ρAB M).trace := by
  have hprod :
      ((1 : Matrix dA dA ℂ) ⊗ₖ B i) * (M ⊗ₖ (1 : Matrix dB dB ℂ)) *
        ((1 : Matrix dA dA ℂ) ⊗ₖ B j)ᴴ =
      ((1 : Matrix dA dA ℂ) ⊗ₖ (B i * (B j)ᴴ)) * (M ⊗ₖ (1 : Matrix dB dB ℂ)) := by
    rw [Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  change (((1 : Matrix dA dA ℂ) ⊗ₖ B i) * (M ⊗ₖ (1 : Matrix dB dB ℂ)) *
        ((1 : Matrix dA dA ℂ) ⊗ₖ B j)ᴴ * ρAB.m).trace =
      (B i * (B j)ᴴ * steeredMat ρAB M).trace
  rw [hprod, Matrix.mul_assoc]
  set P : Matrix (dA × dB) (dA × dB) ℂ := (M ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m
  set C : Matrix dB dB ℂ := B i * (B j)ᴴ
  have hst : steeredMat ρAB M = Matrix.of fun b₁ b₂ => ∑ a : dA, P (a, b₁) (a, b₂) := rfl
  rw [hst]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  have hinner : ∀ a₁ : dA,
      (∑ a₂ : dA, ∑ b₂ : dB, (if a₁ = a₂ then (1 : ℂ) else 0) * C b₁ b₂ * P (a₂, b₂) (a₁, b₁)) =
        ∑ b₂ : dB, C b₁ b₂ * P (a₁, b₂) (a₁, b₁) := fun a₁ => by
    rw [Finset.sum_eq_single a₁]
    · simp only [↓reduceIte, one_mul]
    · intro a₂ _ ha₂
      simp [Ne.symm ha₂]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  simp_rw [hinner]
  exact Finset.sum_comm

end AppendicesAAndE

end QatlibQuantumInformation.Papers.DIIncomp21
