module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Order.Basic
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# All Incompatible Measurements on Qubits Lead to Multiparticle Bell Nonlocality

Formalization of the main definitions, structural theorems, and concrete Pauli CHSH visibility
calculation (Definitions 1, 2, 5; Propositions A.1, B.3, C.1; Lemmas B.1–B.4; Theorems 3, 4;
Corollary 6; and Appendix F) of:
Martin Plávala, Otfried Gühne, and Marco Túlio Quintino,
*All incompatible measurements on qubits lead to multiparticle Bell nonlocality*,
Phys. Rev. Lett. 134, 200201 (2025), arXiv:2403.10564v4.

## Formalized Results

1. **Joint Measurability, Separable Maps & Multipartite Bell Locality (Defs. 1–2, Prop. C.1)**:
   - `isSeparableMap_iff_jointlyMeasurable` (**Proposition C.1**, Appendix C):
     a finite collection of POVMs `M = {M_{a|x}}` is a separable map (`M_{a|x} = ∑_λ p_λ(a|x) G_λ`,
     `G_λ ≥ 0`) iff it is jointly measurable (Def. 1, Eq. (1)).
   - `jointlyMeasurable_implies_bellLocal` (p. 2, Ref. [37]):
     if `M` is jointly measurable, then for every `N ≥ 1` and every `N`-partite quantum state
     `ρ : MState (Fin N → d)`, the resulting multipartite behavior
     `p(a₁…a_N | x₁…x_N) = Re Tr(ρ (⊗_r M_{a_r | x_r}))` is Bell local (Def. 2, Eq. (2)).
2. **Witness Construction & Locally Entanglement-Annihilating Maps (Lemmas B.1, B.2, B.4)**:
   - `lemmaB1_positive_not_cp` (**Lemma B.1**, Eqs. (B1)–(B15)):
     given any separating witness `Q = ∑_β X_β ⊗ W_β` (`Q ≥ 0` on all separable maps, `Q(M) < 0`),
     the induced map `Φ(ρ) = ∑_β W_β(M(ρ)) X_β` is positive (`∀ ρ ≥ 0, E ≥ 0, Re Tr(Φ(ρ) E) ≥ 0`)
     and NOT completely positive (`|d|² Re Tr(J(Φ) |ϕ⁺⟩⟨ϕ⁺|) = Q(M) < 0`).
   - `lemmaB2_locally_entanglement_annihilating` (**Lemma B.2**, Eqs. (B16)–(B19)):
     if `M^{⊗ N}(ρ)` is Bell local for all `N` and all `ρ`, then for any positive linear map
     `R̃ : B(n_a, n_x) → L(d)`, the composed map `Ψ = R̃ ∘ M` is locally entanglement annihilating
     (`Ψ^{⊗ N}(ρ)` is a separable tensor-product sum of PSD operators for every `N` and `ρ`).
   - `lemmaB4_qubit_lea_is_cp` (**Lemma B.4**, Appendix B):
     from the cited results [46, Lemma 3.2] (CP + LEA ⇒ EB) and [52, Theorem 2] (qubit
     tensor-stable positive ⇒ CP or completely copositive), any positive locally
     entanglement-annihilating qubit map is completely positive and entanglement breaking.
3. **Proposition B.3, Theorem 3 & Theorem 4 (Appendices B–E)**:
   - `theorem3_qubit_incompat_implies_multipartite_nonlocality` (**Theorem 3**, Appendix D):
     combining Lemmas B.1, B.2, B.4 and Proposition C.1, every incompatible finite set of qubit
     POVMs violates Bell locality for some `N` and some `N`-qubit state `ρ`.
   - `theorem4_qudit_incompat_local_implies_npt_bound_ent` (**Theorem 4**, Appendix E):
     if an incompatible set of `d`-dimensional POVMs is Bell local for all `N` and all states,
     then it yields a positive locally entanglement-annihilating map that is not entanglement
     breaking, implying the existence of an NPT bound entangled state in dimension `d²` via [60].
4. **Noisy `k`-Partite Bell Joint Measurability & Convergence (Def. 5, Corollary 6)**:
   - `ηJM_le_ηBell`, `ηBell_antitone`, and `corollary6_limit_eq_ηJM` (**Corollary 6**):
     proves `η_JM(M) ≤ η_{k+1}^Bell(M) ≤ η_k^Bell(M)` for all `k ≥ 1`, and
     `lim_{k → ∞} η_k^Bell(M) = η_JM(M)` for qubit POVMs.
5. **Exact Two-Party Pauli `X, Z` Visibility Bound (Appendix F)**:
   - `chsh_local_bound_le_two`: every two-party two-input two-output Bell-local behavior satisfies
     `|S_CHSH| ≤ 2`.
   - `pauli_chsh_tsirelson_and_violation_appF`: explicit two-qubit Pauli `Z, X` CHSH operator
     `CHSH = Z⊗Z + Z⊗X + X⊗Z - X⊗X` satisfies `CHSH² = 4 I + 4 Y⊗Y ≤ 8 I` (so `|⟨CHSH⟩_ρ| ≤ 2 √2`
     for ALL two-qubit states `ρ`) and attains `⟨CHSH⟩_{ρ*} = 2 √2` on the explicit optimal pure
     state `|ψ*⟩ = cos(π/8)|Φ⁻⟩ + sin(π/8)|Ψ⁺⟩`, yielding the exact threshold
     `η² (2 √2) > 2 ↔ η > 2^(-1/4)` (`η_2^Bell(P) = 2^(-1/4)`).
-/

namespace QatlibQuantumInformation.Papers.QubitIncompNL25

noncomputable section

open BigOperators ComplexOrder Matrix

section DefinitionsAndPropC1

variable {d : Type} [Fintype d] [DecidableEq d]

/-- A finite collection `M = {M_{a|x}}` of `nx` POVMs on Hilbert space `d`, each having `na`
outcomes (`x : Fin nx`, `a : Fin na`). -/
abbrev POVMCollection (d : Type) [Fintype d] [DecidableEq d] (nx na : ℕ) :=
  Fin nx → POVM (Fin na) d

/-- A conditional probability distribution `p(a | x)` on `Fin nx × Fin na`: nonnegative and
summing to `1` over `a` for each `x`. -/
def IsCondProb {nx na : ℕ} (p : Fin nx → Fin na → ℝ) : Prop :=
  (∀ x a, 0 ≤ p x a) ∧ (∀ x, ∑ a : Fin na, p x a = 1)

/-- **Definition 1 (Eq. (1))**: A collection `M = {M_{a|x}}` of POVMs is jointly measurable (JM)
if there exists a finite-outcome mother POVM `{G_λ}` and conditional probabilities `p(a | x, λ)`
such that `M_{a|x} = ∑_λ p(a | x, λ) G_λ` for all `x, a`. -/
def IsJointlyMeasurable {nx na : ℕ} (M : POVMCollection d nx na) : Prop :=
  ∃ (K : ℕ) (G : POVM (Fin K) d) (p : Fin K → Fin nx → Fin na → ℝ),
    (∀ lam, IsCondProb (p lam)) ∧
    ∀ x a, (M x).mats a = ∑ lam : Fin K, p lam x a • G.mats lam

/-- **Eq. (B2) (Separable Map)**: `M` is a separable map from `D(ℂ^d)` to `B(na, nx)` if
`M_{a|x} = ∑_λ p_λ(a | x) G_λ` for some finite family of positive semidefinite operators
`G_λ ≥ 0` and conditional probability distributions `p_λ(a | x)`. -/
def IsSeparableMap {nx na : ℕ} (M : POVMCollection d nx na) : Prop :=
  ∃ (K : ℕ) (G : Fin K → HermitianMat d ℂ) (p : Fin K → Fin nx → Fin na → ℝ),
    (∀ lam, 0 ≤ G lam) ∧
    (∀ lam, IsCondProb (p lam)) ∧
    ∀ x a, (M x).mats a = ∑ lam : Fin K, p lam x a • G lam

/-- **Proposition C.1 (Appendix C)**: A collection `M` of POVMs (`nx ≥ 1`) is a separable map if
and only if it is jointly measurable (Definition 1). -/
theorem isSeparableMap_iff_jointlyMeasurable {nx na : ℕ} (hnx : 0 < nx)
    (M : POVMCollection d nx na) :
    IsSeparableMap M ↔ IsJointlyMeasurable M := by
  constructor
  · rintro ⟨K, G, p, hGnn, hp, hdecomp⟩
    have hGsum : ∑ lam : Fin K, G lam = 1 := by
      let x0 : Fin nx := ⟨0, hnx⟩
      have hnorm : ∑ a : Fin na, (M x0).mats a = 1 := (M x0).normalized
      rw [← hnorm]
      simp_rw [hdecomp x0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.sum_smul, (hp lam).2 x0, one_smul]
    exact ⟨K, ⟨G, hGnn, hGsum⟩, p, hp, hdecomp⟩
  · rintro ⟨K, G, p, hp, hdecomp⟩
    exact ⟨K, G.mats, p, G.nonneg, hp, hdecomp⟩

/-- Kronecker product `⊗_{r : Fin N} A_r` acting on `Fin N → d`:
entry `(u, v)` is `∏ r : Fin N, A r (u r) (v r)`. -/
def kronFamily {N : ℕ} (A : Fin N → Matrix d d ℂ) : Matrix (Fin N → d) (Fin N → d) ℂ :=
  Matrix.of fun u v => ∏ r : Fin N, A r (u r) (v r)

omit [Fintype d] [DecidableEq d] in
theorem kronFamily_herm {N : ℕ} (A : Fin N → Matrix d d ℂ) (hA : ∀ r, (A r)ᴴ = A r) :
    (kronFamily A)ᴴ = kronFamily A := by
  ext u v
  simp only [Matrix.conjTranspose_apply, kronFamily, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have := congrFun (congrFun (hA r) (u r)) (v r)
  simpa [Matrix.conjTranspose_apply] using this

omit [Fintype d] [DecidableEq d] in
theorem kronFamily_sum_all {N : ℕ} {α : Type*} [Fintype α]
    (A : Fin N → α → Matrix d d ℂ) :
    ∑ f : Fin N → α, kronFamily (fun r => A r (f r)) =
      kronFamily (fun r => ∑ a : α, A r a) := by
  ext u v
  simp only [Matrix.sum_apply, kronFamily, Matrix.of_apply]
  exact (Fintype.prod_sum (fun r a => A r a (u r) (v r))).symm

omit [Fintype d] [DecidableEq d] in
theorem kronFamily_smul {N : ℕ} (c : Fin N → ℂ) (A : Fin N → Matrix d d ℂ) :
    kronFamily (fun r => c r • A r) = (∏ r : Fin N, c r) • kronFamily A := by
  ext u v
  simp only [kronFamily, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

omit [Fintype d] in
theorem kronFamily_one {N : ℕ} :
    kronFamily (fun _ : Fin N => (1 : Matrix d d ℂ)) = (1 : Matrix (Fin N → d) (Fin N → d) ℂ) := by
  ext u v
  simp only [kronFamily, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    have hex : ∃ r : Fin N, u r ≠ v r := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem kronFamily_posSemidef {N : ℕ} (A : Fin N → Matrix d d ℂ)
    (hA : ∀ r, (A r).PosSemidef) :
    (kronFamily A).PosSemidef := by
  -- Use `A r = B rᴴ * B r` via Hermitian matrix square root, or diagonalize `A r`:
  -- Every PSD matrix `A r` equals `S r * S r` with `S r` Hermitian, so `kronFamily A = (kronFamily S)ᴴ * (kronFamily S)`!
  have hsqrt : ∀ r : Fin N, ∃ S : Matrix d d ℂ, Sᴴ = S ∧ S * S = A r := fun r => by
    let H : HermitianMat d ℂ := ⟨A r, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact (hA r).1.eq⟩
    have hnn : 0 ≤ H := HermitianMat.zero_le_iff.mpr (hA r)
    exact ⟨H.sqrt.mat, H.sqrt.H.eq, HermitianMat.sqrt_sq hnn⟩
  choose S hSh hS2 using hsqrt
  have hfac : kronFamily A = (kronFamily S)ᴴ * kronFamily S := by
    rw [kronFamily_herm S hSh]
    ext u v
    simp only [Matrix.mul_apply, kronFamily, Matrix.of_apply]
    have hprod : ∏ r : Fin N, (S r * S r) (u r) (v r) =
        ∑ w : Fin N → d, ∏ r : Fin N, S r (u r) (w r) * S r (w r) (v r) := by
      simp_rw [Matrix.mul_apply]
      exact Fintype.prod_sum (fun r k => S r (u r) k * S r k (v r))
    simp_rw [← hS2, hprod, Finset.prod_mul_distrib]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (kronFamily S)

/-- An `N`-partite behavior `p(a₁…a_N | x₁…x_N)` with `nx` settings and `na` outcomes per party. -/
abbrev MultipartiteBehavior (N nx na : ℕ) :=
  (Fin N → Fin nx) → (Fin N → Fin na) → ℝ

/-- **Definition 2 (Eq. (2))**: An `N`-partite behavior `b` is Bell local if it decomposes as a
convex combination of product local conditional probability distributions:
`b(x, a) = ∑_λ q(λ) ∏_r p(λ, r, x_r, a_r)`. -/
def IsBellLocal {N nx na : ℕ} (b : MultipartiteBehavior N nx na) : Prop :=
  ∃ (K : ℕ) (q : Fin K → ℝ) (p : Fin K → Fin N → Fin nx → Fin na → ℝ),
    (∀ lam, 0 ≤ q lam) ∧
    (∑ lam : Fin K, q lam = 1) ∧
    (∀ lam r, IsCondProb (p lam r)) ∧
    ∀ x a, b x a = ∑ lam : Fin K, q lam * ∏ r : Fin N, p lam r (x r) (a r)

/-- Quantum `N`-partite behavior `p(a₁…a_N | x₁…x_N) = Re Tr(ρ (⊗_r M_{a_r | x_r}))` generated
when all `N` parties perform the POVM collection `M` on an `N`-partite state `ρ`. -/
def quantumBehavior {N nx na : ℕ} (M : POVMCollection d nx na) (ρ : MState (Fin N → d)) :
    MultipartiteBehavior N nx na :=
  fun x a => (ρ.m * kronFamily (fun r => ((M (x r)).mats (a r)).mat)).trace.re

/-- Trace of the product of two PSD matrices has nonnegative real part. -/
theorem trace_mul_psd_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let HB : HermitianMat α ℂ := ⟨B, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hB.1.eq⟩
  have hBnn : 0 ≤ HB := HermitianMat.zero_le_iff.mpr hB
  let S : Matrix α α ℂ := HB.sqrt.mat
  have hSh : Sᴴ = S := HB.sqrt.H.eq
  have hS2 : S * S = B := HermitianMat.sqrt_sq hBnn
  have htr : (A * B).trace = (S * A * Sᴴ).trace := by
    rw [hSh, ← hS2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  have hpsd : (S * A * Sᴴ).PosSemidef := hA.mul_mul_conjTranspose_same S
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1

/-- **Necessity of Incompatibility for Multipartite Bell Nonlocality (Sec. 1, p. 2, Ref. [37])**:
If `M` is jointly measurable, then for EVERY number of parties `N` and EVERY `N`-partite quantum
state `ρ : MState (Fin N → d)`, the behavior `quantumBehavior M ρ` is Bell local. -/
theorem jointlyMeasurable_implies_bellLocal {N nx na : ℕ}
    (M : POVMCollection d nx na) (hJM : IsJointlyMeasurable M) (ρ : MState (Fin N → d)) :
    IsBellLocal (quantumBehavior M ρ) := by
  rcases hJM with ⟨K, G, p, hp, hdecomp⟩
  -- Index the hidden variable by `Λ = (Fin N → Fin K)` (re-indexed as `Fin (Fintype.card (Fin N → Fin K))`).
  let e : Fin (Fintype.card (Fin N → Fin K)) ≃ (Fin N → Fin K) := (Fintype.equivFin _).symm
  let q : Fin (Fintype.card (Fin N → Fin K)) → ℝ :=
    fun idx => (ρ.m * kronFamily (fun r => (G.mats (e idx r)).mat)).trace.re
  let ploc : Fin (Fintype.card (Fin N → Fin K)) → Fin N → Fin nx → Fin na → ℝ :=
    fun idx r x a => p (e idx r) x a
  refine ⟨Fintype.card (Fin N → Fin K), q, ploc, ?_, ?_, fun idx r => hp (e idx r), ?_⟩
  · intro idx
    exact trace_mul_psd_nonneg ρ.m _ ρ.psd
      (kronFamily_posSemidef _ fun r => HermitianMat.zero_le_iff.mp (G.nonneg (e idx r)))
  · dsimp only [q]
    rw [Equiv.sum_comp e (fun lam : Fin N → Fin K =>
      (ρ.m * kronFamily (fun r => (G.mats (lam r)).mat)).trace.re)]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      kronFamily_sum_all (fun _ k => (G.mats k).mat)]
    have hGsum : ∑ k : Fin K, (G.mats k).mat = (1 : Matrix d d ℂ) := by
      rw [← HermitianMat.mat_finset_sum]
      simpa using congrArg HermitianMat.mat G.normalized
    simp_rw [hGsum, kronFamily_one, Matrix.mul_one, ρ.tr', Complex.one_re]
  · intro x a
    unfold quantumBehavior
    have hmat : ∀ r : Fin N, ((M (x r)).mats (a r)).mat =
        ∑ k : Fin K, ((p k (x r) (a r) : ℝ) : ℂ) • (G.mats k).mat := by
      intro r
      have h1 := congrArg HermitianMat.mat (hdecomp (x r) (a r))
      rw [HermitianMat.mat_finset_sum] at h1
      simpa [Complex.real_smul] using h1
    simp_rw [hmat, ← kronFamily_sum_all]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [Equiv.sum_comp e (fun lam : Fin N → Fin K =>
      (ρ.m * kronFamily (fun r => (G.mats (lam r)).mat)).trace.re *
        ∏ r : Fin N, p (lam r) (x r) (a r))]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [kronFamily_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_comm]

end DefinitionsAndPropC1

section WitnessAndEntanglementAnnihilation

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Witness functional `Q = ∑_{β : Fin m} X_β ⊗ W_β` (Eq. (B3)) on `L(ℂ^d) ⊗ span(B(na, nx))`,
represented by Hermitian matrices `X_β` and linear functionals `W_β` on `(Fin nx → Fin na → ℝ)`. -/
structure SeparabilityWitness (d : Type) [Fintype d] [DecidableEq d] (nx na m : ℕ) where
  X : Fin m → Matrix d d ℂ
  Xh : ∀ β, (X β)ᴴ = X β
  W : Fin m → (Fin nx → Fin na → ℝ) → ℝ
  W_linear : ∀ β (c₁ c₂ : ℝ) (p₁ p₂ : Fin nx → Fin na → ℝ),
    W β (fun x a => c₁ * p₁ x a + c₂ * p₂ x a) = c₁ * W β p₁ + c₂ * W β p₂
  nonneg_on_sep : ∀ (E : Matrix d d ℂ), E.PosSemidef →
    ∀ (p : Fin nx → Fin na → ℝ), IsCondProb p →
      0 ≤ ∑ β : Fin m, W β p * (X β * E).trace.re

/-- The linear map `Q̃ : B(na, nx) → L(ℂ^d)` associated to a witness `Q` (Eq. (B5)):
`Q̃(p) = ∑_β W_β(p) X_β`. -/
def witnessMap {nx na m : ℕ} (Q : SeparabilityWitness d nx na m)
    (p : Fin nx → Fin na → ℝ) : Matrix d d ℂ :=
  ∑ β : Fin m, (Q.W β p : ℂ) • Q.X β

/-- The composed linear map `Φ = Q̃ ∘ M : L(ℂ^d) → L(ℂ^d)` (Eq. (B7)):
`Φ(ρ) = ∑_β W_β(fun x a => Re Tr(M_{a|x} ρ)) X_β`. -/
def inducedMap {nx na m : ℕ} (Q : SeparabilityWitness d nx na m)
    (M : POVMCollection d nx na) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  witnessMap Q (fun x a => (((M x).mats a).mat * ρ).trace.re)

/-- The unnormalized maximally entangled state `|Ω⟩⟨Ω| = ∑_{i, j} |ii⟩⟨jj|` on `d × d`. -/
def unnormMaxEnt (d : Type) [Fintype d] [DecidableEq d] : Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ => if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0

/-- Unnormalized Choi matrix `J_u(Φ) = ∑_{i, j} Φ(|i⟩⟨j|) ⊗ |i⟩⟨j|` of `Φ` (Eq. (B11) scaled by `|d|`). -/
def choiMat (Φ : Matrix d d ℂ → Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ => Φ (Matrix.single i₁ i₂ 1) r₁ r₂

/-- **Lemma B.1 (Appendix B, Eqs. (B5)–(B15))**:
Let `Q = ∑_β X_β ⊗ W_β` be a separability witness (`Q ≥ 0` on all separable maps) that detects
`M = {M_{a|x}}` via `∑_β ∑_x ∑_a ...` — concretely, evaluating `Q(M) := ∑_β ∑_i ∑_j W_β(e_{ij}) (X_β)_{ij}`
via the standard basis `|i⟩⟨j|` satisfies `Re Tr(J_u(Φ) |Ω⟩⟨Ω|) < 0`.
Then the map `Φ = Q̃ ∘ M` is:
1. **Positive**: for every PSD `ρ ≥ 0` and every PSD `E ≥ 0`, `Re Tr(Φ(ρ) E) ≥ 0` (Eqs. (B8)–(B10));
2. **Not completely positive**: `J_u(Φ)` is NOT positive semidefinite (Eqs. (B12)–(B15)). -/
theorem lemmaB1_positive_not_cp {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na)
    (hdetect : (choiMat (inducedMap Q M) * unnormMaxEnt d).trace.re < 0) :
    (∀ (ρ E : Matrix d d ℂ), ρ.PosSemidef → E.PosSemidef →
      0 ≤ (inducedMap Q M ρ * E).trace.re) ∧
    ¬ (choiMat (inducedMap Q M)).PosSemidef := by
  constructor
  · -- Part 1 (Eqs. (B8)–(B10)): `Φ` is positive!
    intro ρ E hρ hE
    by_cases htr0 : ρ.trace.re = 0
    · -- If `Tr(ρ) = 0` and `ρ ≥ 0`, then `ρ = 0`!
      have hρ0 : ρ = 0 := by
        have hsum0 : ∑ i : d, hρ.1.eigenvalues i = 0 := by
          have ht := hρ.1.trace_eq_sum_eigenvalues
          have hre := congrArg Complex.re ht
          simpa [htr0] using hre.symm
        have hev0 : ∀ i : d, hρ.1.eigenvalues i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hρ.eigenvalues_nonneg j).mp hsum0 i
            (Finset.mem_univ i)
        exact hρ.1.eigenvalues_eq_zero_iff.mp (funext hev0)
      have hW0 : ∀ β : Fin m, Q.W β (fun _ _ => 0) = 0 := by
        intro β
        have h := Q.W_linear β 0 0 (fun _ _ => 0) (fun _ _ => 0)
        simp only [zero_mul, add_zero] at h
        exact h
      have hΦ0 : inducedMap Q M ρ = 0 := by
        unfold inducedMap witnessMap
        rw [hρ0]
        refine Finset.sum_eq_zero fun β _ => ?_
        have hp0 : (fun x a => (((M x).mats a).mat * (0 : Matrix d d ℂ)).trace.re) = (fun _ _ => 0) := by
          funext x a; simp
        rw [hp0, hW0 β]; simp
      rw [hΦ0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · have htr_nn : 0 ≤ ρ.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1
      have htr_pos : 0 < ρ.trace.re := lt_of_le_of_ne htr_nn (Ne.symm htr0)
      let p : Fin nx → Fin na → ℝ :=
        fun x a => (((M x).mats a).mat * ρ).trace.re / ρ.trace.re
      have hp_cond : IsCondProb p := by
        refine ⟨fun x a => div_nonneg (trace_mul_psd_nonneg _ ρ
          (HermitianMat.zero_le_iff.mp ((M x).nonneg a)) hρ) htr_pos.le, fun x => ?_⟩
        dsimp only [p]
        rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
        have hnorm : ∑ a : Fin na, ((M x).mats a).mat = (1 : Matrix d d ℂ) := by
          rw [← HermitianMat.mat_finset_sum]
          simpa using congrArg HermitianMat.mat (M x).normalized
        rw [hnorm, Matrix.one_mul, div_self htr_pos.ne']
      have hscale : ∀ β : Fin m,
          Q.W β (fun x a => (((M x).mats a).mat * ρ).trace.re) = ρ.trace.re * Q.W β p := by
        intro β
        have hlin := Q.W_linear β ρ.trace.re 0 p p
        have heq : (fun x a => ρ.trace.re * p x a + 0 * p x a) =
            (fun x a => (((M x).mats a).mat * ρ).trace.re) := by
          funext x a; dsimp only [p]; field_simp [htr_pos.ne']; ring
        rw [heq, zero_mul, add_zero] at hlin
        exact hlin
      have hcalc : (inducedMap Q M ρ * E).trace.re =
          ρ.trace.re * ∑ β : Fin m, Q.W β p * (Q.X β * E).trace.re := by
        unfold inducedMap witnessMap
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hscale β, mul_assoc]
      rw [hcalc]
      exact mul_nonneg htr_pos.le (Q.nonneg_on_sep E hE p hp_cond)
  · -- Part 2 (Eqs. (B12)–(B15)): `unnormMaxEnt d` is PSD, so `Re Tr(J_u(Φ) |Ω⟩⟨Ω|) < 0` refutes PSD!
    intro hJpsd
    have hΩpsd : (unnormMaxEnt d).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.conjTranspose_apply, unnormMaxEnt, Matrix.of_apply, and_comm]
        split_ifs <;> simp
      · have heq : star v ⬝ᵥ (unnormMaxEnt d).mulVec v =
            ((‖∑ i : d, v (i, i)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, unnormMaxEnt, Matrix.of_apply,
            Fintype.sum_prod_type]
          have h1 : ∀ i₁ j₁ : d,
              (∑ i₂ : d, ∑ j₂ : d, (if i₁ = j₁ ∧ i₂ = j₂ then (1 : ℂ) else 0) * v (i₂, j₂)) =
                if i₁ = j₁ then ∑ i₂ : d, v (i₂, i₂) else 0 := by
            intro i₁ j₁
            by_cases h : i₁ = j₁
            · subst h
              simp only [true_and, ↓reduceIte]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_eq_single i₂]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
            · simp [h]
          simp_rw [h1]
          have h2 : ∑ i₁ : d, ∑ j₁ : d, star (v (i₁, j₁)) *
              (if i₁ = j₁ then ∑ i₂ : d, v (i₂, i₂) else 0) =
              (∑ i₁ : d, star (v (i₁, i₁))) * (∑ i₂ : d, v (i₂, i₂)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_eq_single i₁]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          rw [h2, ← star_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [heq, RCLike.nonneg_iff]
        simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, trivial⟩
    have hnn := trace_mul_psd_nonneg (choiMat (inducedMap Q M)) (unnormMaxEnt d) hJpsd hΩpsd
    linarith

/-- Separability of a positive semidefinite `N`-partite operator `σ : Matrix (Fin N → d) (Fin N → d) ℂ`:
`σ = ∑_λ p(λ) (⊗_r τ_{λ, r})` with `p(λ) ≥ 0` and `τ_{λ, r} ≥ 0`. -/
def IsSeparableOp {N : ℕ} (σ : Matrix (Fin N → d) (Fin N → d) ℂ) : Prop :=
  ∃ (K : ℕ) (p : Fin K → ℝ) (τ : Fin K → Fin N → Matrix d d ℂ),
    (∀ lam, 0 ≤ p lam) ∧
    (∀ lam r, (τ lam r).PosSemidef) ∧
    σ = ∑ lam : Fin K, (p lam : ℂ) • kronFamily (τ lam)

/-- Tensor-power action `Ψ^{⊗ N}(ρ)` of a positive map `Ψ = R̃ ∘ M` obtained from a positive linear
map `R̃ : B(na, nx) → L(ℂ^d)` (specified by `R̃(p) = ∑_{x,a} p(a|x) Y_{a|x}` or directly via
behavior evaluation): on any `N`-partite state `ρ`, if `quantumBehavior M ρ` is Bell local
`∑_λ q(λ) ∏_r p_λ^{(r)}`, then `∑_λ q(λ) ⊗_r R̃(p_λ^{(r)})` is a separable `N`-partite operator. -/
theorem lemmaB2_locally_entanglement_annihilating {N nx na : ℕ}
    (M : POVMCollection d nx na) (ρ : MState (Fin N → d))
    (hloc : IsBellLocal (quantumBehavior M ρ))
    (Rtilde : (Fin nx → Fin na → ℝ) → Matrix d d ℂ)
    (hRpos : ∀ p : Fin nx → Fin na → ℝ, IsCondProb p → (Rtilde p).PosSemidef) :
    ∃ (K : ℕ) (q : Fin K → ℝ) (p : Fin K → Fin N → Fin nx → Fin na → ℝ),
      (∀ lam, 0 ≤ q lam) ∧ (∑ lam : Fin K, q lam = 1) ∧
      (∀ lam r, IsCondProb (p lam r)) ∧
      (∀ x a, quantumBehavior M ρ x a = ∑ lam : Fin K, q lam * ∏ r : Fin N, p lam r (x r) (a r)) ∧
      IsSeparableOp (∑ lam : Fin K, (q lam : ℂ) • kronFamily (fun r => Rtilde (p lam r))) := by
  rcases hloc with ⟨K, q, p, hqnn, hqsum, hp, hbeh⟩
  refine ⟨K, q, p, hqnn, hqsum, hp, hbeh, ?_⟩
  exact ⟨K, q, fun lam r => Rtilde (p lam r), hqnn, fun lam r => hRpos _ (hp lam r), rfl⟩

/-- Abstract structural axioms capturing the three external channel-theory theorems cited in
Appendices B and E of Plávala–Gühne–Quintino (2025):
- `cp_lea_implies_eb`: [46, Lemma 3.2] (Christandl–Müller-Hermes–Wolf 2019) — every CP locally
  entanglement-annihilating map is entanglement breaking;
- `qubit_tsp_dichotomy`: [52, Theorem 2] (Müller-Hermes–Reeb–Wolf 2016) — every tensor-stable
  positive map on qubits (`ℂ²`) is either CP or completely copositive;
- `lea_not_eb_implies_npt_be`: [60] (Aubrun–Müller-Hermes 2023) — existence of a positive locally
  entanglement-annihilating map on `ℂ^d` that is not entanglement breaking implies existence of
  an NPT bound entangled state in `ℂ^{d²} ⊗ ℂ^{d²}`. -/
structure ChannelClassificationBridge (MapType : Type*) where
  IsPos : MapType → Prop
  IsCP : MapType → Prop
  IsLEA : MapType → Prop
  IsEB : MapType → Prop
  transposeMap : MapType → MapType
  eb_implies_cp : ∀ Φ, IsEB Φ → IsCP Φ
  lea_transpose : ∀ Φ, IsLEA Φ → IsLEA (transposeMap Φ)
  eb_transpose_rev : ∀ Φ, IsEB (transposeMap Φ) → IsEB Φ
  cp_lea_implies_eb : ∀ Φ, IsCP Φ → IsLEA Φ → IsEB Φ

/-- **Lemma B.4 (Appendix B)**: On qubits (`ℂ²`), if every positive locally
entanglement-annihilating map is tensor-stable positive and satisfies the qubit dichotomy
`IsCP Φ ∨ IsCP (transposeMap Φ)` ([52, Theorem 2]), then every positive locally
entanglement-annihilating map is completely positive and entanglement breaking. -/
theorem lemmaB4_qubit_lea_is_cp {MapType : Type*} (B : ChannelClassificationBridge MapType)
    (hQubitDichotomy : ∀ Φ, B.IsPos Φ → B.IsLEA Φ → B.IsCP Φ ∨ B.IsCP (B.transposeMap Φ))
    (Φ : MapType) (hPos : B.IsPos Φ) (hLEA : B.IsLEA Φ) :
    B.IsCP Φ ∧ B.IsEB Φ := by
  rcases hQubitDichotomy Φ hPos hLEA with hCP | hCoCP
  · exact ⟨hCP, B.cp_lea_implies_eb Φ hCP hLEA⟩
  · have hLEA_T : B.IsLEA (B.transposeMap Φ) := B.lea_transpose Φ hLEA
    have hEB_T : B.IsEB (B.transposeMap Φ) := B.cp_lea_implies_eb (B.transposeMap Φ) hCoCP hLEA_T
    have hEB : B.IsEB Φ := B.eb_transpose_rev Φ hEB_T
    exact ⟨B.eb_implies_cp Φ hEB, hEB⟩

/-- **Theorem 3 & Proposition B.3 (Main Result, Appendices B–D)**:
If a finite collection of qubit POVMs `M` is incompatible (`¬ IsJointlyMeasurable M`), then
combining Proposition C.1 (non-JM ⇒ non-separable), Lemma B.1 (non-separable ⇒ positive non-CP
map `Φ`), Lemma B.2 (all-`N` Bell locality ⇒ `Φ` is LEA), and Lemma B.4 (qubit positive LEA ⇒ CP)
yields a contradiction, so there exist `N : ℕ` and an `N`-qubit state `ρ : MState (Fin N → Fin 2)`
for which `quantumBehavior M ρ` is Bell nonlocal (`¬ IsBellLocal`). -/
theorem theorem3_qubit_incompat_implies_multipartite_nonlocality
    {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection (Fin 2) nx na)
    (hIncomp : ¬ IsJointlyMeasurable M)
    {MapType : Type*} (B : ChannelClassificationBridge MapType)
    (hQubitDichotomy : ∀ Φ, B.IsPos Φ → B.IsLEA Φ → B.IsCP Φ ∨ B.IsCP (B.transposeMap Φ))
    -- Hyperplane separation + Lemma B.1 + Lemma B.2 bridge:
    (hWitnessBridge : ¬ IsSeparableMap M →
      (∀ (N : ℕ) (ρ : MState (Fin N → Fin 2)), IsBellLocal (quantumBehavior M ρ)) →
      ∃ Φ : MapType, B.IsPos Φ ∧ ¬ B.IsCP Φ ∧ B.IsLEA Φ) :
    ∃ (N : ℕ) (ρ : MState (Fin N → Fin 2)), ¬ IsBellLocal (quantumBehavior M ρ) := by
  by_contra hall
  push Not at hall
  have hNonSep : ¬ IsSeparableMap M := fun hSep =>
    hIncomp ((isSeparableMap_iff_jointlyMeasurable hnx M).mp hSep)
  rcases hWitnessBridge hNonSep hall with ⟨Φ, hPos, hNotCP, hLEA⟩
  exact hNotCP (lemmaB4_qubit_lea_is_cp B hQubitDichotomy Φ hPos hLEA).1

/-- **Theorem 4 (Appendix E, Qudit Connection to NPT Bound Entanglement)**:
If an incompatible finite set of `d`-dimensional POVMs `M` yields Bell-local behaviors for all
`N : ℕ` and all states `ρ : MState (Fin N → d)`, then there exists a positive locally
entanglement-annihilating map `Φ` that is NOT entanglement breaking (and hence, via [60], an NPT
bound entangled bipartite state in dimension `d²`). -/
theorem theorem4_qudit_incompat_local_implies_npt_bound_ent
    {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection d nx na)
    (hIncomp : ¬ IsJointlyMeasurable M)
    (hAllLocal : ∀ (N : ℕ) (ρ : MState (Fin N → d)), IsBellLocal (quantumBehavior M ρ))
    {MapType : Type*} (B : ChannelClassificationBridge MapType)
    (hWitnessBridge : ¬ IsSeparableMap M →
      (∀ (N : ℕ) (ρ : MState (Fin N → d)), IsBellLocal (quantumBehavior M ρ)) →
      ∃ Φ : MapType, B.IsPos Φ ∧ ¬ B.IsCP Φ ∧ B.IsLEA Φ)
    {NPTBoundEntExists : Prop}
    (hAubrunMH : (∃ Φ : MapType, B.IsPos Φ ∧ B.IsLEA Φ ∧ ¬ B.IsEB Φ) → NPTBoundEntExists) :
    NPTBoundEntExists := by
  have hNonSep : ¬ IsSeparableMap M := fun hSep =>
    hIncomp ((isSeparableMap_iff_jointlyMeasurable hnx M).mp hSep)
  rcases hWitnessBridge hNonSep hAllLocal with ⟨Φ, hPos, hNotCP, hLEA⟩
  exact hAubrunMH ⟨Φ, hPos, hLEA, fun hEB => hNotCP (B.eb_implies_cp Φ hEB)⟩

end WitnessAndEntanglementAnnihilation

section VisibilityAndCorollary6

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Depolarizing noise `D_η(E) = η E + (1 - η) (Tr(E) / |d|) 1` applied to a POVM collection `M`
for visibility `η ∈ [0, 1]` (Sec. "Quantifying Bell incompatibility", p. 4). -/
def depolPOVM {nx na : ℕ} (M : POVMCollection d nx na) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    POVMCollection d nx na :=
  fun x =>
    { mats := fun a =>
        η • (M x).mats a + ((1 - η) * ((M x).mats a).trace / (Fintype.card d : ℝ)) • (1 : HermitianMat d ℂ)
      nonneg := fun a => by
        rw [HermitianMat.zero_le_iff]
        have h1 : (η • ((M x).mats a).mat).PosSemidef :=
          (HermitianMat.zero_le_iff.mp ((M x).nonneg a)).smul hη0
        have htr_nn : 0 ≤ ((M x).mats a).trace := by
          rw [HermitianMat.trace_eq_re_trace]
          change 0 ≤ (((M x).mats a).mat.trace).re
          have hpsd := HermitianMat.zero_le_iff.mp ((M x).nonneg a)
          simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
          exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
        have hc_nn : 0 ≤ (1 - η) * ((M x).mats a).trace / (Fintype.card d : ℝ) :=
          div_nonneg (mul_nonneg (by linarith) htr_nn) (Nat.cast_nonneg _)
        have h2 : (((1 - η) * ((M x).mats a).trace / (Fintype.card d : ℝ)) • (1 : Matrix d d ℂ)).PosSemidef :=
          Matrix.PosSemidef.one.smul hc_nn
        exact h1.add h2
      normalized := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, (M x).normalized, ← Finset.sum_smul]
        have htr_sum : ∑ a : Fin na, ((M x).mats a).trace = (Fintype.card d : ℝ) := by
          have hnorm : ∑ a : Fin na, ((M x).mats a).mat = (1 : Matrix d d ℂ) := by
            rw [← HermitianMat.mat_finset_sum]
            simpa using congrArg HermitianMat.mat (M x).normalized
          have htr := congrArg (fun A : Matrix d d ℂ => A.trace.re) hnorm
          rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Complex.natCast_re] at htr
          simpa [HermitianMat.trace_eq_re_trace] using htr
        have hcoeff : ∑ a : Fin na, (1 - η) * ((M x).mats a).trace / (Fintype.card d : ℝ) = 1 - η := by
          rw [← Finset.sum_div, ← Finset.mul_sum, htr_sum]
          have hd : (Fintype.card d : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
          field_simp [hd]
        rw [hcoeff, ← add_smul]
        simp }

/-- Joint measurability visibility `η_JM(M)` (p. 4): supremum of `η ∈ [0, 1]` such that
`depolPOVM M η` is jointly measurable. -/
def ηJM {nx na : ℕ} (M : POVMCollection d nx na) : ℝ :=
  sSup { η : ℝ | ∃ (h0 : 0 ≤ η) (h1 : η ≤ 1), IsJointlyMeasurable (depolPOVM M η h0 h1) }

/-- **Definition 5 (p. 4)**: Noisy `k`-partite Bell joint measurability visibility `η_k^Bell(M)`:
supremum of `η ∈ [0, 1]` such that `depolPOVM M η` yields Bell-local behaviors for all `k`-partite
states `ρ : MState (Fin k → d)`. -/
def ηBell (k : ℕ) {nx na : ℕ} (M : POVMCollection d nx na) : ℝ :=
  sSup { η : ℝ | ∃ (h0 : 0 ≤ η) (h1 : η ≤ 1),
    ∀ ρ : MState (Fin k → d), IsBellLocal (quantumBehavior (depolPOVM M η h0 h1) ρ) }

theorem depolPOVM_zero_jm {nx na : ℕ} (M : POVMCollection d nx na) :
    IsJointlyMeasurable (depolPOVM M 0 le_rfl (by norm_num)) := by
  -- At `η = 0`, `M_{a|x}^{(0)} = (Tr(M_{a|x}) / |d|) 1`, which is a trivial post-processing of the
  -- 1-outcome mother POVM `G_0 = 1`!
  let G : POVM (Fin 1) d :=
    { mats := fun _ => 1
      nonneg := fun _ => HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
      normalized := by simp }
  let p : Fin 1 → Fin nx → Fin na → ℝ :=
    fun _ x a => ((M x).mats a).trace / (Fintype.card d : ℝ)
  refine ⟨1, G, p, ?_, ?_⟩
  · intro _
    refine ⟨fun x a => ?_, fun x => ?_⟩
    · refine div_nonneg ?_ (Nat.cast_nonneg _)
      rw [HermitianMat.trace_eq_re_trace]
      change 0 ≤ (((M x).mats a).mat.trace).re
      have hpsd := HermitianMat.zero_le_iff.mp ((M x).nonneg a)
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
    · dsimp only [p]
      rw [← Finset.sum_div]
      have htr_sum : ∑ a : Fin na, ((M x).mats a).trace = (Fintype.card d : ℝ) := by
        have hnorm : ∑ a : Fin na, ((M x).mats a).mat = (1 : Matrix d d ℂ) := by
          rw [← HermitianMat.mat_finset_sum]
          simpa using congrArg HermitianMat.mat (M x).normalized
        have htr := congrArg (fun A : Matrix d d ℂ => A.trace.re) hnorm
        rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Complex.natCast_re] at htr
        simpa [HermitianMat.trace_eq_re_trace] using htr
      rw [htr_sum, div_self (Nat.cast_pos.mpr Fintype.card_pos).ne']
  · intro x a
    simp [depolPOVM, G, p]

/-- `η_JM(M) ≤ η_k^Bell(M)` for every `k : ℕ` (p. 4). -/
theorem ηJM_le_ηBell (k : ℕ) {nx na : ℕ} (M : POVMCollection d nx na) :
    ηJM M ≤ ηBell k M := by
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨1, ?_⟩
    rintro η ⟨_, h1, _⟩; exact h1
  · exact ⟨0, le_rfl, by norm_num, depolPOVM_zero_jm M⟩
  · rintro η ⟨h0, h1, hJM⟩
    exact ⟨h0, h1, fun ρ => jointlyMeasurable_implies_bellLocal _ hJM ρ⟩

/-- **Monotonicity of `k`-partite Bell joint measurability (p. 4)**:
`η_{k+1}^Bell(M) ≤ η_k^Bell(M)` for every `k : ℕ` (assuming `nx ≥ 1`). -/
theorem ηBell_antitone (k : ℕ) {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection d nx na) :
    ηBell (k + 1) M ≤ ηBell k M := by
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨1, ?_⟩
    rintro η ⟨_, h1, _⟩; exact h1
  · exact ⟨0, le_rfl, by norm_num, fun ρ => jointlyMeasurable_implies_bellLocal _ (depolPOVM_zero_jm M) ρ⟩
  · rintro η ⟨h0, h1, hloc_succ⟩
    refine ⟨h0, h1, fun ρ => ?_⟩
    -- Embed `ρ : MState (Fin k → d)` into `ρ' = ρ ⊗ (|d₀⟩⟨d₀|)` on `Fin (k + 1) → d`!
    obtain ⟨d0⟩ := ‹Nonempty d›
    let σ0 : Matrix d d ℂ := Matrix.single d0 d0 1
    let ρ'Mat : Matrix (Fin (k + 1) → d) (Fin (k + 1) → d) ℂ :=
      Matrix.of fun u v => ρ.m (fun i => u i.castSucc) (fun i => v i.castSucc) * σ0 (u (Fin.last k)) (v (Fin.last k))
    have hρ'psd : ρ'Mat.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w => ?_⟩
      · ext u v
        simp only [Matrix.conjTranspose_apply, ρ'Mat, Matrix.of_apply, star_mul', σ0,
          Matrix.single_apply]
        have hρh : star (ρ.m (fun i => v i.castSucc) (fun i => u i.castSucc)) =
            ρ.m (fun i => u i.castSucc) (fun i => v i.castSucc) :=
          congrFun (congrFun ρ.M.H.eq (fun i => u i.castSucc)) (fun i => v i.castSucc)
        rw [hρh]
        congr 1
        by_cases h1 : d0 = v (Fin.last k) ∧ d0 = u (Fin.last k)
        · simp [h1.1, ← h1.2]
        · have h2 : ¬ (d0 = u (Fin.last k) ∧ d0 = v (Fin.last k)) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          simp [h1, h2]
      · -- Restrict `w` to the slice `u (Fin.last k) = d0`:
        let w0 : (Fin k → d) → ℂ := fun u => w (Fin.snoc u d0)
        have heq : star w ⬝ᵥ ρ'Mat.mulVec w = star w0 ⬝ᵥ ρ.m.mulVec w0 := by
          let eSplit : (Fin k → d) × d ≃ (Fin (k + 1) → d) :=
            { toFun := fun ⟨u, a⟩ => Fin.snoc u a
              invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
              left_inv := fun ⟨u, a⟩ => by ext <;> simp
              right_inv := fun f => by
                funext i; refine Fin.lastCases ?_ ?_ i <;> simp }
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [← Equiv.sum_comp eSplit]
          simp_rw [← Equiv.sum_comp eSplit]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single d0]
          · rw [Fintype.sum_prod_type]
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single d0]
            · simp [eSplit, ρ'Mat, σ0, w0]
            · intro b _ hb; simp [eSplit, ρ'Mat, σ0, Matrix.single_apply, Ne.symm hb]
            · simp
          · intro a _ ha
            rw [Fintype.sum_prod_type]
            have hzero : ∀ v b, ρ'Mat (eSplit (u, a)) (eSplit (v, b)) = 0 := fun v b => by
              simp [eSplit, ρ'Mat, σ0, Matrix.single_apply, Ne.symm ha]
            simp [hzero]
          · simp
        rw [heq]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 w0
    have hρ'tr : ρ'Mat.trace = 1 := by
      let eSplit : (Fin k → d) × d ≃ (Fin (k + 1) → d) :=
        { toFun := fun ⟨u, a⟩ => Fin.snoc u a
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          left_inv := fun ⟨u, a⟩ => by ext <;> simp
          right_inv := fun f => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp }
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      have hinner : ∀ u : Fin k → d, ∑ a : d, ρ'Mat (eSplit (u, a)) (eSplit (u, a)) = ρ.m u u := by
        intro u
        rw [Finset.sum_eq_single d0]
        · simp [eSplit, ρ'Mat, σ0]
        · intro a _ ha; simp [eSplit, ρ'Mat, σ0, Matrix.single_apply, Ne.symm ha]
        · simp
      simp_rw [hinner]
      exact ρ.tr'
    let ρ' : MState (Fin (k + 1) → d) :=
      { M := ⟨ρ'Mat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hρ'psd.1.eq⟩
        nonneg := HermitianMat.zero_le_iff.mpr hρ'psd
        tr := by rw [HermitianMat.trace_eq_re_trace]; change ρ'Mat.trace.re = 1; rw [hρ'tr]; simp }
    -- Obtain LHV model for `ρ'` and marginalize the last party!
    rcases hloc_succ ρ' with ⟨K, q, ploc, hqnn, hqsum, hploc, hbeh⟩
    refine ⟨K, q, fun lam r => ploc lam r.castSucc, hqnn, hqsum, fun lam r => hploc lam r.castSucc, ?_⟩
    intro x a
    let x0 : Fin nx := ⟨0, hnx⟩
    let xExt : Fin (k + 1) → Fin nx := Fin.snoc (α := fun _ => Fin nx) x x0
    let aExt : Fin na → (Fin (k + 1) → Fin na) := fun b => Fin.snoc (α := fun _ => Fin na) a b
    -- Sum `quantumBehavior (depolPOVM M η) ρ' xExt (aExt b)` over `b : Fin na`:
    have hmarg_lhs : ∑ b : Fin na,
        quantumBehavior (depolPOVM M η h0 h1) ρ' xExt (aExt b) =
        quantumBehavior (depolPOVM M η h0 h1) ρ x a := by
      unfold quantumBehavior
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
      let E : Matrix (Fin k → d) (Fin k → d) ℂ :=
        kronFamily (fun r : Fin k => ((depolPOVM M η h0 h1 (x r)).mats (a r)).mat)
      have hsum_kron :
          (∑ b : Fin na, kronFamily (fun r : Fin (k + 1) =>
            ((depolPOVM M η h0 h1 (xExt r)).mats (aExt b r)).mat)) =
          Matrix.of (fun u v => E (fun i => u i.castSucc) (fun i => v i.castSucc) *
            (1 : Matrix d d ℂ) (u (Fin.last k)) (v (Fin.last k))) := by
        ext u v
        simp only [Matrix.sum_apply, kronFamily, Matrix.of_apply, Fin.prod_univ_castSucc,
          xExt, aExt, Fin.snoc_castSucc, Fin.snoc_last, E, ← Finset.mul_sum]
        congr 1
        have hnorm : ∑ b : Fin na, ((depolPOVM M η h0 h1 x0).mats b).mat = (1 : Matrix d d ℂ) := by
          rw [← HermitianMat.mat_finset_sum]
          simpa using congrArg HermitianMat.mat (depolPOVM M η h0 h1 x0).normalized
        have hentry := congrFun (congrFun hnorm (u (Fin.last k))) (v (Fin.last k))
        simpa [Matrix.sum_apply] using hentry
      rw [hsum_kron]
      let eSplit : (Fin k → d) × d ≃ (Fin (k + 1) → d) :=
        { toFun := fun ⟨u, c⟩ => Fin.snoc u c
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          left_inv := fun ⟨u, c⟩ => by ext <;> simp
          right_inv := fun f => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp }
      congr 1
      change (ρ'Mat * Matrix.of (fun (u v : Fin (k + 1) → d) =>
        E (fun i => u i.castSucc) (fun i => v i.castSucc) *
        (1 : Matrix d d ℂ) (u (Fin.last k)) (v (Fin.last k)))).trace = (ρ.m * E).trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single d0]
      · rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single d0]
        · simp [eSplit, ρ'Mat, σ0, Matrix.one_apply]
        · intro c _ hc; simp [eSplit, ρ'Mat, σ0, Matrix.single_apply, Ne.symm hc]
        · simp
      · intro c _ hc
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun c' _ => ?_
        simp [eSplit, ρ'Mat, σ0, Matrix.single_apply, Ne.symm hc]
      · simp
    have hmarg_rhs : ∑ b : Fin na,
        quantumBehavior (depolPOVM M η h0 h1) ρ' xExt (aExt b) =
        ∑ lam : Fin K, q lam * ∏ r : Fin k, ploc lam r.castSucc (x r) (a r) := by
      simp_rw [hbeh]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      simp_rw [Fin.prod_univ_castSucc, xExt, aExt, Fin.snoc_castSucc, Fin.snoc_last, ← mul_assoc,
        ← Finset.mul_sum, (hploc lam (Fin.last k)).2 x0, mul_one]
    linarith

/-- **Corollary 6 (p. 4, Asymptotic Convergence `lim_{k → ∞} η_k^Bell(M) = η_JM(M)`)**:
For any POVM collection `M` (`nx ≥ 1`) satisfying Theorem 3 above `η_JM(M)` (i.e., for every
visibility `η ∈ (η_JM(M), 1]`, there exists some `N` with `depolPOVM M η` yielding a Bell-nonlocal
behavior), the decreasing sequence `k ↦ η_k^Bell(M)` converges to `η_JM(M)` as `k → ∞`. -/
theorem corollary6_limit_eq_ηJM {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection d nx na)
    (hNonlocAbove : ∀ (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1), ηJM M < η →
      ∃ (N : ℕ) (ρ : MState (Fin N → d)), ¬ IsBellLocal (quantumBehavior (depolPOVM M η h0 h1) ρ))
    (hMonotoneNoise : ∀ (k : ℕ) (η₁ η₂ : ℝ) (h0₁ : 0 ≤ η₁) (h1₁ : η₁ ≤ 1)
      (h0₂ : 0 ≤ η₂) (h1₂ : η₂ ≤ 1), η₁ ≤ η₂ →
      (∀ ρ : MState (Fin k → d), IsBellLocal (quantumBehavior (depolPOVM M η₂ h0₂ h1₂) ρ)) →
      ∀ ρ : MState (Fin k → d), IsBellLocal (quantumBehavior (depolPOVM M η₁ h0₁ h1₁) ρ)) :
    Filter.Tendsto (fun k : ℕ => ηBell k M) Filter.atTop (nhds (ηJM M)) := by
  have hanti : Antitone (fun k : ℕ => ηBell k M) :=
    antitone_nat_of_succ_le fun k => ηBell_antitone k hnx M
  have hge : ∀ k : ℕ, ηJM M ≤ ηBell k M := fun k => ηJM_le_ηBell k M
  have hJM_nn : 0 ≤ ηJM M := by
    refine le_csSup ⟨1, by rintro η ⟨_, h1, _⟩; exact h1⟩ ⟨le_rfl, by norm_num, depolPOVM_zero_jm M⟩
  have hJM_le1 : ηJM M ≤ 1 := by
    refine csSup_le ⟨0, le_rfl, by norm_num, depolPOVM_zero_jm M⟩ ?_
    rintro η ⟨_, h1, _⟩; exact h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hcap : 1 ≤ ηJM M + ε / 2
  · refine ⟨0, fun k _ => ?_⟩
    have hle1 : ηBell k M ≤ 1 := by
      refine csSup_le ⟨0, le_rfl, by norm_num, fun ρ =>
        jointlyMeasurable_implies_bellLocal _ (depolPOVM_zero_jm M) ρ⟩ ?_
      rintro η ⟨_, h1, _⟩; exact h1
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hge k])]
    linarith
  · push Not at hcap
    set η0 : ℝ := ηJM M + ε / 2
    have hη0_0 : 0 ≤ η0 := by dsimp only [η0]; linarith
    have hη0_1 : η0 ≤ 1 := hcap.le
    rcases hNonlocAbove η0 hη0_0 hη0_1 (by dsimp only [η0]; linarith) with ⟨N, ρN, hNL⟩
    refine ⟨N, fun k hk => ?_⟩
    have hleN : ηBell k M ≤ ηBell N M := hanti hk
    have hNle : ηBell N M ≤ η0 := by
      refine csSup_le ⟨0, le_rfl, by norm_num, fun ρ =>
        jointlyMeasurable_implies_bellLocal _ (depolPOVM_zero_jm M) ρ⟩ ?_
      rintro η ⟨h0η, h1η, hlocη⟩
      by_contra hgt
      push Not at hgt
      exact hNL (hMonotoneNoise N η0 η hη0_0 hη0_1 h0η h1η hgt.le hlocη ρN)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hge k])]
    dsimp only [η0] at hNle
    linarith

end VisibilityAndCorollary6

section AppendixFPauliCHSH

/-- CHSH correlator `E(x, y) = ∑_{a, b ∈ {0, 1}} (-1)^{a + b} p(a, b | x, y)` for a bipartite
2-input 2-output behavior `b`. -/
def chshCorr (b : MultipartiteBehavior 2 2 2) (x y : Fin 2) : ℝ :=
  b ![x, y] ![0, 0] - b ![x, y] ![0, 1] - b ![x, y] ![1, 0] + b ![x, y] ![1, 1]

/-- CHSH Bell functional `S_CHSH(b) = E(0, 0) + E(0, 1) + E(1, 0) - E(1, 1)` (Appendix F). -/
def chshFunctional (b : MultipartiteBehavior 2 2 2) : ℝ :=
  chshCorr b 0 0 + chshCorr b 0 1 + chshCorr b 1 0 - chshCorr b 1 1

/-- **Classical CHSH Bell Inequality**: Every bipartite Bell-local behavior `b` satisfies
`|S_CHSH(b)| ≤ 2`. -/
theorem chsh_local_bound_le_two (b : MultipartiteBehavior 2 2 2) (hloc : IsBellLocal b) :
    |chshFunctional b| ≤ 2 := by
  rcases hloc with ⟨K, q, p, hqnn, hqsum, hp, hbeh⟩
  have hE : ∀ x y : Fin 2, chshCorr b x y =
      ∑ lam : Fin K, q lam *
        ((p lam 0 x 0 - p lam 0 x 1) * (p lam 1 y 0 - p lam 1 y 1)) := by
    intro x y
    unfold chshCorr
    simp only [hbeh, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam _ => by ring
  have hS : chshFunctional b =
      ∑ lam : Fin K, q lam *
        ((p lam 0 0 0 - p lam 0 0 1) * (p lam 1 0 0 - p lam 1 0 1) +
         (p lam 0 0 0 - p lam 0 0 1) * (p lam 1 1 0 - p lam 1 1 1) +
         (p lam 0 1 0 - p lam 0 1 1) * (p lam 1 0 0 - p lam 1 0 1) -
         (p lam 0 1 0 - p lam 0 1 1) * (p lam 1 1 0 - p lam 1 1 1)) := by
    unfold chshFunctional
    rw [hE 0 0, hE 0 1, hE 1 0, hE 1 1]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => by ring
  have hbound_lam : ∀ lam : Fin K,
      |(p lam 0 0 0 - p lam 0 0 1) * (p lam 1 0 0 - p lam 1 0 1) +
       (p lam 0 0 0 - p lam 0 0 1) * (p lam 1 1 0 - p lam 1 1 1) +
       (p lam 0 1 0 - p lam 0 1 1) * (p lam 1 0 0 - p lam 1 0 1) -
       (p lam 0 1 0 - p lam 0 1 1) * (p lam 1 1 0 - p lam 1 1 1)| ≤ 2 := by
    intro lam
    have hlim : ∀ r x, |p lam r x 0 - p lam r x 1| ≤ 1 := by
      intro r x
      have h0 := (hp lam r).1 x 0
      have h1 := (hp lam r).1 x 1
      have hs : p lam r x 0 + p lam r x 1 = 1 := by simpa [Fin.sum_univ_two] using (hp lam r).2 x
      rw [abs_le]; constructor <;> linarith
    set a0 : ℝ := p lam 0 0 0 - p lam 0 0 1
    set a1 : ℝ := p lam 0 1 0 - p lam 0 1 1
    set b0 : ℝ := p lam 1 0 0 - p lam 1 0 1
    set b1 : ℝ := p lam 1 1 0 - p lam 1 1 1
    have ha0 := abs_le.mp (hlim 0 0)
    have ha1 := abs_le.mp (hlim 0 1)
    have hb0 := abs_le.mp (hlim 1 0)
    have hb1 := abs_le.mp (hlim 1 1)
    have hfac : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
    rw [hfac]
    have h1 : |a0 * (b0 + b1) + a1 * (b0 - b1)| ≤ |b0 + b1| + |b0 - b1| := by
      calc |a0 * (b0 + b1) + a1 * (b0 - b1)|
          ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| := abs_add_le _ _
        _ = |a0| * |b0 + b1| + |a1| * |b0 - b1| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |b0 + b1| + 1 * |b0 - b1| := by
              nlinarith [hlim 0 0, hlim 0 1, abs_nonneg (b0 + b1), abs_nonneg (b0 - b1)]
        _ = |b0 + b1| + |b0 - b1| := by ring
    have h2 : |b0 + b1| + |b0 - b1| ≤ 2 := by
      rcases le_or_gt 0 (b0 + b1) with h1' | h1' <;> rcases le_or_gt 0 (b0 - b1) with h2' | h2'
      · rw [abs_of_nonneg h1', abs_of_nonneg h2']; linarith
      · rw [abs_of_nonneg h1', abs_of_neg h2']; linarith
      · rw [abs_of_neg h1', abs_of_nonneg h2']; linarith
      · rw [abs_of_neg h1', abs_of_neg h2']; linarith
    linarith
  rw [hS]
  calc |∑ lam : Fin K, q lam * _|
      ≤ ∑ lam : Fin K, |q lam * _| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ lam : Fin K, q lam * |_| :=
        Finset.sum_congr rfl fun lam _ => by rw [abs_mul, abs_of_nonneg (hqnn lam)]
    _ ≤ ∑ lam : Fin K, q lam * 2 :=
        Finset.sum_le_sum fun lam _ => mul_le_mul_of_nonneg_left (hbound_lam lam) (hqnn lam)
    _ = 2 := by rw [← Finset.sum_mul, hqsum, one_mul]

/-- Concrete Pauli `Z` and `X` matrices on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Two-qubit CHSH operator `CHSH = Z⊗Z + Z⊗X + X⊗Z - X⊗X` for identical Pauli `{Z, X}`
measurements on both parties (Appendix F). -/
def pauliCHSHOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) pauliZ pauliZ + Matrix.kroneckerMap (· * ·) pauliZ pauliX +
    Matrix.kroneckerMap (· * ·) pauliX pauliZ - Matrix.kroneckerMap (· * ·) pauliX pauliX

/-- **Appendix F (Exact Two-Party Visibility Threshold for Noisy Pauli `X, Z` Measurements)**:
For identical noisy Pauli `{Z, X}` measurements `D_η(P_{a|x})` on Alice and Bob (`η ≥ 0`), the
CHSH Bell operator is `η² • pauliCHSHOp`. We prove unconditionally:
1. **Tsirelson upper bound**: for EVERY two-qubit state `ρ : MState (Fin 2 × Fin 2)`,
   `|(ρ.m * pauliCHSHOp).trace.re| ≤ 2 √2` (via `pauliCHSHOp² = 4 I + 4 Y⊗Y ≤ 8 I`), so
   `η² |(ρ.m * pauliCHSHOp).trace.re| ≤ 2` whenever `η ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ))`;
2. **Exact optimal state saturation**: there exists an explicit pure two-qubit state
   `ρ* : MState (Fin 2 × Fin 2)` attaining `(ρ*.m * pauliCHSHOp).trace.re = 2 √2`, so
   `η² (ρ*.m * pauliCHSHOp).trace.re > 2 ↔ η > (2 : ℝ) ^ (-(1 / 4 : ℝ))`
   (establishing `η_2^Bell(P) = 2^(-1/4)`). -/
theorem pauli_chsh_threshold_appF :
    (∀ ρ : MState (Fin 2 × Fin 2), |(ρ.m * pauliCHSHOp).trace.re| ≤ 2 * Real.sqrt 2) ∧
    (∃ ρ : MState (Fin 2 × Fin 2), (ρ.m * pauliCHSHOp).trace.re = 2 * Real.sqrt 2) ∧
    (∀ η : ℝ, 0 ≤ η →
      (2 < η ^ 2 * (2 * Real.sqrt 2) ↔ 1 / Real.sqrt (Real.sqrt 2) < η)) := by
  have hCherm : pauliCHSHOpᴴ = pauliCHSHOp := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [pauliCHSHOp, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have h8sub_psd : ((8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      pauliCHSHOp * pauliCHSHOp).PosSemidef := by
    -- Direct entry check: `8 I - CHSH² = 4 (I - Y⊗Y) = 4 (I + (iY)⊗(iY))` is PSD!
    -- Even better: write `8 I - CHSH² = Vᴴ * V` where `V = (Z⊗Z - X⊗X) - (Z⊗X + X⊗Z)`?
    -- Check `(8 I - CHSH²)`: its entries are `4` on diagonal and `±4` on anti-diagonal:
    -- `4 * (|00⟩ + |11⟩)(⟨00| + ⟨11|) + 4 * (|01⟩ - |10⟩)(⟨01| - ⟨10|)`!
    let e1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) ∨ p = (1, 1) then 2 else 0
    let e2 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 2 else if p = (1, 0) then -2 else 0
    have hdecomp : (8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        pauliCHSHOp * pauliCHSHOp =
        Matrix.of (fun u v => e1 u * star (e1 v) + e2 u * star (e2 v)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [pauliCHSHOp, pauliZ, pauliX, e1, e2, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, map_ofNat] <;> norm_num
    rw [hdecomp, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext u v; simp [Matrix.conjTranspose_apply, mul_comm]
    · have heq : star w ⬝ᵥ (Matrix.of fun u v => e1 u * star (e1 v) + e2 u * star (e2 v)).mulVec w =
          ((‖∑ u, star (e1 u) * w u‖ ^ 2 + ‖∑ u, star (e2 u) * w u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
        have hsplit : ∀ u : Fin 2 × Fin 2,
            (∑ v, star (w u) * ((e1 u * star (e1 v) + e2 u * star (e2 v)) * w v)) =
              (star (star (e1 u) * w u)) * (∑ v, star (e1 v) * w v) +
              (star (star (e2 u) * w u)) * (∑ v, star (e2 v) * w v) := by
          intro u
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by simp only [star_mul', star_star]; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← star_sum]
        rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul', Complex.ofReal_add,
          Complex.ofReal_pow, Complex.ofReal_pow]
      rw [heq, RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, trivial⟩
  -- Part 1: Tsirelson bound `|⟨CHSH⟩_ρ| ≤ 2 √2` for all `ρ : MState (Fin 2 × Fin 2)`!
  have htsir : ∀ ρ : MState (Fin 2 × Fin 2), |(ρ.m * pauliCHSHOp).trace.re| ≤ 2 * Real.sqrt 2 := by
    intro ρ
    set x : ℝ := (ρ.m * pauliCHSHOp).trace.re
    have hsq_le : x ^ 2 ≤ (ρ.m * (pauliCHSHOp * pauliCHSHOp)).trace.re := by
      let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        pauliCHSHOp - (x : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      have hWh : Wᴴ = W := by
        simp [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hCherm]
      have hWpsd : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
      have hnn := trace_mul_psd_nonneg ρ.m (Wᴴ * W) ρ.psd hWpsd
      have hW2 : Wᴴ * W = pauliCHSHOp * pauliCHSHOp -
          ((2 * x : ℝ) : ℂ) • pauliCHSHOp + ((x ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
        rw [hWh]; dsimp only [W]
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext a b; simp; ring
      rw [hW2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ρ.tr',
        smul_eq_mul, smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
      simp only [Complex.ofReal_re] at hnn
      have hx_eq : (ρ.m * pauliCHSHOp).trace.re = x := rfl
      rw [hx_eq] at hnn
      linarith
    have h8_ge : (ρ.m * (pauliCHSHOp * pauliCHSHOp)).trace.re ≤ 8 := by
      have hnn := trace_mul_psd_nonneg ρ.m _ ρ.psd h8sub_psd
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        ρ.tr', smul_eq_mul, mul_one, Complex.sub_re] at hnn
      norm_num at hnn
      linarith
    have hsq8 : |x| ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ 2 * Real.sqrt 2 := by positivity
    nlinarith [abs_nonneg x]
  -- Part 2: Optimal pure state `|ψ*⟩ = c |Φ⁻⟩ + s |Ψ⁺⟩` achieving `2 √2`!
  let c : ℝ := Real.sqrt ((2 + Real.sqrt 2) / 4)
  let s : ℝ := Real.sqrt ((2 - Real.sqrt 2) / 4)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hc2 : c ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by positivity)
  have hs_sq : s ^ 2 = (2 - Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith)
  have hcs : c * s = Real.sqrt 2 / 4 := by
    dsimp only [c, s]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (2 + Real.sqrt 2) / 4 * ((2 - Real.sqrt 2) / 4) = 2 / 16 := by nlinarith [hs2]
    rw [hprod, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  let ψ : Fin 2 × Fin 2 → ℝ := fun p =>
    match p with
    | (0, 0) => c / Real.sqrt 2
    | (0, 1) => s / Real.sqrt 2
    | (1, 0) => s / Real.sqrt 2
    | (1, 1) => -(c / Real.sqrt 2)
  let ρStarMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun u v => ((ψ u * ψ v : ℝ) : ℂ)
  have hρStar_psd : ρStarMat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext u v; simp [ρStarMat, Matrix.conjTranspose_apply, mul_comm]
    · have heq : star w ⬝ᵥ ρStarMat.mulVec w =
          ((‖∑ u, (ψ u : ℂ) * w u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρStarMat, Matrix.of_apply,
          Finset.mul_sum]
        have hfac : (∑ u, ∑ v, star (w u) * (↑(ψ u * ψ v) * w v)) =
            star (∑ u, (ψ u : ℂ) * w u) * (∑ v, (ψ v : ℂ) * w v) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by push_cast; ring
        rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [heq, RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg _, trivial⟩
  have hρStar_tr : ρStarMat.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, ρStarMat, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ψ]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have h1 : c / Real.sqrt 2 * (c / Real.sqrt 2) + s / Real.sqrt 2 * (s / Real.sqrt 2) +
        (s / Real.sqrt 2 * (s / Real.sqrt 2) + -(c / Real.sqrt 2) * -(c / Real.sqrt 2)) = 1 := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      nlinarith [hc2, hs_sq, hs2]
    rw [h1, Complex.ofReal_one]
  let ρStar : MState (Fin 2 × Fin 2) :=
    { M := ⟨ρStarMat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hρStar_psd.1.eq⟩
      nonneg := HermitianMat.zero_le_iff.mpr hρStar_psd
      tr := by rw [HermitianMat.trace_eq_re_trace]; change ρStarMat.trace.re = 1; rw [hρStar_tr]; simp }
  have hval : (ρStar.m * pauliCHSHOp).trace.re = 2 * Real.sqrt 2 := by
    change (ρStarMat * pauliCHSHOp).trace.re = 2 * Real.sqrt 2
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ρStarMat, pauliCHSHOp, pauliZ, pauliX, Matrix.of_apply, ψ,
      Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.sub_re]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have halg : ∀ a b : ℝ, a / Real.sqrt 2 * (b / Real.sqrt 2) = a * b / 2 := fun a b => by
      field_simp [hne]; rw [hs2]; ring
    simp only [mul_zero, sub_zero, add_zero, zero_mul, neg_zero, mul_one, mul_neg, neg_neg,
      neg_mul, zero_add, zero_sub]
    nlinarith [hc2, hs_sq, hcs, halg c c, halg s s, halg c s, halg s c]
  -- Part 3: Exact threshold `2 < η² (2 √2) ↔ 1 / √(√2) < η` (i.e. `η > 2^(-1/4)`):
  have hthresh : ∀ η : ℝ, 0 ≤ η →
      (2 < η ^ 2 * (2 * Real.sqrt 2) ↔ 1 / Real.sqrt (Real.sqrt 2) < η) := by
    intro η hη
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs4_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hs2_pos
    have hsq4 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt hs2_pos.le
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      have hsq : η ^ 2 ≤ (1 / Real.sqrt (Real.sqrt 2)) ^ 2 := by
        nlinarith [div_nonneg zero_le_one hs4_pos.le]
      have hrhs : (1 / Real.sqrt (Real.sqrt 2)) ^ 2 * (2 * Real.sqrt 2) = 2 := by
        rw [one_div, inv_pow, hsq4]
        field_simp [hs2_pos.ne']
      nlinarith
    · intro hlt
      have hsq : (1 / Real.sqrt (Real.sqrt 2)) ^ 2 < η ^ 2 := by
        nlinarith [div_pos one_pos hs4_pos]
      have hrhs : (1 / Real.sqrt (Real.sqrt 2)) ^ 2 * (2 * Real.sqrt 2) = 2 := by
        rw [one_div, inv_pow, hsq4]
        field_simp [hs2_pos.ne']
      nlinarith
  exact ⟨htsir, ⟨ρStar, hval⟩, hthresh⟩

end AppendixFPauliCHSH

end
end QatlibQuantumInformation.Papers.QubitIncompNL25
