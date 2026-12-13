module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Measurement Incompatibility is Strictly Stronger than Disturbance

Formalization of Marco Erba, Paolo Perinotti, Davide Rolino, and Alessandro Tosini,
*"Measurement incompatibility is strictly stronger than disturbance"*,
Phys. Rev. A 109, 022239 (2024), `arXiv:2305.16931v5`.

## Main Results Formalized

1. **General Causal OPTs — Incompatibility Implies Irreversibility (Secs. III, IV.A, App. A)**:
   - `CausalOPT`: abstract causal operational probabilistic theory with sequential/parallel
     composition, unique deterministic effect `detEff`, coarse-graining, observation
     compatibility (`CompatibleObs`), test non-exclusion (`DoesNotExclude`, Eqs. (1)–(2)),
     and intrinsic irreversibility (`IntrinsicallyIrreversible`).
   - `lemma1_non_exclusion_id_implies_all` (**Lemma 1**, App. A): a test that does not
     exclude the identity test does not exclude any other test; hence
     `intrinsicallyIrreversible_iff_excludes_id`.
   - `non_excluding_tests_induce_compatible_obs` & `incompatibility_implies_irreversibility`
     (**Sec. IV.A**, Eq. (3)): incompatible observation tests induce measure-and-prepare tests
     with nontrivial output that mutually exclude each other, so
     `HasIncompatibility → HasIrreversibility`.
   - `atomic_identity_implies_irreversibility` (**Sec. IV.B**): in any causal OPT, if a system
     has atomic identity and admits a nontrivial observation test, that test is intrinsically
     irreversible.
2. **Bipartite Permutation Decomposition (App. B, Theorem 1, Eq. (B1))**:
   - `theorem1_bipartite_perm_decomp_eqB1`: every bijection `σ : A ⊕ B ≃ C ⊕ D` factors as
     `(S₄ ⊕ S₂) ∘ (id ⊕ swap ⊕ id) ∘ (S₃ ⊕ S₁)` across the four subsets of wires.
3. **Minimal Classical Theory (MCT) Concrete `CausalOPT` Instance (Secs. IV.B, V, Apps. C & D)**:
   - Explicit construction of `MCT : CausalOPT` with finite classical systems (`List ℕ+`),
     classical probability kernels, and MCT tests in canonical through-wire + destroy/reprepare
     normal form (Theorems 2–4, Lemma 2, Eq. (4), Eq. (C5)).
   - `mct_all_obs_compatible` (**App. D.1**): `¬ MCT.HasIncompatibility`.
   - `mct_identity_atomic` (**Sec. IV.B, Eq. (5)**): on every atomic system of dimension `D ≥ 2`,
     the identity transformation is atomic.
   - `mct_has_irreversibility` (**Sec. IV.B**): `MCT.HasIrreversibility`.
   - `mct_no_info_without_disturbance` (**Sec. V**): every non-disturbing MCT test on a system
     of dimension `D ≥ 2` produces a state-independent (trivial) observation.
   - `mct_no_broadcasting` (**Sec. V**): no deterministic MCT channel `A → A ⊠ A` broadcasts
     states of a nontrivial atomic system (`D ≥ 2`).
   - `mct_det_channel_closed` (**Theorem 3**, App. C.1): deterministic MCT channels on any atomic
     system of dimension `D ≥ 2` form a closed subset under pointwise limits.
   - `incompatibility_strictly_stronger_than_disturbance`: unified separation theorem combining
     the general implication (`HasIncompatibility → HasIrreversibility`) with the explicit
     `MCT` counterexample (`¬ MCT.HasIncompatibility ∧ MCT.HasIrreversibility`).
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.IncompDisturb24

open scoped BigOperators

/-!
## Section 1: Abstract Causal OPT Framework, Lemma 1, and Incompatibility ⇒ Irreversibility
-/

/-- Abstract causal operational probabilistic theory (OPT) capturing Sections II–IV.A and
Appendix A of Erba et al. (2024). -/
structure CausalOPT where
  /-- Collection of systems `Sys(Θ)`. -/
  Sys : Type
  /-- Trivial system `I`. -/
  triv : Sys
  /-- Parallel composition of systems `A ⊠ B`. -/
  prod : Sys → Sys → Sys
  /-- Space of transformations `Transf(A → B)` with real scalar multiplication and finite sums. -/
  Transf : Sys → Sys → Type
  addCommMonoid : ∀ A B, AddCommMonoid (Transf A B)
  smulReal : ∀ A B, SMul ℝ (Transf A B)
  /-- Identity transformation `I_A`. -/
  idT : ∀ A, Transf A A
  /-- Sequential composition `G ∘ F`. -/
  comp : ∀ {A B C}, Transf B C → Transf A B → Transf A C
  /-- Parallel composition `F ⊠ G`. -/
  par : ∀ {A B C D}, Transf A C → Transf B D → Transf (prod A B) (prod C D)
  /-- Unique deterministic effect `(e|_A : A → I` (causality). -/
  detEff : ∀ A, Transf A triv
  /-- Strict unit laws for the trivial system `I`. -/
  prod_triv_right : ∀ A, prod A triv = A
  prod_triv_left : ∀ A, prod triv A = A
  /-- Admissible tests `IsTest A B X T`: a finite family `T : X → Transf A B`. -/
  IsTest : ∀ {A B : Sys} {X : Type} [Fintype X], (X → Transf A B) → Prop
  /-- Every identity singleton `{I_A}` is a test. -/
  isTest_id : ∀ A, IsTest (A := A) (B := A) (X := PUnit) (fun _ => idT A)
  /-- Sequential composition of tests is a test. -/
  isTest_comp : ∀ {A B C : Sys} {X Y : Type} [Fintype X] [Fintype Y]
    {T : X → Transf A B} {G : Y → Transf B C},
    IsTest T → IsTest G →
    IsTest (X := X × Y) (fun p => comp (G p.2) (T p.1))
  /-- Sequential composition with a deterministic transformation preserves being a test. -/
  isTest_comp_det_left : ∀ {A B C : Sys} {X : Type} [Fintype X]
    {T : X → Transf A B} {g : Transf B C},
    IsTest T → IsTest (X := PUnit) (fun _ => g) →
    IsTest (X := X) (fun x => comp g (T x))
  /-- Deterministic effect `{e_A}` is a test. -/
  isTest_detEff : ∀ A, IsTest (X := PUnit) (fun _ => detEff A)
  /-- Coarse-graining along any map `f : Z → Y` preserves being a test. -/
  isTest_coarse : ∀ {A B : Sys} {Z Y : Type} [Fintype Z] [Fintype Y] [DecidableEq Y]
    {T : Z → Transf A B},
    IsTest T → ∀ (f : Z → Y),
    IsTest (X := Y) (fun y => @Finset.sum Z _ (addCommMonoid A B)
      (Finset.univ.filter fun z => f z = y) T)
  /-- Categorical & linearity laws for `comp`, `idT`, `detEff`, and `smulReal`. -/
  comp_id_left : ∀ {A B} (f : Transf A B), comp (idT B) f = f
  comp_id_right : ∀ {A B} (f : Transf A B), comp f (idT A) = f
  comp_assoc : ∀ {A B C D} (h : Transf C D) (g : Transf B C) (f : Transf A B),
    comp h (comp g f) = comp (comp h g) f
  comp_add_left : ∀ {A B C} (g₁ g₂ : Transf B C) (f : Transf A B),
    @Eq (Transf A C)
      (comp (@HAdd.hAdd _ _ _ (@instHAdd _ (addCommMonoid B C).toAdd) g₁ g₂) f)
      (@HAdd.hAdd _ _ _ (@instHAdd _ (addCommMonoid A C).toAdd) (comp g₁ f) (comp g₂ f))
  comp_add_right : ∀ {A B C} (g : Transf B C) (f₁ f₂ : Transf A B),
    @Eq (Transf A C)
      (comp g (@HAdd.hAdd _ _ _ (@instHAdd _ (addCommMonoid A B).toAdd) f₁ f₂))
      (@HAdd.hAdd _ _ _ (@instHAdd _ (addCommMonoid A C).toAdd) (comp g f₁) (comp g f₂))
  comp_zero_right : ∀ {A B C} (g : Transf B C),
    @Eq (Transf A C)
      (comp g (@Zero.zero _ (addCommMonoid A B).toZero))
      (@Zero.zero _ (addCommMonoid A C).toZero)
  comp_zero_left : ∀ {A B C} (f : Transf A B),
    @Eq (Transf A C)
      (comp (@Zero.zero _ (addCommMonoid B C).toZero) f)
      (@Zero.zero _ (addCommMonoid A C).toZero)
  comp_smul_right : ∀ {A B C} (c : ℝ) (g : Transf B C) (f : Transf A B),
    @Eq (Transf A C)
      (comp g (@HSMul.hSMul ℝ _ _ (@instHSMul _ _ (smulReal A B)) c f))
      (@HSMul.hSMul ℝ _ _ (@instHSMul _ _ (smulReal A C)) c (comp g f))
  /-- Causality: every deterministic state `ρ : I → B` satisfies `(e|_B ∘ |ρ) = I_I`. -/
  detEff_state : ∀ {B} (ρ : Transf triv B),
    IsTest (X := PUnit) (fun _ => ρ) → comp (detEff B) ρ = idT triv
  /-- Causality on effects: `(e|_B ∘ (I_B ⊠ (e|_E)) = (e|_{B⊠E})` (up to `prod_triv_right`). -/
  detEff_par_right : ∀ (B E : Sys),
    comp (detEff B) (cast (by rw [prod_triv_right]) (par (idT B) (detEff E))) =
      detEff (prod B E)
  /-- Causality on tests: the sum of `(e|_C ∘ P_y)` over all `y` equals `(e|_D)`. -/
  detEff_test_sum : ∀ {D C : Sys} {Y : Type} [Fintype Y] {P : Y → Transf D C},
    IsTest P →
    @Finset.sum Y _ (addCommMonoid D triv) Finset.univ (fun y => comp (detEff C) (P y)) = detEff D

namespace CausalOPT

/-- Local `AddCommMonoid` and `SMul ℝ` instances for `Θ.Transf A B`. -/
instance instAddCommMonoidTransf (Θ : CausalOPT) (A B : Θ.Sys) :
    AddCommMonoid (Θ.Transf A B) := Θ.addCommMonoid A B

instance instSMulRealTransf (Θ : CausalOPT) (A B : Θ.Sys) :
    SMul ℝ (Θ.Transf A B) := Θ.smulReal A B

theorem comp_finset_sum_right (Θ : CausalOPT) {A B C : Θ.Sys} {ι : Type} (s : Finset ι)
    (g : Θ.Transf B C) (f : ι → Θ.Transf A B) :
    Θ.comp g (∑ i ∈ s, f i) = ∑ i ∈ s, Θ.comp g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Θ.comp_zero_right g
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Θ.comp_add_right, ih]

theorem comp_finset_sum_left (Θ : CausalOPT) {A B C : Θ.Sys} {ι : Type} (s : Finset ι)
    (g : ι → Θ.Transf B C) (f : Θ.Transf A B) :
    Θ.comp (∑ i ∈ s, g i) f = ∑ i ∈ s, Θ.comp (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Θ.comp_zero_left f
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Θ.comp_add_left, ih]

/-- **Compatibility of observation tests** (Sec. III):
Two observation tests `a : X → Transf A I` and `b : Y → Transf A I` are compatible if there
exists a joint observation test `c : X × Y → Transf A I` whose marginals recover `a` and `b`. -/
def CompatibleObs (Θ : CausalOPT) {A : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y]
    (a : X → Θ.Transf A Θ.triv) (b : Y → Θ.Transf A Θ.triv) : Prop :=
  ∃ c : X × Y → Θ.Transf A Θ.triv,
    Θ.IsTest c ∧
    (∀ x : X, a x = ∑ y : Y, c (x, y)) ∧
    (∀ y : Y, b y = ∑ x : X, c (x, y))

/-- A causal OPT **has incompatibility** if some system admits two incompatible observation tests. -/
def HasIncompatibility (Θ : CausalOPT) : Prop :=
  ∃ (A : Θ.Sys) (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (a : X → Θ.Transf A Θ.triv) (b : Y → Θ.Transf A Θ.triv),
    Θ.IsTest a ∧ Θ.IsTest b ∧ ¬ Θ.CompatibleObs a b

/-- Partial discard `(I_B ⊠ (e|_E) : B ⊠ E → B`. -/
def discardRight (Θ : CausalOPT) (B E : Θ.Sys) : Θ.Transf (Θ.prod B E) B :=
  cast (by rw [Θ.prod_triv_right]) (Θ.par (Θ.idT B) (Θ.detEff E))

/-- **Non-exclusion of tests (Eqs. (1)–(2) of Erba et al. 2024)**:
Test `A_X : A → B` does not exclude `B_Y : A → C` if there exist an ancilla `E`, a finite
index `Z`, a test `C_Z : A → B ⊠ E`, a partition assignment `part : Z → X`, and conditional
postprocessings `P_Y^{(z)} : B ⊠ E → C` whose composition with `C_Z` forms an admissible
joint test `(z, y) ↦ P_y^{(z)} ∘ C_z` in `Θ`, such that:
- Eq. (1): `A_x = ∑_{z : part z = x} (I_B ⊠ e_E) ∘ C_z` for all `x ∈ X`;
- Eq. (2): `B_y = ∑_{z ∈ Z} P_y^{(z)} ∘ C_z` for all `y ∈ Y`. -/
def DoesNotExclude (Θ : CausalOPT) {A B C : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X]
    (AX : X → Θ.Transf A B) (BY : Y → Θ.Transf A C) : Prop :=
  ∃ (E : Θ.Sys) (Z : Type) (_ : Fintype Z)
    (CZ : Z → Θ.Transf A (Θ.prod B E)) (part : Z → X)
    (P : Z → Y → Θ.Transf (Θ.prod B E) C),
    Θ.IsTest CZ ∧
    (∀ z, Θ.IsTest (P z)) ∧
    Θ.IsTest (X := Z × Y) (fun p => Θ.comp (P p.1 p.2) (CZ p.1)) ∧
    (∀ x : X, AX x = ∑ z ∈ Finset.univ.filter (fun z => part z = x),
      Θ.comp (Θ.discardRight B E) (CZ z)) ∧
    (∀ y : Y, BY y = ∑ z : Z, Θ.comp (P z y) (CZ z))

/-- A test `A_X : A → B` is **intrinsically irreversible** if it excludes some test `B_Y : A → C`. -/
def IntrinsicallyIrreversible (Θ : CausalOPT) {A B : Θ.Sys} {X : Type} [Fintype X] [DecidableEq X]
    (AX : X → Θ.Transf A B) : Prop :=
  ∃ (C : Θ.Sys) (Y : Type) (_ : Fintype Y) (BY : Y → Θ.Transf A C),
    Θ.IsTest BY ∧ ¬ Θ.DoesNotExclude AX BY

/-- A causal OPT **has irreversibility** if it admits at least one intrinsically irreversible test. -/
def HasIrreversibility (Θ : CausalOPT) : Prop :=
  ∃ (A B : Θ.Sys) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (AX : X → Θ.Transf A B),
    Θ.IsTest AX ∧ Θ.IntrinsicallyIrreversible AX

/-- **Lemma 1 (Appendix A of Erba et al. 2024)**:
If a test `A_X : A → B` does not exclude the identity test `{I_A}`, then it does not exclude
any test `B_Y : A → C`. -/
theorem lemma1_non_exclusion_id_implies_all (Θ : CausalOPT)
    {A B C : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {AX : X → Θ.Transf A B} {BY : Y → Θ.Transf A C}
    (hBY : Θ.IsTest BY)
    (hnoId : Θ.DoesNotExclude AX (X := X) (Y := PUnit) (fun _ => Θ.idT A)) :
    Θ.DoesNotExclude AX BY := by
  obtain ⟨E, Z, hFZ, CZ, part, P, hCZ, hP, hJoint, hEq1, hEq2⟩ := hnoId
  refine ⟨E, Z, hFZ, CZ, part, fun z y => Θ.comp (BY y) (P z PUnit.unit), hCZ, ?_, ?_, hEq1, ?_⟩
  · intro z
    classical
    have hcomp := Θ.isTest_comp (hP z) hBY
    have hcg := Θ.isTest_coarse hcomp (fun p : PUnit × Y => p.2)
    have heq : (fun y : Y =>
        ∑ p ∈ Finset.univ.filter (fun p : PUnit × Y => p.2 = y),
          Θ.comp (BY p.2) (P z p.1)) =
        fun y : Y => Θ.comp (BY y) (P z PUnit.unit) := by
      funext y
      have hfilt : (Finset.univ.filter fun p : PUnit × Y => p.2 = y) = {(PUnit.unit, y)} := by
        ext ⟨u, y'⟩; cases u; simp
      rw [hfilt, Finset.sum_singleton]
    rwa [heq] at hcg
  · classical
    have hcomp := Θ.isTest_comp hJoint hBY
    have hcg := Θ.isTest_coarse hcomp (fun p : (Z × PUnit) × Y => (p.1.1, p.2))
    have heq : (fun q : Z × Y =>
        ∑ p ∈ Finset.univ.filter (fun p : (Z × PUnit) × Y => (p.1.1, p.2) = q),
          Θ.comp (BY p.2) (Θ.comp (P p.1.1 p.1.2) (CZ p.1.1))) =
        fun q : Z × Y => Θ.comp (Θ.comp (BY q.2) (P q.1 PUnit.unit)) (CZ q.1) := by
      funext ⟨z, y⟩
      have hfilt : (Finset.univ.filter fun p : (Z × PUnit) × Y => (p.1.1, p.2) = (z, y)) =
          {((z, PUnit.unit), y)} := by
        ext ⟨⟨z', u⟩, y'⟩; cases u; simp
      rw [hfilt, Finset.sum_singleton, Θ.comp_assoc]
    rwa [heq] at hcg
  · intro y
    have hid := hEq2 PUnit.unit
    calc BY y = Θ.comp (BY y) (Θ.idT A) := (Θ.comp_id_right (BY y)).symm
      _ = Θ.comp (BY y) (∑ z : Z, Θ.comp (P z PUnit.unit) (CZ z)) := by rw [← hid]
      _ = ∑ z : Z, Θ.comp (BY y) (Θ.comp (P z PUnit.unit) (CZ z)) :=
            Θ.comp_finset_sum_right Finset.univ (BY y) _
      _ = ∑ z : Z, Θ.comp (Θ.comp (BY y) (P z PUnit.unit)) (CZ z) := by
            refine Finset.sum_congr rfl fun z _ => Θ.comp_assoc _ _ _

/-- **Characterization of Intrinsic Irreversibility (Sec. III)**:
A test `A_X : A → B` is intrinsically irreversible if and only if it excludes the identity test. -/
theorem intrinsicallyIrreversible_iff_excludes_id (Θ : CausalOPT)
    {A B : Θ.Sys} {X : Type} [Fintype X] [DecidableEq X]
    (AX : X → Θ.Transf A B) :
    Θ.IntrinsicallyIrreversible AX ↔
      ¬ Θ.DoesNotExclude AX (Y := PUnit) (fun _ => Θ.idT A) := by
  constructor
  · intro ⟨C, Y, _, BY, hBY, hexcl⟩ hnoId
    exact hexcl (Θ.lemma1_non_exclusion_id_implies_all hBY hnoId)
  · intro hexcl
    exact ⟨A, PUnit, inferInstance, fun _ => Θ.idT A, Θ.isTest_id A, hexcl⟩

/-- **Non-excluding tests induce compatible observations (Sec. IV.A)**:
If `T_X : A → B` does not exclude `G_Y : A → C`, then the induced observation tests
`a_x = (e|_B ∘ T_x` and `b_y = (e|_C ∘ G_y` are compatible. -/
theorem non_excluding_tests_induce_compatible_obs (Θ : CausalOPT)
    {A B C : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {TX : X → Θ.Transf A B} {GY : Y → Θ.Transf A C}
    (hno : Θ.DoesNotExclude TX GY) :
    Θ.CompatibleObs (fun x => Θ.comp (Θ.detEff B) (TX x))
      (fun y => Θ.comp (Θ.detEff C) (GY y)) := by
  obtain ⟨E, Z, hFZ, CZ, part, P, hCZ, hP, hJoint, hEq1, hEq2⟩ := hno
  let d : Z × Y → Θ.Transf A Θ.triv := fun p => Θ.comp (Θ.detEff C) (Θ.comp (P p.1 p.2) (CZ p.1))
  have hd_test : Θ.IsTest d := Θ.isTest_comp_det_left hJoint (Θ.isTest_detEff C)
  let c : X × Y → Θ.Transf A Θ.triv := fun q =>
    ∑ p ∈ Finset.univ.filter (fun p : Z × Y => (part p.1, p.2) = q), d p
  have hc_test : Θ.IsTest c := Θ.isTest_coarse hd_test (fun p : Z × Y => (part p.1, p.2))
  have hc_eq : ∀ (x : X) (y : Y),
      c (x, y) = ∑ z ∈ Finset.univ.filter (fun z : Z => part z = x), d (z, y) := by
    intro x y
    simp only [c]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro ⟨z, y'⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp ⊢
      exact hp.1
    · intro ⟨z₁, y₁⟩ hp₁ ⟨z₂, y₂⟩ hp₂ hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp₁ hp₂
      ext
      · exact hz
      · exact hp₁.2.trans hp₂.2.symm
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨(z, y), by simp [hz], rfl⟩
    · intro ⟨z, y'⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
      rw [hp.2]
  refine ⟨c, hc_test, ?_, ?_⟩
  · intro x
    rw [Finset.sum_congr rfl fun y _ => hc_eq x y, Finset.sum_comm]
    dsimp only
    rw [hEq1 x, Θ.comp_finset_sum_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsum_y : ∑ y : Y, d (z, y) = Θ.comp (Θ.detEff (Θ.prod B E)) (CZ z) := by
      calc ∑ y : Y, Θ.comp (Θ.detEff C) (Θ.comp (P z y) (CZ z))
          = ∑ y : Y, Θ.comp (Θ.comp (Θ.detEff C) (P z y)) (CZ z) := by
              refine Finset.sum_congr rfl fun y _ => Θ.comp_assoc _ _ _
        _ = Θ.comp (∑ y : Y, Θ.comp (Θ.detEff C) (P z y)) (CZ z) :=
              (Θ.comp_finset_sum_left Finset.univ _ (CZ z)).symm
        _ = Θ.comp (Θ.detEff (Θ.prod B E)) (CZ z) := by rw [Θ.detEff_test_sum (hP z)]
    rw [hsum_y, Θ.comp_assoc]
    unfold CausalOPT.discardRight
    rw [Θ.detEff_par_right B E]
  · intro y
    rw [Finset.sum_congr rfl fun x _ => hc_eq x y]
    have hpart : ∑ x : X, ∑ z ∈ Finset.univ.filter (fun z : Z => part z = x), d (z, y) =
        ∑ z : Z, d (z, y) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hpart]
    dsimp only
    rw [hEq2 y, Θ.comp_finset_sum_right]

/-- **Main Theorem 1 (Sec. IV.A of Erba et al. 2024) — Incompatibility Implies Irreversibility**:
In any causal OPT `Θ`, if `Θ` has incompatibility (two incompatible observation tests `a_X, b_Y`),
then `Θ` has irreversibility. Moreover, for any target system `B` admitting a deterministic state
`ρ : I → B`, the measure-and-prepare tests `T_x = ρ ∘ a_x` and `G_y = ρ ∘ b_y` (**Eq. (3)**)
mutually exclude each other and are therefore intrinsically irreversible tests with output `B`. -/
theorem incompatibility_implies_irreversibility (Θ : CausalOPT)
    (hInc : Θ.HasIncompatibility) :
    Θ.HasIrreversibility ∧
    ∀ {A B : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (a : X → Θ.Transf A Θ.triv) (b : Y → Θ.Transf A Θ.triv)
      (ρ : Θ.Transf Θ.triv B),
      Θ.IsTest a → Θ.IsTest b → Θ.IsTest (X := PUnit) (fun _ => ρ) →
      ¬ Θ.CompatibleObs a b →
      ¬ Θ.DoesNotExclude (fun x => Θ.comp ρ (a x)) (fun y => Θ.comp ρ (b y)) := by
  have hmp :
      ∀ {A B : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        (a : X → Θ.Transf A Θ.triv) (b : Y → Θ.Transf A Θ.triv)
        (ρ : Θ.Transf Θ.triv B),
        Θ.IsTest a → Θ.IsTest b → Θ.IsTest (X := PUnit) (fun _ => ρ) →
        ¬ Θ.CompatibleObs a b →
        ¬ Θ.DoesNotExclude (fun x => Θ.comp ρ (a x)) (fun y => Θ.comp ρ (b y)) := by
    intro A B X Y _ _ _ _ a b ρ _ _ hρ hnotComp hno
    have hcomp := Θ.non_excluding_tests_induce_compatible_obs hno
    have hred_a : (fun x => Θ.comp (Θ.detEff B) (Θ.comp ρ (a x))) = a := by
      funext x; rw [Θ.comp_assoc, Θ.detEff_state ρ hρ, Θ.comp_id_left]
    have hred_b : (fun y => Θ.comp (Θ.detEff B) (Θ.comp ρ (b y))) = b := by
      funext y; rw [Θ.comp_assoc, Θ.detEff_state ρ hρ, Θ.comp_id_left]
    rw [hred_a, hred_b] at hcomp
    exact hnotComp hcomp
  refine ⟨?_, hmp⟩
  obtain ⟨A, X, Y, hFX, hFY, a, b, ha, hb, hnotComp⟩ := hInc
  classical
  refine ⟨A, Θ.triv, X, hFX, inferInstance, a, ha, ?_⟩
  refine ⟨Θ.triv, Y, hFY, b, hb, ?_⟩
  have hno := hmp a b (Θ.idT Θ.triv) ha hb (Θ.isTest_id Θ.triv) hnotComp
  simpa [Θ.comp_id_left] using hno

/-- The identity transformation on system `A` is **atomic** (Sec. IV.B) if every test
`T : Z → Transf A A` whose full coarse-graining equals `I_A` satisfies `T_z = p_z • I_A`
for some scalars `p : Z → ℝ`. -/
def IdentityAtomic (Θ : CausalOPT) (A : Θ.Sys) : Prop :=
  ∀ (Z : Type) [Fintype Z] (T : Z → Θ.Transf A A),
    Θ.IsTest T → ∑ z : Z, T z = Θ.idT A →
    ∃ p : Z → ℝ, ∀ z : Z, T z = p z • Θ.idT A

/-- An observation test `a : X → Transf A I` is **trivial** if every effect is proportional
to the deterministic effect `detEff A`. -/
def IsTrivialObs (Θ : CausalOPT) {A : Θ.Sys} {X : Type} (a : X → Θ.Transf A Θ.triv) : Prop :=
  ∃ p : X → ℝ, ∀ x : X, a x = p x • Θ.detEff A

/-- **General Theorem (Sec. IV.B of Erba et al. 2024)**:
In any causal OPT `Θ`, if a system `A` has an atomic identity transformation and admits a
nontrivial observation test `a : X → Transf A I`, then `a` excludes the identity test and
is therefore intrinsically irreversible. -/
theorem atomic_identity_implies_irreversibility (Θ : CausalOPT) {A : Θ.Sys}
    (hsmul_sum : ∀ {ι : Type} (s : Finset ι) (p : ι → ℝ),
      ∑ i ∈ s, p i • Θ.detEff A = (∑ i ∈ s, p i) • Θ.detEff A)
    (hAtomic : Θ.IdentityAtomic A)
    {X : Type} [Fintype X] [DecidableEq X] (a : X → Θ.Transf A Θ.triv)
    (ha : Θ.IsTest a) (hNonTriv : ¬ Θ.IsTrivialObs a) :
    Θ.IntrinsicallyIrreversible a ∧ Θ.HasIrreversibility := by
  have hexcl : ¬ Θ.DoesNotExclude a (Y := PUnit) (fun _ => Θ.idT A) := by
    intro ⟨E, Z, hFZ, CZ, part, P, hCZ, hP, hJoint, hEq1, hEq2⟩
    classical
    have hcg := Θ.isTest_coarse hJoint (fun p : Z × PUnit => p.1)
    let T : Z → Θ.Transf A A := fun z => Θ.comp (P z PUnit.unit) (CZ z)
    have hT_test : Θ.IsTest T := by
      have heq : (fun z : Z =>
          ∑ p ∈ Finset.univ.filter (fun p : Z × PUnit => p.1 = z),
            Θ.comp (P p.1 p.2) (CZ p.1)) = T := by
        funext z
        have hfilt : (Finset.univ.filter fun p : Z × PUnit => p.1 = z) = {(z, PUnit.unit)} := by
          ext ⟨z', u⟩; cases u; simp
        rw [hfilt, Finset.sum_singleton]
      rwa [heq] at hcg
    have hT_sum : ∑ z : Z, T z = Θ.idT A := (hEq2 PUnit.unit).symm
    obtain ⟨p, hp⟩ := hAtomic Z T hT_test hT_sum
    have hdet_C : ∀ z : Z,
        Θ.comp (Θ.discardRight Θ.triv E) (CZ z) = p z • Θ.detEff A := by
      intro z
      have hPz_det : Θ.comp (Θ.detEff A) (P z PUnit.unit) = Θ.detEff (Θ.prod Θ.triv E) := by
        have h := Θ.detEff_test_sum (hP z)
        simpa [Fintype.sum_unique] using h
      have h1 : Θ.comp (Θ.detEff (Θ.prod Θ.triv E)) (CZ z) = p z • Θ.detEff A := by
        calc Θ.comp (Θ.detEff (Θ.prod Θ.triv E)) (CZ z)
            = Θ.comp (Θ.comp (Θ.detEff A) (P z PUnit.unit)) (CZ z) := by rw [← hPz_det]
          _ = Θ.comp (Θ.detEff A) (T z) := (Θ.comp_assoc _ _ _).symm
          _ = Θ.comp (Θ.detEff A) (p z • Θ.idT A) := by rw [hp z]
          _ = p z • Θ.comp (Θ.detEff A) (Θ.idT A) := Θ.comp_smul_right (p z) _ _
          _ = p z • Θ.detEff A := by rw [Θ.comp_id_right]
      have hdisc : Θ.discardRight Θ.triv E = Θ.detEff (Θ.prod Θ.triv E) := by
        have hpar := Θ.detEff_par_right Θ.triv E
        have hid_triv : Θ.detEff Θ.triv = Θ.idT Θ.triv := by
          have h := Θ.detEff_state (Θ.idT Θ.triv) (Θ.isTest_id Θ.triv)
          rwa [Θ.comp_id_right] at h
        change Θ.comp (Θ.detEff Θ.triv) (Θ.discardRight Θ.triv E) = _ at hpar
        rw [hid_triv, Θ.comp_id_left] at hpar
        exact hpar
      rw [hdisc, h1]
    apply hNonTriv
    refine ⟨fun x => ∑ z ∈ Finset.univ.filter (fun z => part z = x), p z, fun x => ?_⟩
    rw [hEq1 x, Finset.sum_congr rfl fun z _ => hdet_C z, hsmul_sum]
  have hirr : Θ.IntrinsicallyIrreversible a :=
    (Θ.intrinsicallyIrreversible_iff_excludes_id a).mpr hexcl
  exact ⟨hirr, A, Θ.triv, X, inferInstance, inferInstance, a, ha, hirr⟩

end CausalOPT

/-!
## Section 2: Appendix B, Theorem 1 — General Form of Bipartite Permutations (Eq. (B1))
-/

/-- **Theorem 1 (Appendix B, Eq. (B1) of Erba et al. 2024)**:
For any wire types `A, B, C, D` and any wire bijection `σ : A ⊕ B ≃ C ⊕ D`, there exist
sub-wire types `A', A'', B', B''` (the subsets mapped to `C` and `D` respectively) and
local wire permutations `S₃ : A ≃ A' ⊕ A''`, `S₁ : B ≃ B' ⊕ B''`,
`S₄ : A' ⊕ B' ≃ C`, `S₂ : A'' ⊕ B'' ≃ D` such that
`σ = (S₄ ⊕ S₂) ∘ (id_{A'} ⊕ swap_{A'', B'} ⊕ id_{B''}) ∘ (S₃ ⊕ S₁)`. -/
theorem theorem1_bipartite_perm_decomp_eqB1
    {A B C D : Type} (σ : A ⊕ B ≃ C ⊕ D) :
    ∃ (A' A'' B' B'' : Type)
      (S₃ : A ≃ A' ⊕ A'') (S₁ : B ≃ B' ⊕ B'')
      (S₄ : A' ⊕ B' ≃ C) (S₂ : A'' ⊕ B'' ≃ D),
      ∀ x : A ⊕ B,
        σ x =
          (Equiv.sumCongr S₄ S₂)
            ((Equiv.sumAssoc A' B' (A'' ⊕ B'')).symm
              ((Equiv.sumCongr (Equiv.refl A')
                ((Equiv.sumAssoc B' A'' B'').symm.trans
                  ((Equiv.sumCongr (Equiv.sumComm A'' B') (Equiv.refl B'')).symm.trans
                    (Equiv.sumAssoc A'' B' B'')))).symm
                ((Equiv.sumAssoc A' A'' (B' ⊕ B''))
                  ((Equiv.sumCongr S₃ S₁) x)))) := by
  let A' := {a : A // (σ (Sum.inl a)).isLeft = true}
  let A'' := {a : A // (σ (Sum.inl a)).isRight = true}
  let B' := {b : B // (σ (Sum.inr b)).isLeft = true}
  let B'' := {b : B // (σ (Sum.inr b)).isRight = true}
  let S₃ : A ≃ A' ⊕ A'' :=
    { toFun := fun a =>
        if h : (σ (Sum.inl a)).isLeft = true then Sum.inl ⟨a, h⟩
        else Sum.inr ⟨a, by cases hs : σ (Sum.inl a) <;> simp_all⟩
      invFun := fun s => s.elim Subtype.val Subtype.val
      left_inv := fun a => by by_cases h : (σ (Sum.inl a)).isLeft = true <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x => rcases x with ⟨a, ha⟩; simp [ha]
        | inr x =>
          rcases x with ⟨a, ha⟩
          have hnot : ¬ (σ (Sum.inl a)).isLeft = true := by cases hs : σ (Sum.inl a) <;> simp_all
          simp [hnot] }
  let S₁ : B ≃ B' ⊕ B'' :=
    { toFun := fun b =>
        if h : (σ (Sum.inr b)).isLeft = true then Sum.inl ⟨b, h⟩
        else Sum.inr ⟨b, by cases hs : σ (Sum.inr b) <;> simp_all⟩
      invFun := fun s => s.elim Subtype.val Subtype.val
      left_inv := fun b => by by_cases h : (σ (Sum.inr b)).isLeft = true <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x => rcases x with ⟨b, hb⟩; simp [hb]
        | inr x =>
          rcases x with ⟨b, hb⟩
          have hnot : ¬ (σ (Sum.inr b)).isLeft = true := by cases hs : σ (Sum.inr b) <;> simp_all
          simp [hnot] }
  let getL : ∀ {x : C ⊕ D}, x.isLeft = true → C := fun {x} hx =>
    match x, hx with
    | Sum.inl c, _ => c
  let getR : ∀ {x : C ⊕ D}, x.isRight = true → D := fun {x} hx =>
    match x, hx with
    | Sum.inr d, _ => d
  have getL_eq : ∀ {x : C ⊕ D} (hx : x.isLeft = true) (c : C), x = Sum.inl c → getL hx = c := by
    intro x hx c h; subst h; rfl
  have getR_eq : ∀ {x : C ⊕ D} (hx : x.isRight = true) (d : D), x = Sum.inr d → getR hx = d := by
    intro x hx d h; subst h; rfl
  let S₄ : A' ⊕ B' ≃ C :=
    { toFun := fun s => s.elim (fun x => getL x.2) (fun y => getL y.2)
      invFun := fun c =>
        match h : σ.symm (Sum.inl c) with
        | Sum.inl a =>
          Sum.inl ⟨a, by
            have h' : σ (Sum.inl a) = Sum.inl c := by rw [← h, Equiv.apply_symm_apply]
            simp [h']⟩
        | Sum.inr b =>
          Sum.inr ⟨b, by
            have h' : σ (Sum.inr b) = Sum.inl c := by rw [← h, Equiv.apply_symm_apply]
            simp [h']⟩
      left_inv := fun s => by
        cases s with
        | inl x =>
          rcases x with ⟨a, ha⟩
          cases hσ : σ (Sum.inl a) with
          | inl c =>
            have hsym : σ.symm (Sum.inl c) = Sum.inl a := by rw [← hσ]; exact σ.symm_apply_apply _
            have hget : getL ha = c := getL_eq ha c hσ
            have hsym' : σ.symm (Sum.inl (getL ha)) = Sum.inl a := by rw [hget]; exact hsym
            simp only [Sum.elim_inl]
            split <;> rename_i heq
            · have ha' : _ = a := Sum.inl.inj (heq.symm.trans hsym')
              subst ha'; rfl
            · exact absurd (heq.symm.trans hsym') (by simp)
          | inr d => simp [hσ] at ha
        | inr y =>
          rcases y with ⟨b, hb⟩
          cases hσ : σ (Sum.inr b) with
          | inl c =>
            have hsym : σ.symm (Sum.inl c) = Sum.inr b := by rw [← hσ]; exact σ.symm_apply_apply _
            have hget : getL hb = c := getL_eq hb c hσ
            have hsym' : σ.symm (Sum.inl (getL hb)) = Sum.inr b := by rw [hget]; exact hsym
            simp only [Sum.elim_inr]
            split <;> rename_i heq
            · exact absurd (heq.symm.trans hsym') (by simp)
            · have hb' : _ = b := Sum.inr.inj (heq.symm.trans hsym')
              subst hb'; rfl
          | inr d => simp [hσ] at hb
      right_inv := fun c => by
        dsimp only
        split <;> rename_i a heq
        · have hσ : σ (Sum.inl a) = Sum.inl c := by rw [← heq]; exact σ.apply_symm_apply _
          exact getL_eq _ c hσ
        · have hσ : σ (Sum.inr a) = Sum.inl c := by rw [← heq]; exact σ.apply_symm_apply _
          exact getL_eq _ c hσ }
  let S₂ : A'' ⊕ B'' ≃ D :=
    { toFun := fun s => s.elim (fun x => getR x.2) (fun y => getR y.2)
      invFun := fun d =>
        match h : σ.symm (Sum.inr d) with
        | Sum.inl a =>
          Sum.inl ⟨a, by
            have h' : σ (Sum.inl a) = Sum.inr d := by rw [← h, Equiv.apply_symm_apply]
            simp [h']⟩
        | Sum.inr b =>
          Sum.inr ⟨b, by
            have h' : σ (Sum.inr b) = Sum.inr d := by rw [← h, Equiv.apply_symm_apply]
            simp [h']⟩
      left_inv := fun s => by
        cases s with
        | inl x =>
          rcases x with ⟨a, ha⟩
          cases hσ : σ (Sum.inl a) with
          | inl c => simp [hσ] at ha
          | inr d =>
            have hsym : σ.symm (Sum.inr d) = Sum.inl a := by rw [← hσ]; exact σ.symm_apply_apply _
            have hget : getR ha = d := getR_eq ha d hσ
            have hsym' : σ.symm (Sum.inr (getR ha)) = Sum.inl a := by rw [hget]; exact hsym
            simp only [Sum.elim_inl]
            split <;> rename_i heq
            · have ha' : _ = a := Sum.inl.inj (heq.symm.trans hsym')
              subst ha'; rfl
            · exact absurd (heq.symm.trans hsym') (by simp)
        | inr y =>
          rcases y with ⟨b, hb⟩
          cases hσ : σ (Sum.inr b) with
          | inl c => simp [hσ] at hb
          | inr d =>
            have hsym : σ.symm (Sum.inr d) = Sum.inr b := by rw [← hσ]; exact σ.symm_apply_apply _
            have hget : getR hb = d := getR_eq hb d hσ
            have hsym' : σ.symm (Sum.inr (getR hb)) = Sum.inr b := by rw [hget]; exact hsym
            simp only [Sum.elim_inr]
            split <;> rename_i heq
            · exact absurd (heq.symm.trans hsym') (by simp)
            · have hb' : _ = b := Sum.inr.inj (heq.symm.trans hsym')
              subst hb'; rfl
      right_inv := fun d => by
        dsimp only
        split <;> rename_i a heq
        · have hσ : σ (Sum.inl a) = Sum.inr d := by rw [← heq]; exact σ.apply_symm_apply _
          exact getR_eq _ d hσ
        · have hσ : σ (Sum.inr a) = Sum.inr d := by rw [← heq]; exact σ.apply_symm_apply _
          exact getR_eq _ d hσ }
  refine ⟨A', A'', B', B'', S₃, S₁, S₄, S₂, fun x => ?_⟩
  cases x with
  | inl a =>
    cases h : σ (Sum.inl a) with
    | inl c =>
      have hl : (σ (Sum.inl a)).isLeft = true := by simp [h]
      have hget : getL hl = c := getL_eq hl c h
      simp [S₃, S₄, hl, hget]
    | inr d =>
      have hnl : ¬ (σ (Sum.inl a)).isLeft = true := by simp [h]
      have hr : (σ (Sum.inl a)).isRight = true := by simp [h]
      have hget : getR hr = d := getR_eq hr d h
      simp [S₃, S₂, hnl, hget]
  | inr b =>
    cases h : σ (Sum.inr b) with
    | inl c =>
      have hl : (σ (Sum.inr b)).isLeft = true := by simp [h]
      have hget : getL hl = c := getL_eq hl c h
      simp [S₁, S₄, hl, hget]
    | inr d =>
      have hnl : ¬ (σ (Sum.inr b)).isLeft = true := by simp [h]
      have hr : (σ (Sum.inr b)).isRight = true := by simp [h]
      have hget : getR hr = d := getR_eq hr d h
      simp [S₁, S₂, hnl, hget]

/-!
## Section 3: Explicit Construction of Minimal Classical Theory (MCT) (Secs. IV.B, V, Apps. C & D)
-/

/-- Systems of MCT: finite lists of positive integer dimensions `D ≥ 1`.
The empty list `[]` is the trivial system `I`, and `A ++ B` is parallel composition `A ⊠ B`. -/
abbrev MCTSys := List ℕ+

/-- Pure classical state index set of a composite MCT system `A = [D₁, …, Dₙ]`. -/
def StateIdx (A : MCTSys) : Type := ∀ i : Fin A.length, Fin (A[i]).val

instance instFintypeStateIdx (A : MCTSys) : Fintype (StateIdx A) := by
  unfold StateIdx; infer_instance

instance instDecidableEqStateIdx (A : MCTSys) : DecidableEq (StateIdx A) := by
  unfold StateIdx; infer_instance

/-- Canonical unique element of `StateIdx []` (the trivial system). -/
def stateIdxNil : StateIdx [] := fun i => Fin.elim0 i

instance : Unique (StateIdx []) where
  default := stateIdxNil
  uniq _ := funext fun i => Fin.elim0 i

/-- State index restricted to a subset `S : Finset (Fin A.length)` of wires of `A`. -/
def SubState (A : MCTSys) (S : Finset (Fin A.length)) : Type :=
  ∀ i : {i : Fin A.length // i ∈ S}, Fin (A[i.1]).val

instance instFintypeSubState (A : MCTSys) (S : Finset (Fin A.length)) : Fintype (SubState A S) := by
  unfold SubState; infer_instance

instance instDecidableEqSubState (A : MCTSys) (S : Finset (Fin A.length)) :
    DecidableEq (SubState A S) := by
  unfold SubState; infer_instance

/-- Restriction of `a : StateIdx A` to a wire subset `S`. -/
def restrictState {A : MCTSys} (S : Finset (Fin A.length)) (a : StateIdx A) : SubState A S :=
  fun i => a i.1

/-- Combining complementary sub-states on `S` and `Sᶜ` into a full `StateIdx A`. -/
def splitSubState (A : MCTSys) (S : Finset (Fin A.length)) :
    StateIdx A ≃ SubState A S × SubState A Sᶜ where
  toFun a := (restrictState S a, restrictState Sᶜ a)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv a := by
    funext i
    by_cases h : i ∈ S <;> simp [restrictState, h]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [restrictState, hi]
    · funext ⟨i, hi⟩
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [restrictState, hni]

/-- Splitting a composite state index `StateIdx (A ++ B)` into `StateIdx A × StateIdx B`. -/
def splitStateIdx (A B : MCTSys) : StateIdx (A ++ B) ≃ StateIdx A × StateIdx B where
  toFun s :=
    (fun i => Fin.cast (by simp [List.getElem_append_left])
        (s ⟨i.val, by simp only [List.length_append]; exact Nat.lt_add_right _ i.isLt⟩),
     fun j => Fin.cast (by simp [List.getElem_append_right])
        (s ⟨A.length + j.val, by simp only [List.length_append]; exact Nat.add_lt_add_left j.isLt _⟩))
  invFun p i :=
    if h : i.val < A.length then
      Fin.cast (by simp [List.getElem_append_left, h]) (p.1 ⟨i.val, h⟩)
    else
      Fin.cast (by
        have hge : A.length ≤ i.val := Nat.le_of_not_lt h
        simp [List.getElem_append_right, hge])
        (p.2 ⟨i.val - A.length, by
          have hi := i.isLt
          simp only [List.length_append] at hi
          omega⟩)
  left_inv s := by
    funext i
    by_cases h : i.val < A.length
    · ext; simp [h]
    · ext
      have hge : A.length ≤ i.val := Nat.le_of_not_lt h
      have hidx : (⟨A.length + (i.val - A.length), by
          have hi := i.isLt; simp only [List.length_append] at hi; omega⟩ : Fin (A ++ B).length) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [h, ↓reduceDIte, Fin.val_cast]
      have hval : ∀ j₁ j₂ : Fin (A ++ B).length, j₁ = j₂ → (s j₁).val = (s j₂).val :=
        fun _ _ h => by subst h; rfl
      exact hval _ _ hidx
  right_inv p := by
    rcases p with ⟨sA, sB⟩
    apply Prod.ext
    · funext i; ext; simp [i.isLt]
    · funext j
      have hnot : ¬ (A.length + j.val < A.length) := by omega
      have hsub : (⟨A.length + j.val - A.length, by
          have hj := j.isLt; omega⟩ : Fin B.length) = j :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      ext
      simp only [hnot, ↓reduceDIte, Fin.val_cast]
      have hval : ∀ j₁ j₂ : Fin B.length, j₁ = j₂ → (sB j₁).val = (sB j₂).val :=
        fun _ _ h => by subst h; rfl
      exact hval _ _ hsub

/-- A classical transformation kernel `MCTTransf A B := StateIdx A → StateIdx B → ℝ`. -/
abbrev MCTTransf (A B : MCTSys) := StateIdx A → StateIdx B → ℝ

/-- Identity kernel `I_A`. -/
def mctId (A : MCTSys) : MCTTransf A A := fun x y => if x = y then 1 else 0

/-- Sequential composition of classical kernels: `(G ∘ F)(x, z) = ∑_y F(x, y) G(y, z)`. -/
def mctComp {A B C : MCTSys} (G : MCTTransf B C) (F : MCTTransf A B) : MCTTransf A C :=
  fun x z => ∑ y : StateIdx B, F x y * G y z

/-- Parallel composition of classical kernels `F ⊠ G`. -/
def mctPar {A B C D : MCTSys} (F : MCTTransf A C) (G : MCTTransf B D) :
    MCTTransf (A ++ B) (C ++ D) :=
  fun x y =>
    let p := splitStateIdx A B x
    let q := splitStateIdx C D y
    F p.1 q.1 * G p.2 q.2

/-- Unique deterministic effect `(e|_A : A → []`. -/
def mctDetEff (A : MCTSys) : MCTTransf A [] := fun _ _ => 1

/-- A dimension-preserving through-wire bijection between subsets `keepA ⊆ Fin A.length`
and `keepB ⊆ Fin B.length`. -/
structure ThroughWires (A B : MCTSys) where
  keepA : Finset (Fin A.length)
  keepB : Finset (Fin B.length)
  equiv : {i : Fin A.length // i ∈ keepA} ≃ {j : Fin B.length // j ∈ keepB}
  dim_eq : ∀ i : {i : Fin A.length // i ∈ keepA}, (B[(equiv i).1]).val = (A[i.1]).val

/-- Predicate checking that input `a` and output `b` agree on all through-wires of `w`. -/
def ThroughWires.matchStates {A B : MCTSys} (w : ThroughWires A B)
    (a : StateIdx A) (b : StateIdx B) : Prop :=
  ∀ i : {i : Fin A.length // i ∈ w.keepA}, (b (w.equiv i).1).val = (a i.1).val

instance instDecidableMatchStates {A B : MCTSys} (w : ThroughWires A B)
    (a : StateIdx A) (b : StateIdx B) : Decidable (w.matchStates a b) := by
  unfold ThroughWires.matchStates; infer_instance

/-- Canonical MCT test normal form (**Eq. (4), Theorems 2–4, Lemma 2, Eq. (C5)**):
A finite family `T : X → MCTTransf A B` is an admissible MCT test if there exist through-wires
`w : ThroughWires A B`, a non-negative kernel family
`M : X → SubState A w.keepAᶜ → SubState B w.keepBᶜ → ℝ`, and a deterministic state
`ρ : SubState B w.keepBᶜ → ℝ` (`ρ ≥ 0`, `∑ v, ρ v = 1`) such that:
1. Full coarse-graining `∑_x M x` is destroy-and-reprepare `(u, v) ↦ ρ v` (Lemma 2, Eq. (C5));
2. Every branch `T x` acts as `M x` on the non-through wires and as the identity permutation `w`
   on the through-wires! -/
def MCTIsTest {A B : MCTSys} {X : Type} [Fintype X] (T : X → MCTTransf A B) : Prop :=
  ∃ (w : ThroughWires A B)
    (M : X → SubState A w.keepAᶜ → SubState B w.keepBᶜ → ℝ)
    (ρ : SubState B w.keepBᶜ → ℝ),
    (∀ x u v, 0 ≤ M x u v) ∧
    (∀ v, 0 ≤ ρ v) ∧
    (∑ v : SubState B w.keepBᶜ, ρ v = 1) ∧
    (∀ u v, ∑ x : X, M x u v = ρ v) ∧
    (∀ x a b,
      T x a b = M x (restrictState w.keepAᶜ a) (restrictState w.keepBᶜ b) *
        if w.matchStates a b then 1 else 0)

theorem mctComp_id_left {A B : MCTSys} (F : MCTTransf A B) : mctComp (mctId B) F = F := by
  funext x y; simp [mctComp, mctId]

theorem mctComp_id_right {A B : MCTSys} (F : MCTTransf A B) : mctComp F (mctId A) = F := by
  funext x y; simp [mctComp, mctId]

theorem mctComp_assoc {A B C D : MCTSys}
    (H : MCTTransf C D) (G : MCTTransf B C) (F : MCTTransf A B) :
    mctComp H (mctComp G F) = mctComp (mctComp H G) F := by
  funext x w
  simp only [mctComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- **Composition closure of MCT tests** (Theorem 2 & Lemma 2, Appendix C):
Sequential composition of two MCT tests `T : X → A → B` and `G : Y → B → C` is an MCT test
`X × Y → A → C`. On the intermediate system `B`, the wires partition into four disjoint sets:
- `keepB₁ ∩ keepA₂`: composite through-wires `A → C`;
- `keepB₁ \ keepA₂`: measured wires from `A` passed to `G`;
- `keepA₂ \ keepB₁`: prepared wires from `T` passed to `C`;
- `keepB₁ᶜ ∩ keepA₂ᶜ`: internal contracted wires `K` summed over. -/
theorem mctIsTest_comp {A B C : MCTSys} {X Y : Type} [Fintype X] [Fintype Y]
    {T : X → MCTTransf A B} {G : Y → MCTTransf B C}
    (hT : MCTIsTest T) (hG : MCTIsTest G) :
    MCTIsTest (X := X × Y) (fun p => mctComp (G p.2) (T p.1)) := by
  obtain ⟨w₁, M, ρ₁, hM_nn, hρ₁_nn, hρ₁_sum, hM_sum, hT_eq⟩ := hT
  obtain ⟨w₂, N, ρ₂, hN_nn, hρ₂_nn, hρ₂_sum, hN_sum, hG_eq⟩ := hG
  -- Composite through-wires `w : ThroughWires A C`:
  let keepA : Finset (Fin A.length) :=
    Finset.univ.filter fun i => ∃ h : i ∈ w₁.keepA, (w₁.equiv ⟨i, h⟩).1 ∈ w₂.keepA
  let keepC : Finset (Fin C.length) :=
    Finset.univ.filter fun k => ∃ h : k ∈ w₂.keepB, (w₂.equiv.symm ⟨k, h⟩).1 ∈ w₁.keepB
  let w : ThroughWires A C :=
    { keepA := keepA
      keepB := keepC
      equiv :=
        { toFun := fun ⟨i, hi⟩ =>
            have h1 : i ∈ w₁.keepA := by simp only [keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
            have h2 : (w₁.equiv ⟨i, h1⟩).1 ∈ w₂.keepA := by
              simp only [keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2
            ⟨(w₂.equiv ⟨(w₁.equiv ⟨i, h1⟩).1, h2⟩).1, by
              simp only [keepC, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨(w₂.equiv ⟨(w₁.equiv ⟨i, h1⟩).1, h2⟩).2, ?_⟩
              simp [(w₁.equiv ⟨i, h1⟩).2]⟩
          invFun := fun ⟨k, hk⟩ =>
            have h2 : k ∈ w₂.keepB := by simp only [keepC, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.1
            have h1 : (w₂.equiv.symm ⟨k, h2⟩).1 ∈ w₁.keepB := by
              simp only [keepC, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.2
            ⟨(w₁.equiv.symm ⟨(w₂.equiv.symm ⟨k, h2⟩).1, h1⟩).1, by
              simp only [keepA, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨(w₁.equiv.symm ⟨(w₂.equiv.symm ⟨k, h2⟩).1, h1⟩).2, ?_⟩
              simp [(w₂.equiv.symm ⟨k, h2⟩).2]⟩
          left_inv := fun ⟨i, hi⟩ => by ext; simp
          right_inv := fun ⟨k, hk⟩ => by ext; simp }
      dim_eq := fun ⟨i, hi⟩ => by
        have h1 : i ∈ w₁.keepA := by simp only [keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
        have h2 : (w₁.equiv ⟨i, h1⟩).1 ∈ w₂.keepA := by
          simp only [keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2
        exact (w₂.dim_eq ⟨(w₁.equiv ⟨i, h1⟩).1, h2⟩).trans (w₁.dim_eq ⟨i, h1⟩) }
  -- Internal contracted wires on `B`: `K = w₁.keepBᶜ ∩ w₂.keepAᶜ`.
  let K : Finset (Fin B.length) := w₁.keepBᶜ ∩ w₂.keepAᶜ
  -- Helper: reconstruct the `w₁.keepBᶜ`-substate of `b` from `(v : SubState C keepCᶜ)` and `k : SubState B K`.
  let mkB1c (v : SubState C w.keepBᶜ) (k : SubState B K) : SubState B w₁.keepBᶜ :=
    fun ⟨j, hj⟩ =>
      if h2 : j ∈ w₂.keepA then
        let cIdx := (w₂.equiv ⟨j, h2⟩).1
        have hcNot : cIdx ∈ w.keepBᶜ := by
          rw [Finset.mem_compl]
          intro hcIn
          simp only [w, keepC, Finset.mem_filter, Finset.mem_univ, true_and] at hcIn
          obtain ⟨hc2, hjb⟩ := hcIn
          have heq : (w₂.equiv.symm ⟨cIdx, hc2⟩).1 = j := by
            have := w₂.equiv.symm_apply_apply ⟨j, h2⟩
            exact congrArg Subtype.val this
          rw [heq] at hjb
          exact (Finset.mem_compl.mp hj) hjb
        Fin.cast (w₂.dim_eq ⟨j, h2⟩) (v ⟨cIdx, hcNot⟩)
      else
        k ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_compl.mpr h2⟩⟩
  -- Helper: reconstruct the `w₂.keepAᶜ`-substate of `b` from `(u : SubState A keepAᶜ)` and `k : SubState B K`.
  let mkB2c (u : SubState A w.keepAᶜ) (k : SubState B K) : SubState B w₂.keepAᶜ :=
    fun ⟨j, hj⟩ =>
      if h1 : j ∈ w₁.keepB then
        let aIdx := (w₁.equiv.symm ⟨j, h1⟩).1
        have haNot : aIdx ∈ w.keepAᶜ := by
          rw [Finset.mem_compl]
          intro haIn
          simp only [w, keepA, Finset.mem_filter, Finset.mem_univ, true_and] at haIn
          obtain ⟨ha1, hja⟩ := haIn
          have heq : (w₁.equiv ⟨aIdx, ha1⟩).1 = j := by
            have := w₁.equiv.apply_symm_apply ⟨j, h1⟩
            exact congrArg Subtype.val this
          rw [heq] at hja
          exact (Finset.mem_compl.mp hj) hja
        Fin.cast (by
          have h := w₁.dim_eq (w₁.equiv.symm ⟨j, h1⟩)
          simpa using h.symm) (u ⟨aIdx, haNot⟩)
      else
        k ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h1, hj⟩⟩
  -- Helper: restrict `u : SubState A w.keepAᶜ` to `SubState A w₁.keepAᶜ` (since `w.keepA ⊆ w₁.keepA`).
  let restrU (u : SubState A w.keepAᶜ) : SubState A w₁.keepAᶜ :=
    fun ⟨i, hi⟩ => u ⟨i, by
      rw [Finset.mem_compl] at hi ⊢
      intro h; simp only [w, keepA, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hi h.1⟩
  -- Helper: restrict `v : SubState C w.keepBᶜ` to `SubState C w₂.keepBᶜ` (since `w.keepB ⊆ w₂.keepB`).
  let restrV (v : SubState C w.keepBᶜ) : SubState C w₂.keepBᶜ :=
    fun ⟨k, hk⟩ => v ⟨k, by
      rw [Finset.mem_compl] at hk ⊢
      intro h; simp only [w, keepC, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hk h.1⟩
  -- Composite kernel family `M_new` and deterministic state `ρ_new`:
  let M_new : X × Y → SubState A w.keepAᶜ → SubState C w.keepBᶜ → ℝ :=
    fun ⟨x, y⟩ u v => ∑ k : SubState B K, M x (restrU u) (mkB1c v k) * N y (mkB2c u k) (restrV v)
  let ρ_new : SubState C w.keepBᶜ → ℝ :=
    fun v => ρ₂ (restrV v) * ∑ k : SubState B K, ρ₁ (mkB1c v k)
  refine ⟨w, M_new, ρ_new, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ u v
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hM_nn x _ _) (hN_nn y _ _)
  · intro v
    exact mul_nonneg (hρ₂_nn _) (Finset.sum_nonneg fun k _ => hρ₁_nn _)
  · -- Normalization `∑ v : SubState C w.keepBᶜ, ρ_new v = 1`:
    -- Partition `w.keepBᶜ` into `w₂.keepBᶜ` and `S_pass := w.keepBᶜ ∩ w₂.keepB` (which bijects with `w₁.keepBᶜ \ K`).
    let S_pass : Finset (Fin C.length) := w.keepBᶜ ∩ w₂.keepB
    let eC : SubState C w.keepBᶜ ≃ SubState C w₂.keepBᶜ × SubState C S_pass :=
      { toFun := fun v =>
          (restrV v, fun ⟨k, hk⟩ => v ⟨k, (Finset.mem_inter.mp hk).1⟩)
        invFun := fun ⟨v₂, vP⟩ ⟨k, hk⟩ =>
          if h2 : k ∈ w₂.keepB then vP ⟨k, Finset.mem_inter.mpr ⟨hk, h2⟩⟩
          else v₂ ⟨k, Finset.mem_compl.mpr h2⟩
        left_inv := fun v => by
          funext ⟨k, hk⟩
          by_cases h2 : k ∈ w₂.keepB <;> simp [restrV, h2]
        right_inv := fun ⟨v₂, vP⟩ => by
          apply Prod.ext
          · funext ⟨k, hk⟩
            have h2 : k ∉ w₂.keepB := Finset.mem_compl.mp hk
            simp [restrV, h2]
          · funext ⟨k, hk⟩
            have h2 : k ∈ w₂.keepB := (Finset.mem_inter.mp hk).2
            simp [h2] }
    -- Bijection `SubState C S_pass × SubState B K ≃ SubState B w₁.keepBᶜ` given by `mkB1c`:
    let eB1c : SubState C S_pass × SubState B K ≃ SubState B w₁.keepBᶜ :=
      { toFun := fun ⟨vP, k⟩ ⟨j, hj⟩ =>
          if h2 : j ∈ w₂.keepA then
            let cIdx := (w₂.equiv ⟨j, h2⟩).1
            have hcS : cIdx ∈ S_pass := by
              refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ?_, (w₂.equiv ⟨j, h2⟩).2⟩
              intro hcIn
              simp only [w, keepC, Finset.mem_filter, Finset.mem_univ, true_and] at hcIn
              obtain ⟨hc2, hjb⟩ := hcIn
              have heq : (w₂.equiv.symm ⟨cIdx, hc2⟩).1 = j :=
                congrArg Subtype.val (w₂.equiv.symm_apply_apply ⟨j, h2⟩)
              rw [heq] at hjb
              exact (Finset.mem_compl.mp hj) hjb
            Fin.cast (w₂.dim_eq ⟨j, h2⟩) (vP ⟨cIdx, hcS⟩)
          else k ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_compl.mpr h2⟩⟩
        invFun := fun b1 =>
          (fun ⟨c, hc⟩ =>
            have hc2 : c ∈ w₂.keepB := (Finset.mem_inter.mp hc).2
            have hj1 : (w₂.equiv.symm ⟨c, hc2⟩).1 ∈ w₁.keepBᶜ := by
              rw [Finset.mem_compl]; intro hjb
              have hni : c ∉ w.keepB := Finset.mem_compl.mp (Finset.mem_inter.mp hc).1
              exact hni (by simp [w, keepC]; exact ⟨hc2, hjb⟩)
            Fin.cast (by
              have h := w₂.dim_eq (w₂.equiv.symm ⟨c, hc2⟩)
              simpa using h.symm) (b1 ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, hj1⟩),
           fun ⟨j, hj⟩ => b1 ⟨j, (Finset.mem_inter.mp hj).1⟩)
        left_inv := fun ⟨vP, k⟩ => by
          apply Prod.ext
          · funext ⟨c, hc⟩
            have hc2 : c ∈ w₂.keepB := (Finset.mem_inter.mp hc).2
            have h2 : (w₂.equiv.symm ⟨c, hc2⟩).1 ∈ w₂.keepA := (w₂.equiv.symm ⟨c, hc2⟩).2
            ext
            simp only [h2, ↓reduceDIte, Fin.val_cast]
            have hsub : (⟨(w₂.equiv ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, h2⟩).1,
                by exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr (by
                  intro hcIn
                  simp only [w, keepC, Finset.mem_filter, Finset.mem_univ, true_and] at hcIn
                  obtain ⟨hc2', hjb⟩ := hcIn
                  have heq : (w₂.equiv.symm ⟨(w₂.equiv ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, h2⟩).1, hc2'⟩).1 =
                      (w₂.equiv.symm ⟨c, hc2⟩).1 :=
                    congrArg Subtype.val (w₂.equiv.symm_apply_apply ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, h2⟩)
                  rw [heq] at hjb
                  exact (Finset.mem_compl.mp (Finset.mem_inter.mp hc).1) (by simp [w, keepC]; exact ⟨hc2, hjb⟩)),
                (w₂.equiv ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, h2⟩).2⟩⟩ : {k // k ∈ S_pass}) = ⟨c, hc⟩ := by
              have hvalEq : (w₂.equiv ⟨(w₂.equiv.symm ⟨c, hc2⟩).1, h2⟩).1 = c :=
                congrArg Subtype.val (w₂.equiv.apply_symm_apply ⟨c, hc2⟩)
              exact Subtype.ext hvalEq
            have hval : ∀ x y : {k // k ∈ S_pass}, x = y → (vP x).val = (vP y).val :=
              fun _ _ h => by subst h; rfl
            exact hval _ _ hsub
          · funext ⟨j, hj⟩
            have h2 : j ∉ w₂.keepA := Finset.mem_compl.mp (Finset.mem_inter.mp hj).2
            ext; simp [h2]
        right_inv := fun b1 => by
          funext ⟨j, hj⟩
          by_cases h2 : j ∈ w₂.keepA
          · ext
            simp only [h2, ↓reduceDIte, Fin.val_cast]
            have hsub : (⟨(w₂.equiv.symm ⟨(w₂.equiv ⟨j, h2⟩).1, (w₂.equiv ⟨j, h2⟩).2⟩).1,
                by rw [Finset.mem_compl]; intro hjb
                   have heq : (w₂.equiv.symm ⟨(w₂.equiv ⟨j, h2⟩).1, (w₂.equiv ⟨j, h2⟩).2⟩).1 = j :=
                     congrArg Subtype.val (w₂.equiv.symm_apply_apply ⟨j, h2⟩)
                   rw [heq] at hjb; exact (Finset.mem_compl.mp hj) hjb⟩ : {j // j ∈ w₁.keepBᶜ}) = ⟨j, hj⟩ := by
              have hvalEq : (w₂.equiv.symm ⟨(w₂.equiv ⟨j, h2⟩).1, (w₂.equiv ⟨j, h2⟩).2⟩).1 = j :=
                congrArg Subtype.val (w₂.equiv.symm_apply_apply ⟨j, h2⟩)
              exact Subtype.ext hvalEq
            have hval : ∀ x y : {j // j ∈ w₁.keepBᶜ}, x = y → (b1 x).val = (b1 y).val :=
              fun _ _ h => by subst h; rfl
            exact hval _ _ hsub
          · ext; simp [h2] }
    have hsum1 : ∑ v : SubState C w.keepBᶜ, ρ_new v =
        ∑ p : SubState C w₂.keepBᶜ × SubState C S_pass,
          ρ₂ p.1 * ∑ k : SubState B K, ρ₁ (eB1c (p.2, k)) := by
      refine Fintype.sum_equiv eC _ _ fun v => ?_
      rfl
    rw [hsum1, Fintype.sum_prod_type]
    have hpull : (∑ v₂ : SubState C w₂.keepBᶜ, ∑ vP : SubState C S_pass,
          ρ₂ v₂ * ∑ k : SubState B K, ρ₁ (eB1c (vP, k))) =
        (∑ v₂ : SubState C w₂.keepBᶜ, ρ₂ v₂) *
          ∑ vP : SubState C S_pass, ∑ k : SubState B K, ρ₁ (eB1c (vP, k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₂ _ => (Finset.mul_sum ..).symm
    rw [hpull, hρ₂_sum, one_mul, ← Fintype.sum_prod_type (f := fun p => ρ₁ (eB1c p))]
    rw [Fintype.sum_equiv eB1c (fun p => ρ₁ (eB1c p)) ρ₁ (fun _ => rfl), hρ₁_sum]
  · -- Full coarse-graining `∑ p : X × Y, M_new p u v = ρ_new v`.
    intro u v
    dsimp only [M_new, ρ_new]
    rw [Fintype.sum_prod_type]
    calc ∑ x : X, ∑ y : Y, ∑ k : SubState B K,
            M x (restrU u) (mkB1c v k) * N y (mkB2c u k) (restrV v)
        = ∑ k : SubState B K,
            (∑ x : X, M x (restrU u) (mkB1c v k)) * (∑ y : Y, N y (mkB2c u k) (restrV v)) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = ∑ k : SubState B K, ρ₁ (mkB1c v k) * ρ₂ (restrV v) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hM_sum, hN_sum]
      _ = ρ₂ (restrV v) * ∑ k : SubState B K, ρ₁ (mkB1c v k) := by
          rw [← Finset.sum_mul, mul_comm]
  · -- Kernel equality `∑ b : StateIdx B, T x a b * G y b c = M_new (x, y) u v * δ(w.matchStates a c)`.
    intro ⟨x, y⟩ a c
    change ∑ b : StateIdx B, T x a b * G y b c = _
    -- First show that when `w.matchStates a c` is FALSE, no `b` can satisfy both `w₁.matchStates a b`
    -- and `w₂.matchStates b c`; when TRUE, every matching `b` is uniquely determined on `Kᶜ` and
    -- ranges freely over `SubState B K`!
    by_cases hmatch : w.matchStates a c
    · simp only [hmatch, ↓reduceIte, mul_one]
      -- Construct the unique matching `b(k) : StateIdx B` for each `k : SubState B K`.
      let mkB (k : SubState B K) : StateIdx B := fun j =>
        if h1 : j ∈ w₁.keepB then
          Fin.cast (by have h := w₁.dim_eq (w₁.equiv.symm ⟨j, h1⟩); simpa using h.symm)
            (a (w₁.equiv.symm ⟨j, h1⟩).1)
        else if h2 : j ∈ w₂.keepA then
          Fin.cast (w₂.dim_eq ⟨j, h2⟩) (c (w₂.equiv ⟨j, h2⟩).1)
        else
          k ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h1, Finset.mem_compl.mpr h2⟩⟩
      have hmkB_inj : Function.Injective mkB := by
        intro k₁ k₂ heq
        funext ⟨j, hj⟩
        have h1 : j ∉ w₁.keepB := Finset.mem_compl.mp (Finset.mem_inter.mp hj).1
        have h2 : j ∉ w₂.keepA := Finset.mem_compl.mp (Finset.mem_inter.mp hj).2
        have h := congrFun heq j
        simpa [mkB, h1, h2] using h
      have hmkB_match : ∀ k, w₁.matchStates a (mkB k) ∧ w₂.matchStates (mkB k) c := by
        intro k
        constructor
        · intro ⟨i, hi⟩
          have hj : (w₁.equiv ⟨i, hi⟩).1 ∈ w₁.keepB := (w₁.equiv ⟨i, hi⟩).2
          simp only [mkB, hj, ↓reduceDIte, Fin.val_cast]
          have hsub : (w₁.equiv.symm ⟨(w₁.equiv ⟨i, hi⟩).1, hj⟩).1 = i :=
            congrArg Subtype.val (w₁.equiv.symm_apply_apply ⟨i, hi⟩)
          rw [hsub]
        · intro ⟨j, hj⟩
          by_cases h1 : j ∈ w₁.keepB
          · have haIn : (w₁.equiv.symm ⟨j, h1⟩).1 ∈ w.keepA := by
              simp only [w, keepA, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨(w₁.equiv.symm ⟨j, h1⟩).2, ?_⟩
              simpa using hj
            have hm := hmatch ⟨(w₁.equiv.symm ⟨j, h1⟩).1, haIn⟩
            have hcEq : (w.equiv ⟨(w₁.equiv.symm ⟨j, h1⟩).1, haIn⟩).1 = (w₂.equiv ⟨j, hj⟩).1 := by
              simp only [w, Equiv.coe_fn_mk]
              have hsub : (⟨(w₁.equiv ⟨(w₁.equiv.symm ⟨j, h1⟩).1, (w₁.equiv.symm ⟨j, h1⟩).2⟩).1,
                  by simpa using hj⟩ : {j // j ∈ w₂.keepA}) = ⟨j, hj⟩ := by
                have hvalEq : (w₁.equiv ⟨(w₁.equiv.symm ⟨j, h1⟩).1, (w₁.equiv.symm ⟨j, h1⟩).2⟩).1 = j :=
                  congrArg Subtype.val (w₁.equiv.apply_symm_apply ⟨j, h1⟩)
                exact Subtype.ext hvalEq
              exact congrArg (fun x => (w₂.equiv x).1) hsub
            have hm' : (c (w₂.equiv ⟨j, hj⟩).1).val = (a (w₁.equiv.symm ⟨j, h1⟩).1).val := by
              have hval : (c (w.equiv ⟨(w₁.equiv.symm ⟨j, h1⟩).1, haIn⟩).1).val =
                  (c (w₂.equiv ⟨j, hj⟩).1).val := by rw [hcEq]
              exact hval.symm.trans hm
            simpa [mkB, h1] using hm'
          · simp [mkB, h1, hj]
      have hmkB_restr : ∀ k,
          restrictState w₁.keepBᶜ (mkB k) = mkB1c (restrictState w.keepBᶜ c) k ∧
          restrictState w₂.keepAᶜ (mkB k) = mkB2c (restrictState w.keepAᶜ a) k := by
        intro k
        constructor
        · funext ⟨j, hj⟩
          have h1 : j ∉ w₁.keepB := Finset.mem_compl.mp hj
          by_cases h2 : j ∈ w₂.keepA <;> ext <;> simp [restrictState, mkB, mkB1c, h1, h2]
        · funext ⟨j, hj⟩
          have h2 : j ∉ w₂.keepA := Finset.mem_compl.mp hj
          by_cases h1 : j ∈ w₁.keepB <;> ext <;> simp [restrictState, mkB, mkB2c, h1, h2]
      have hmatch_iff : ∀ b : StateIdx B,
          (w₁.matchStates a b ∧ w₂.matchStates b c) ↔ ∃ k : SubState B K, mkB k = b := by
        intro b
        constructor
        · rintro ⟨hm1, hm2⟩
          refine ⟨restrictState K b, ?_⟩
          funext j
          by_cases h1 : j ∈ w₁.keepB
          · ext
            have h := hm1 (w₁.equiv.symm ⟨j, h1⟩)
            have hEqj : (w₁.equiv (w₁.equiv.symm ⟨j, h1⟩)).1 = j :=
              congrArg Subtype.val (w₁.equiv.apply_symm_apply ⟨j, h1⟩)
            have h' : (b j).val = (a (w₁.equiv.symm ⟨j, h1⟩).1).val := by
              have hval : (b (w₁.equiv (w₁.equiv.symm ⟨j, h1⟩)).1).val = (b j).val := by rw [hEqj]
              exact hval.symm.trans h
            simpa [mkB, h1] using h'.symm
          · by_cases h2 : j ∈ w₂.keepA
            · ext
              have h := hm2 ⟨j, h2⟩
              simpa [mkB, h1, h2] using h
            · simp [mkB, h1, h2, restrictState]
        · rintro ⟨k, rfl⟩
          exact hmkB_match k
      -- Restrict the sum over `b : StateIdx B` to the image of `mkB : SubState B K → StateIdx B`!
      have hsum_img : ∑ b : StateIdx B, T x a b * G y b c =
          ∑ b ∈ Finset.univ.image mkB, T x a b * G y b c := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        have hnot : ¬ (w₁.matchStates a b ∧ w₂.matchStates b c) := by
          rw [hmatch_iff]
          rintro ⟨k, rfl⟩
          exact hb (Finset.mem_image_of_mem mkB (Finset.mem_univ k))
        rw [hT_eq x a b, hG_eq y b c]
        by_cases h1 : w₁.matchStates a b
        · have h2 : ¬ w₂.matchStates b c := fun h2 => hnot ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      rw [hsum_img, Finset.sum_image (fun k₁ _ k₂ _ h => hmkB_inj h)]
      dsimp only [M_new]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT_eq x a (mkB k), hG_eq y (mkB k) c]
      obtain ⟨hm1, hm2⟩ := hmkB_match k
      obtain ⟨hr1, hr2⟩ := hmkB_restr k
      simp only [hm1, hm2, ↓reduceIte, mul_one, hr1, hr2]
      have hu : restrictState w₁.keepAᶜ a = restrU (restrictState w.keepAᶜ a) := rfl
      have hv : restrictState w₂.keepBᶜ c = restrV (restrictState w.keepBᶜ c) := rfl
      rw [hu, hv]
    · simp only [hmatch, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hT_eq x a b, hG_eq y b c]
      by_cases h1 : w₁.matchStates a b
      · by_cases h2 : w₂.matchStates b c
        · exfalso
          apply hmatch
          intro ⟨i, hi⟩
          have hi1 : i ∈ w₁.keepA := by
            simp only [w, keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
          have hi2 : (w₁.equiv ⟨i, hi1⟩).1 ∈ w₂.keepA := by
            simp only [w, keepA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2
          exact (h2 ⟨(w₁.equiv ⟨i, hi1⟩).1, hi2⟩).trans (h1 ⟨i, hi1⟩)
        · simp [h2]
      · simp [h1]

/-- The **Minimal Classical Theory (MCT)** as a concrete instance of `CausalOPT`
(Postulates 1–3, Appendix D of Erba et al. 2024). -/
noncomputable abbrev MCT : CausalOPT where
  Sys := MCTSys
  triv := []
  prod := List.append
  Transf := MCTTransf
  addCommMonoid := fun _ _ => inferInstance
  smulReal := fun _ _ => inferInstance
  idT := mctId
  comp := mctComp
  par := mctPar
  detEff := mctDetEff
  prod_triv_right := List.append_nil
  prod_triv_left := List.nil_append
  IsTest := MCTIsTest
  isTest_id := fun A => by
    let w : ThroughWires A A :=
      { keepA := Finset.univ
        keepB := Finset.univ
        equiv := Equiv.refl _
        dim_eq := fun _ => rfl }
    have hcomp : w.keepBᶜ = ∅ := by simp [w]
    let _ : Unique (SubState A w.keepBᶜ) :=
      { default := fun i => False.elim (by rw [hcomp] at i; exact Finset.notMem_empty i.1 i.2)
        uniq := fun _ => funext fun i => False.elim (by rw [hcomp] at i; exact Finset.notMem_empty i.1 i.2) }
    refine ⟨w, fun _ _ _ => 1, fun _ => 1,
      fun _ _ _ => zero_le_one, fun _ => zero_le_one, by simp, fun _ _ => by simp,
      fun _ a b => ?_⟩
    simp only [mctId, one_mul]
    have hiff : w.matchStates a b ↔ a = b := by
      constructor
      · intro h; funext i; exact Fin.ext (h ⟨i, Finset.mem_univ i⟩).symm
      · intro h; subst h; intro i; rfl
    simp [hiff]
  isTest_comp := fun hT hG => mctIsTest_comp hT hG
  isTest_comp_det_left := fun hT hg => by
    obtain ⟨w, M, ρ, hM_nn, hρ_nn, hρ_sum, hM_sum, hEq⟩ := mctIsTest_comp hT hg
    refine ⟨w, fun x => M (x, PUnit.unit), ρ,
      fun x => hM_nn (x, PUnit.unit), hρ_nn, hρ_sum, fun u v => ?_, fun x => hEq (x, PUnit.unit)⟩
    have h := hM_sum u v
    rw [Fintype.sum_prod_type] at h
    simpa [Finset.univ_unique, Finset.sum_singleton] using h
  isTest_detEff := fun A => by
    let w : ThroughWires A [] :=
      { keepA := ∅
        keepB := ∅
        equiv :=
          { toFun := fun i => False.elim (Finset.notMem_empty i.1 i.2)
            invFun := fun j => False.elim (Finset.notMem_empty j.1 j.2)
            left_inv := fun i => False.elim (Finset.notMem_empty i.1 i.2)
            right_inv := fun j => False.elim (Finset.notMem_empty j.1 j.2) }
        dim_eq := fun i => False.elim (Finset.notMem_empty i.1 i.2) }
    let _ : Unique (SubState [] w.keepBᶜ) :=
      { default := fun i => Fin.elim0 i.1
        uniq := fun _ => funext fun i => Fin.elim0 i.1 }
    refine ⟨w, fun _ _ _ => 1, fun _ => 1,
      fun _ _ _ => zero_le_one, fun _ => zero_le_one, by simp, fun _ _ => by simp,
      fun _ a b => ?_⟩
    have hm : w.matchStates a b := fun i => False.elim (Finset.notMem_empty i.1 i.2)
    simp [mctDetEff, hm]
  isTest_coarse := fun {A B Z Y _ _ _ T} hT f => by
    obtain ⟨w, M, ρ, hM_nn, hρ_nn, hρ_sum, hM_sum, hEq⟩ := hT
    refine ⟨w, fun y u v => ∑ z ∈ Finset.univ.filter (fun z => f z = y), M z u v, ρ,
      fun y u v => Finset.sum_nonneg fun z _ => hM_nn z u v, hρ_nn, hρ_sum,
      fun u v => ?_, fun y a b => ?_⟩
    · rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hM_sum u v]
    · simp only [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => hEq z a b
  comp_id_left := mctComp_id_left
  comp_id_right := mctComp_id_right
  comp_assoc := mctComp_assoc
  comp_add_left := fun g₁ g₂ f => by
    funext x z; simp [mctComp, mul_add, Finset.sum_add_distrib]
  comp_add_right := fun g f₁ f₂ => by
    funext x z; simp [mctComp, add_mul, Finset.sum_add_distrib]
  comp_zero_right := fun g => by funext x z; change ∑ y, (0 : ℝ) * g y z = 0; simp
  comp_zero_left := fun f => by funext x z; change ∑ y, f x y * (0 : ℝ) = 0; simp
  comp_smul_right := fun c g f => by
    funext x z
    simp only [mctComp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  detEff_state := fun {B} ρ hρ => by
    obtain ⟨w, M, ρ₀, _, _, hρ₀_sum, hM_sum, hEq⟩ := hρ
    have hKA : w.keepA = ∅ := by ext i; exact Fin.elim0 i
    have hKB : w.keepB = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      exact Fin.elim0 (w.equiv.symm ⟨j, hj⟩).1
    funext x y
    rw [Subsingleton.elim x stateIdxNil, Subsingleton.elim y stateIdxNil]
    simp only [mctComp, mctDetEff, mctId, ↓reduceIte, mul_one]
    have hterm : ∀ b : StateIdx B, ρ stateIdxNil b = ρ₀ (restrictState w.keepBᶜ b) := by
      intro b
      change (fun _ : Unit => ρ) () stateIdxNil b = _
      rw [hEq () stateIdxNil b]
      have hm : w.matchStates stateIdxNil b := fun i => Fin.elim0 i.1
      have hMρ : M PUnit.unit (restrictState w.keepAᶜ stateIdxNil) (restrictState w.keepBᶜ b) =
          ρ₀ (restrictState w.keepBᶜ b) := by
        simpa [Finset.univ_unique, Finset.sum_singleton] using
          hM_sum (restrictState w.keepAᶜ stateIdxNil) (restrictState w.keepBᶜ b)
      simp [hm, hMρ]
    simp_rw [hterm]
    let eB : StateIdx B ≃ SubState B w.keepBᶜ :=
      { toFun := restrictState w.keepBᶜ
        invFun := fun s j => s ⟨j, by rw [hKB]; exact Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum : ∑ b : StateIdx B, ρ₀ (restrictState w.keepBᶜ b) = ∑ v : SubState B w.keepBᶜ, ρ₀ v :=
      Fintype.sum_equiv eB _ ρ₀ (fun _ => rfl)
    rw [hsum, hρ₀_sum]
  detEff_par_right := fun B E => by
    funext x y
    rw [Subsingleton.elim y stateIdxNil]
    simp only [mctComp, mctDetEff, mul_one]
    have hcast : ∀ b : StateIdx B,
        (cast (show MCTTransf (B ++ E) (B ++ []) = MCTTransf (B ++ E) B by rw [List.append_nil])
          (mctPar (mctId B) (mctDetEff E))) x b =
          if (splitStateIdx B E x).1 = b then 1 else 0 := by
      intro b
      have hEq : ∀ (C : MCTSys) (hC : C = B) (F : MCTTransf (B ++ E) C) (b : StateIdx B),
          (cast (show MCTTransf (B ++ E) C = MCTTransf (B ++ E) B by rw [hC]) F) x b =
            F x (cast (show StateIdx B = StateIdx C by rw [hC]) b) := by
        intro C hC; subst hC; intro F b; rfl
      rw [hEq (B ++ []) (List.append_nil B) (mctPar (mctId B) (mctDetEff E)) b]
      simp only [mctPar, mctId, mctDetEff, mul_one]
      have hsplit : (splitStateIdx B []
          (cast (show StateIdx B = StateIdx (B ++ []) by rw [List.append_nil]) b)).1 = b := by
        funext i
        have hcast_eq : ∀ (C : MCTSys) (hC : C = B) (s : StateIdx B) (i : Fin B.length),
            ((cast (show StateIdx B = StateIdx C by rw [hC]) s)
              ⟨i.val, by rw [hC]; exact i.isLt⟩).val = (s i).val := by
          intro C hC; subst hC; intro s i; rfl
        ext
        exact hcast_eq (B ++ []) (List.append_nil B) b i
      rw [hsplit]
    simp_rw [hcast]
    simp
  detEff_test_sum := fun {D C Y _ P} hP => by
    obtain ⟨w, M, ρ, _, _, hρ_sum, hM_sum, hEq⟩ := hP
    funext d u
    rw [Subsingleton.elim u stateIdxNil]
    simp only [Finset.sum_apply, mctComp, mctDetEff, mul_one]
    rw [Finset.sum_comm]
    have hsum_y : ∀ c : StateIdx C,
        ∑ y : Y, P y d c = ρ (restrictState w.keepBᶜ c) * if w.matchStates d c then 1 else 0 := by
      intro c
      simp_rw [hEq _ d c]
      rw [← Finset.sum_mul, hM_sum]
    simp_rw [hsum_y]
    let target : SubState C w.keepB := fun j =>
      Fin.cast (by have h := w.dim_eq (w.equiv.symm j); simpa using h.symm)
        (d (w.equiv.symm j).1)
    have hbij : (∑ c : StateIdx C,
        ρ (restrictState w.keepBᶜ c) * if w.matchStates d c then 1 else 0) =
        ∑ p : SubState C w.keepB × SubState C w.keepBᶜ,
          ρ p.2 * if p.1 = target then 1 else 0 := by
      refine Fintype.sum_equiv (splitSubState C w.keepB) _ _ fun c => ?_
      have hiff : w.matchStates d c ↔ restrictState w.keepB c = target := by
        constructor
        · intro hm
          funext j; ext
          have h := hm (w.equiv.symm j)
          have hj : (w.equiv (w.equiv.symm j)).1 = j.1 :=
            congrArg Subtype.val (w.equiv.apply_symm_apply j)
          have hval : (c (w.equiv (w.equiv.symm j)).1).val = (c j.1).val := by rw [hj]
          exact hval.symm.trans h
        · intro heq i
          have h := congrArg Fin.val (congrFun heq (w.equiv i))
          have hi : (w.equiv.symm (w.equiv i)).1 = i.1 :=
            congrArg Subtype.val (w.equiv.symm_apply_apply i)
          have hval : (d (w.equiv.symm (w.equiv i)).1).val = (d i.1).val := by rw [hi]
          exact h.trans hval
      simp only [hiff]
      rfl
    rw [hbij, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single target]
    · simp [hρ_sum]
    · intro p₁ _ hp₁; refine Finset.sum_eq_zero fun _ _ => by simp [hp₁]
    · simp

/-!
## Section 4: Key Theorems for MCT and the Strict Separation Theorem
-/

/-- Characterization of MCT observation tests (Postulate 2):
`a : X → MCTTransf A []` is an MCT test iff `a x s () ≥ 0` and `∑ x, a x s () = 1` for every `s`. -/
theorem mct_obs_test_iff {A : MCTSys} {X : Type} [Fintype X]
    (a : X → MCTTransf A []) :
    MCTIsTest a ↔
      (∀ x s, 0 ≤ a x s stateIdxNil) ∧ (∀ s, ∑ x : X, a x s stateIdxNil = 1) := by
  constructor
  · intro ⟨w, M, ρ, hM_nn, _, hρ_sum, hM_sum, hEq⟩
    have hKB : w.keepB = ∅ := by ext j; exact Fin.elim0 j
    have hKA : w.keepA = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi; exact Fin.elim0 (w.equiv ⟨i, hi⟩).1
    have hm : ∀ s, w.matchStates s stateIdxNil := fun _ i => Fin.elim0 (w.equiv i).1
    let _ : Unique (SubState [] w.keepBᶜ) :=
      { default := fun j => Fin.elim0 j.1
        uniq := fun _ => funext fun j => Fin.elim0 j.1 }
    have hρ1 : ρ (restrictState w.keepBᶜ stateIdxNil) = 1 := by
      have h := hρ_sum
      rw [Fintype.sum_unique] at h
      simpa [Subsingleton.elim (restrictState w.keepBᶜ stateIdxNil) default] using h
    refine ⟨fun x s => ?_, fun s => ?_⟩
    · rw [hEq x s stateIdxNil]; simp [hm s, hM_nn]
    · simp_rw [hEq _ s stateIdxNil, hm s]
      simp only [↓reduceIte, mul_one]
      rw [hM_sum, hρ1]
  · rintro ⟨hnn, hsum⟩
    let w : ThroughWires A [] :=
      { keepA := ∅
        keepB := ∅
        equiv :=
          { toFun := fun i => False.elim (Finset.notMem_empty i.1 i.2)
            invFun := fun j => False.elim (Finset.notMem_empty j.1 j.2)
            left_inv := fun i => False.elim (Finset.notMem_empty i.1 i.2)
            right_inv := fun j => False.elim (Finset.notMem_empty j.1 j.2) }
        dim_eq := fun i => False.elim (Finset.notMem_empty i.1 i.2) }
    let _ : Unique (SubState [] w.keepBᶜ) :=
      { default := fun j => Fin.elim0 j.1
        uniq := fun _ => funext fun j => Fin.elim0 j.1 }
    let liftA (u : SubState A w.keepAᶜ) : StateIdx A :=
      fun i => u ⟨i, Finset.mem_compl.mpr (Finset.notMem_empty i)⟩
    refine ⟨w, fun x u _ => a x (liftA u) stateIdxNil, fun _ => 1,
      fun x u _ => hnn x (liftA u), fun _ => zero_le_one, by simp,
      fun u _ => hsum (liftA u), fun x s t => ?_⟩
    rw [Subsingleton.elim t stateIdxNil]
    have hm : w.matchStates s stateIdxNil := fun i => False.elim (Finset.notMem_empty i.1 i.2)
    simp [hm, liftA, restrictState]

/-- **Appendix D.1 of Erba et al. 2024 — MCT Has Full Compatibility of Observations**:
Every pair of observation tests in MCT is jointly measurable; hence `¬ MCT.HasIncompatibility`. -/
theorem mct_all_obs_compatible : ¬ MCT.HasIncompatibility := by
  rintro ⟨A, X, Y, hFX, hFY, a, b, ha, hb, hnotComp⟩
  obtain ⟨ha_nn, ha_sum⟩ := (mct_obs_test_iff a).mp ha
  obtain ⟨hb_nn, hb_sum⟩ := (mct_obs_test_iff b).mp hb
  let c : X × Y → MCTTransf A [] := fun p s _ => a p.1 s stateIdxNil * b p.2 s stateIdxNil
  have hc_test : MCT.IsTest c := by
    change MCTIsTest c
    rw [mct_obs_test_iff]
    refine ⟨fun p s => mul_nonneg (ha_nn p.1 s) (hb_nn p.2 s), fun s => ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [c, ← Finset.mul_sum, hb_sum, mul_one, ha_sum]
  apply hnotComp
  refine ⟨c, hc_test, ?_, ?_⟩
  · intro x
    funext s u
    rw [Subsingleton.elim u stateIdxNil]
    simp only [Finset.sum_apply, c, ← Finset.mul_sum, hb_sum, mul_one]
  · intro y
    funext s u
    rw [Subsingleton.elim u stateIdxNil]
    simp only [Finset.sum_apply, c, ← Finset.sum_mul, ha_sum, one_mul]

theorem fin_singleton_eq_zero {D : ℕ+} (i : Fin [D].length) : i = ⟨0, by simp⟩ :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

/-- Two canonical distinct basis states `0` and `1` of a nontrivial atomic system `[D]` (`D ≥ 2`). -/
def atomicState0 (D : ℕ+) (hD : 2 ≤ D.val) : StateIdx [D] :=
  fun i => ⟨0, by
    have hget : ([D][i]).val = D.val := by simp
    omega⟩

def atomicState1 (D : ℕ+) (hD : 2 ≤ D.val) : StateIdx [D] :=
  fun i => ⟨1, by
    have hget : ([D][i]).val = D.val := by simp
    omega⟩

theorem atomicState0_ne_atomicState1 (D : ℕ+) (hD : 2 ≤ D.val) :
    atomicState0 D hD ≠ atomicState1 D hD := by
  intro h
  have h0 := congrArg Fin.val (congrFun h ⟨0, by simp⟩)
  simp [atomicState0, atomicState1] at h0

/-- **Sec. IV.B, Eq. (5) of Erba et al. 2024 — Atomicity of the Identity in MCT**:
For every atomic system `A = [D]` of dimension `D ≥ 2`, the identity transformation `I_A`
is atomic in MCT. -/
theorem mct_identity_atomic (D : ℕ+) (hD : 2 ≤ D.val) :
    MCT.IdentityAtomic [D] := by
  intro Z hFZ T hT hsum
  obtain ⟨w, M, ρ, _, _, hρ_sum, hM_sum, hEq⟩ := hT
  by_cases h0 : (⟨0, by simp⟩ : Fin [D].length) ∈ w.keepA
  · have hKA : w.keepA = Finset.univ := by
      ext i
      exact iff_of_true (by rwa [fin_singleton_eq_zero i]) (Finset.mem_univ _)
    have hKB : w.keepB = Finset.univ := by
      have hcard : w.keepB.card = 1 := by
        have h1 : Fintype.card {i : Fin [D].length // i ∈ w.keepA} =
            Fintype.card {j : Fin [D].length // j ∈ w.keepB} := Fintype.card_congr w.equiv
        simp only [Fintype.card_coe] at h1
        rw [← h1, hKA]; simp
      ext j
      rw [fin_singleton_eq_zero j]
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < w.keepB.card)
      rwa [← fin_singleton_eq_zero j₀]
    have hKAc : w.keepAᶜ = ∅ := by rw [hKA]; simp
    have hKBc : w.keepBᶜ = ∅ := by rw [hKB]; simp
    let u0 : SubState [D] w.keepAᶜ := fun i => False.elim (by rw [hKAc] at i; exact Finset.notMem_empty i.1 i.2)
    let v0 : SubState [D] w.keepBᶜ := fun i => False.elim (by rw [hKBc] at i; exact Finset.notMem_empty i.1 i.2)
    refine ⟨fun z => M z u0 v0, fun z => ?_⟩
    funext a b
    rw [hEq z a b]
    have hu : restrictState w.keepAᶜ a = u0 := funext fun i => False.elim (by rw [hKAc] at i; exact Finset.notMem_empty i.1 i.2)
    have hv : restrictState w.keepBᶜ b = v0 := funext fun i => False.elim (by rw [hKBc] at i; exact Finset.notMem_empty i.1 i.2)
    have hiff : w.matchStates a b ↔ a = b := by
      constructor
      · intro hm
        funext i
        rw [fin_singleton_eq_zero i]
        have h := hm ⟨⟨0, by simp⟩, h0⟩
        have hEq0 : (w.equiv ⟨⟨0, by simp⟩, h0⟩).1 = ⟨0, by simp⟩ := fin_singleton_eq_zero _
        have hval : (b (w.equiv ⟨⟨0, by simp⟩, h0⟩).1).val = (b ⟨0, by simp⟩).val := by rw [hEq0]
        exact Fin.ext (hval.symm.trans h).symm
      · intro h; subst h
        intro ⟨i, hi⟩
        have hi0 : i = ⟨0, by simp⟩ := fin_singleton_eq_zero i
        have hEq0 : (w.equiv ⟨i, hi⟩).1 = ⟨0, by simp⟩ := fin_singleton_eq_zero _
        have hval : ∀ j₁ j₂ : Fin [D].length, j₁ = j₂ → (a j₁).val = (a j₂).val :=
          fun _ _ h => by subst h; rfl
        exact hval _ _ (hEq0.trans hi0.symm)
    simp [hu, hv, hiff, MCT, mctId]
  · have hKA : w.keepA = ∅ := by
      ext i
      exact iff_of_false (by rwa [fin_singleton_eq_zero i]) (Finset.notMem_empty _)
    have hm : ∀ a b, w.matchStates a b := fun _ _ ⟨i, hi⟩ => by
      rw [hKA] at hi; exact False.elim (Finset.notMem_empty i hi)
    have hcol : ∀ a : StateIdx [D], (∑ z : Z, T z) a (atomicState0 D hD) =
        ρ (restrictState w.keepBᶜ (atomicState0 D hD)) := by
      intro a
      simp only [Finset.sum_apply]
      simp_rw [hEq _ a (atomicState0 D hD), hm]
      simp only [↓reduceIte, mul_one]
      exact hM_sum _ _
    have h0' := hcol (atomicState0 D hD)
    have h1' := hcol (atomicState1 D hD)
    rw [hsum] at h0' h1'
    simp only [mctId, ↓reduceIte, (atomicState0_ne_atomicState1 D hD).symm] at h0' h1'
    linarith

/-- **Sec. IV.B of Erba et al. 2024 — MCT Has Irreversibility**:
On the classical bit `[2]`, the sharp computational-basis observation `{δ_0, δ_1}` is
nontrivial and admissible in MCT; by `mct_identity_atomic` and
`atomic_identity_implies_irreversibility`, it is intrinsically irreversible in MCT. -/
theorem mct_has_irreversibility : MCT.HasIrreversibility := by
  let bit : ℕ+ := ⟨2, by omega⟩
  let a : Fin 2 → MCTTransf [bit] [] := fun x s _ =>
    if (s ⟨0, by simp⟩).val = x.val then 1 else 0
  have ha_test : MCT.IsTest a := by
    change MCTIsTest a
    rw [mct_obs_test_iff]
    refine ⟨fun x s => by dsimp only [a]; split_ifs <;> norm_num, fun s => ?_⟩
    rw [Fin.sum_univ_two]
    have hlt : (s ⟨0, by simp⟩).val < 2 := (s ⟨0, by simp⟩).isLt
    have hcases : (s ⟨0, by simp⟩).val = 0 ∨ (s ⟨0, by simp⟩).val = 1 := by omega
    rcases hcases with h0 | h1
    · simp only [a, Fin.val_zero, Fin.val_one, h0]; norm_num
    · simp only [a, Fin.val_zero, Fin.val_one, h1]; norm_num
  have ha_nonTriv : ¬ MCT.IsTrivialObs a := by
    rintro ⟨p, hp⟩
    have h0 := congrFun (congrFun (hp 0) (atomicState0 bit (by decide))) stateIdxNil
    have h1 := congrFun (congrFun (hp 0) (atomicState1 bit (by decide))) stateIdxNil
    simp [a, atomicState0, atomicState1, MCT, mctDetEff] at h0 h1
    linarith
  exact (MCT.atomic_identity_implies_irreversibility
    (fun s p => by funext x y; simp [Finset.sum_apply, Finset.sum_mul])
    (mct_identity_atomic bit (by decide)) a ha_test ha_nonTriv).2

/-- **Sec. V of Erba et al. 2024 — No-Information Without Disturbance in MCT**:
Every non-disturbing MCT test `T : X → [D] → [D]` (i.e., `∑ x, T x = I_{[D]}`) on a nontrivial
atomic system (`D ≥ 2`) induces a trivial (state-independent) observation test. -/
theorem mct_no_info_without_disturbance (D : ℕ+) (hD : 2 ≤ D.val)
    {X : Type} [Fintype X] (T : X → MCT.Transf [D] [D])
    (hT : MCT.IsTest T) (hNonDisturb : ∑ x : X, T x = MCT.idT [D]) :
    MCT.IsTrivialObs (fun x => MCT.comp (MCT.detEff [D]) (T x)) := by
  obtain ⟨p, hp⟩ := mct_identity_atomic D hD X T hT hNonDisturb
  refine ⟨p, fun x => ?_⟩
  dsimp only
  rw [hp x]
  change MCT.comp (MCT.detEff [D]) (p x • MCT.idT [D]) = p x • MCT.detEff [D]
  rw [MCT.comp_smul_right, MCT.comp_id_right]

/-- **Sec. V of Erba et al. 2024 — Generalized No-Broadcasting in MCT**:
For every nontrivial atomic system `A = [D]` (`D ≥ 2`), there exists NO deterministic MCT
channel `B : A → A ⊠ A` whose two marginals both equal the identity `I_A`. -/
theorem mct_no_broadcasting (D : ℕ+) (hD : 2 ≤ D.val) :
    ¬ ∃ (B : MCT.Transf [D] ([D] ++ [D])),
      MCT.IsTest (X := PUnit) (fun _ => B) ∧
      (∀ x y : StateIdx [D],
        ∑ z : StateIdx [D], B x ((splitStateIdx [D] [D]).symm (y, z)) = mctId [D] x y) ∧
      (∀ x z : StateIdx [D],
        ∑ y : StateIdx [D], B x ((splitStateIdx [D] [D]).symm (y, z)) = mctId [D] x z) := by
  rintro ⟨B, hB, hMarg1, hMarg2⟩
  obtain ⟨w, M, ρ, _, _, hρ_sum, hM_sum, hEq⟩ := hB
  have hMρ : ∀ u v, M PUnit.unit u v = ρ v := fun u v => by
    simpa [Finset.univ_unique, Finset.sum_singleton] using hM_sum u v
  have hcard : w.keepB.card ≤ 1 := by
    have h1 : Fintype.card {i : Fin [D].length // i ∈ w.keepA} =
        Fintype.card {j : Fin ([D] ++ [D]).length // j ∈ w.keepB} := Fintype.card_congr w.equiv
    simp only [Fintype.card_coe] at h1
    rw [← h1]
    exact (Finset.card_le_univ w.keepA).trans (by simp)
  let i0 : Fin ([D] ++ [D]).length := ⟨0, by simp⟩
  let i1 : Fin ([D] ++ [D]).length := ⟨1, by simp⟩
  have hnot_both : i0 ∉ w.keepB ∨ i1 ∉ w.keepB := by
    by_contra h
    push Not at h
    have hsub : ({i0, i1} : Finset (Fin ([D] ++ [D]).length)) ⊆ w.keepB := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> [exact h.1; exact h.2]
    have h2 : 2 ≤ w.keepB.card := by
      have hne : i0 ≠ i1 := by intro heq; have := congrArg Fin.val heq; simp [i0, i1] at this
      have := Finset.card_le_card hsub
      simpa [Finset.card_pair hne] using this
    omega
  have hnot_in_const : ∀ (j : Fin ([D] ++ [D]).length) (hj : j ∉ w.keepB) (x : StateIdx [D]),
      (∑ b : StateIdx ([D] ++ [D]) with (b j).val = 0, B x b) =
        ∑ v : SubState ([D] ++ [D]) w.keepBᶜ with (v ⟨j, Finset.mem_compl.mpr hj⟩).val = 0, ρ v := by
    intro j hj x
    let target : SubState ([D] ++ [D]) w.keepB := fun k =>
      Fin.cast (by have h := w.dim_eq (w.equiv.symm k); simpa using h.symm)
        (x (w.equiv.symm k).1)
    have hiff : ∀ b : StateIdx ([D] ++ [D]),
        w.matchStates x b ↔ restrictState w.keepB b = target := by
      intro b
      constructor
      · intro hm; funext k; ext
        have h := hm (w.equiv.symm k)
        have hk : (w.equiv (w.equiv.symm k)).1 = k.1 :=
          congrArg Subtype.val (w.equiv.apply_symm_apply k)
        have hval : (b (w.equiv (w.equiv.symm k)).1).val = (b k.1).val := by rw [hk]
        exact hval.symm.trans h
      · intro heq i
        have h := congrArg Fin.val (congrFun heq (w.equiv i))
        have hi : (w.equiv.symm (w.equiv i)).1 = i.1 :=
          congrArg Subtype.val (w.equiv.symm_apply_apply i)
        have hval : (x (w.equiv.symm (w.equiv i)).1).val = (x i.1).val := by rw [hi]
        exact h.trans hval
    rw [Finset.sum_filter]
    have hbij : (∑ b : StateIdx ([D] ++ [D]), if (b j).val = 0 then B x b else 0) =
        ∑ p : SubState ([D] ++ [D]) w.keepB × SubState ([D] ++ [D]) w.keepBᶜ,
          if (p.2 ⟨j, Finset.mem_compl.mpr hj⟩).val = 0 then
            ρ p.2 * if p.1 = target then 1 else 0
          else 0 := by
      refine Fintype.sum_equiv (splitSubState ([D] ++ [D]) w.keepB) _ _ fun b => ?_
      have hB_eq : B x b = ρ (restrictState w.keepBᶜ b) * if w.matchStates x b then 1 else 0 := by
        have h := hEq PUnit.unit x b
        rw [hMρ] at h
        exact h
      rw [hB_eq]
      simp only [hiff b]
      rfl
    rw [hbij, Fintype.sum_prod_type, Finset.sum_eq_single target]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by simp
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun v _ => by simp [hp₁]
    · simp
  rcases hnot_both with hj0 | hj1
  · have heval : ∀ x : StateIdx [D],
        (∑ b : StateIdx ([D] ++ [D]) with (b i0).val = 0, B x b) = mctId [D] x (atomicState0 D hD) := by
      intro x
      rw [Finset.sum_filter]
      have hbij : (∑ b : StateIdx ([D] ++ [D]), if (b i0).val = 0 then B x b else 0) =
          ∑ p : StateIdx [D] × StateIdx [D],
            if p.1 = atomicState0 D hD then B x ((splitStateIdx [D] [D]).symm p) else 0 := by
        refine Fintype.sum_equiv (splitStateIdx [D] [D]) _ _ fun b => ?_
        have hiff : (b i0).val = 0 ↔ (splitStateIdx [D] [D] b).1 = atomicState0 D hD := by
          constructor
          · intro h
            funext k; rw [fin_singleton_eq_zero k]; ext
            simp only [atomicState0]
            exact h
          · intro h
            have h0 := congrArg Fin.val (congrFun h ⟨0, by simp⟩)
            simp only [atomicState0] at h0
            exact h0
        simp [hiff]
      rw [hbij, Fintype.sum_prod_type, Finset.sum_eq_single (atomicState0 D hD)]
      · simp [hMarg1 x (atomicState0 D hD)]
      · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [hy]
      · simp
    have h0 := (heval (atomicState0 D hD)).symm.trans (hnot_in_const i0 hj0 (atomicState0 D hD))
    have h1 := (heval (atomicState1 D hD)).symm.trans (hnot_in_const i0 hj0 (atomicState1 D hD))
    have heq := h0.trans h1.symm
    simp [mctId, (atomicState0_ne_atomicState1 D hD).symm] at heq
  · have heval : ∀ x : StateIdx [D],
        (∑ b : StateIdx ([D] ++ [D]) with (b i1).val = 0, B x b) = mctId [D] x (atomicState0 D hD) := by
      intro x
      rw [Finset.sum_filter]
      have hbij : (∑ b : StateIdx ([D] ++ [D]), if (b i1).val = 0 then B x b else 0) =
          ∑ p : StateIdx [D] × StateIdx [D],
            if p.2 = atomicState0 D hD then B x ((splitStateIdx [D] [D]).symm p) else 0 := by
        refine Fintype.sum_equiv (splitStateIdx [D] [D]) _ _ fun b => ?_
        have hiff : (b i1).val = 0 ↔ (splitStateIdx [D] [D] b).2 = atomicState0 D hD := by
          constructor
          · intro h
            funext k; rw [fin_singleton_eq_zero k]; ext
            simp only [atomicState0]
            exact h
          · intro h
            have h0 := congrArg Fin.val (congrFun h ⟨0, by simp⟩)
            simp only [atomicState0] at h0
            exact h0
        simp [hiff]
      rw [hbij, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (atomicState0 D hD)]
      · simp [hMarg2 x (atomicState0 D hD)]
      · intro z _ hz; refine Finset.sum_eq_zero fun y _ => by simp [hz]
      · simp
    have h0 := (heval (atomicState0 D hD)).symm.trans (hnot_in_const i1 hj1 (atomicState0 D hD))
    have h1 := (heval (atomicState1 D hD)).symm.trans (hnot_in_const i1 hj1 (atomicState1 D hD))
    have heq := h0.trans h1.symm
    simp [mctId, (atomicState0_ne_atomicState1 D hD).symm] at heq

/-- **Theorem 3 (Appendix C.1 of Erba et al. 2024) — Closure of Deterministic MCT Channels**:
On any atomic system `[D]` (`D ≥ 2`), the set of deterministic MCT channels equals
`{I_{[D]}} ∪ {ρ ⊗ e}` and is closed under pointwise limits of sequences. -/
theorem mct_det_channel_closed (D : ℕ+) (hD : 2 ≤ D.val)
    (T_seq : ℕ → MCT.Transf [D] [D]) (T_lim : MCT.Transf [D] [D])
    (hSeq : ∀ n, MCT.IsTest (X := PUnit) (fun _ => T_seq n))
    (hLim : ∀ a b : StateIdx [D],
      Filter.Tendsto (fun n => T_seq n a b) Filter.atTop (nhds (T_lim a b))) :
    MCT.IsTest (X := PUnit) (fun _ => T_lim) := by
  have hchar : ∀ T : MCTTransf [D] [D],
      MCTIsTest (X := PUnit) (fun _ => T) →
      T = mctId [D] ∨
        (∃ ρ : StateIdx [D] → ℝ, (∀ b, 0 ≤ ρ b) ∧ (∑ b, ρ b = 1) ∧ ∀ a b, T a b = ρ b) := by
    intro T ⟨w, M, ρ, _, hρ_nn, hρ_sum, hM_sum, hEq⟩
    have hMρ : ∀ u v, M PUnit.unit u v = ρ v := fun u v => by
      simpa [Finset.univ_unique, Finset.sum_singleton] using hM_sum u v
    by_cases h0 : (⟨0, by simp⟩ : Fin [D].length) ∈ w.keepA
    · left
      have hKA : w.keepA = Finset.univ := by
        ext i; exact iff_of_true (by rwa [fin_singleton_eq_zero i]) (Finset.mem_univ _)
      have hKB : w.keepB = Finset.univ := by
        have hcard : w.keepB.card = 1 := by
          have h1 : Fintype.card {i : Fin [D].length // i ∈ w.keepA} =
              Fintype.card {j : Fin [D].length // j ∈ w.keepB} := Fintype.card_congr w.equiv
          simp only [Fintype.card_coe] at h1; rw [← h1, hKA]; simp
        ext j; rw [fin_singleton_eq_zero j]
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < w.keepB.card)
        rwa [← fin_singleton_eq_zero j₀]
      have hKBc : w.keepBᶜ = ∅ := by rw [hKB]; simp
      let _ : Unique (SubState [D] w.keepBᶜ) :=
        { default := fun i => False.elim (by rw [hKBc] at i; exact Finset.notMem_empty i.1 i.2)
          uniq := fun _ => funext fun i => False.elim (by rw [hKBc] at i; exact Finset.notMem_empty i.1 i.2) }
      have hρ1 : ∀ v, ρ v = 1 := fun v => by
        have h := hρ_sum; rw [Fintype.sum_unique] at h
        simpa [Subsingleton.elim v default] using h
      funext a b
      have hTab : T a b = M PUnit.unit (restrictState w.keepAᶜ a) (restrictState w.keepBᶜ b) *
          if w.matchStates a b then 1 else 0 := hEq PUnit.unit a b
      rw [hTab, hMρ, hρ1, one_mul]
      have hiff : w.matchStates a b ↔ a = b := by
        constructor
        · intro hm; funext i; rw [fin_singleton_eq_zero i]
          have h := hm ⟨⟨0, by simp⟩, h0⟩
          have hEq0 : (w.equiv ⟨⟨0, by simp⟩, h0⟩).1 = ⟨0, by simp⟩ := fin_singleton_eq_zero _
          have hval : (b (w.equiv ⟨⟨0, by simp⟩, h0⟩).1).val = (b ⟨0, by simp⟩).val := by rw [hEq0]
          exact Fin.ext (hval.symm.trans h).symm
        · intro h; subst h; intro ⟨i, hi⟩
          have hi0 : i = ⟨0, by simp⟩ := fin_singleton_eq_zero i
          have hEq0 : (w.equiv ⟨i, hi⟩).1 = ⟨0, by simp⟩ := fin_singleton_eq_zero _
          have hval : ∀ j₁ j₂ : Fin [D].length, j₁ = j₂ → (a j₁).val = (a j₂).val :=
            fun _ _ h => by subst h; rfl
          exact hval _ _ (hEq0.trans hi0.symm)
      simp [hiff, mctId]
    · right
      have hKA : w.keepA = ∅ := by
        ext i; exact iff_of_false (by rwa [fin_singleton_eq_zero i]) (Finset.notMem_empty _)
      have hKB : w.keepB = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
        let x := (w.equiv.symm ⟨j, hj⟩).1
        have hx : x ∈ w.keepA := (w.equiv.symm ⟨j, hj⟩).2
        rw [hKA] at hx
        exact Finset.notMem_empty x hx
      let eB : StateIdx [D] ≃ SubState [D] w.keepBᶜ :=
        { toFun := restrictState w.keepBᶜ
          invFun := fun s j => s ⟨j, by rw [hKB]; exact Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hm : ∀ a b, w.matchStates a b := fun _ _ ⟨i, hi⟩ => by
        rw [hKA] at hi; exact False.elim (Finset.notMem_empty i hi)
      refine ⟨fun b => ρ (eB b), fun b => hρ_nn _, ?_, fun a b => ?_⟩
      · rw [Fintype.sum_equiv eB (fun b => ρ (eB b)) ρ (fun _ => rfl), hρ_sum]
      · have hTab : T a b = M PUnit.unit (restrictState w.keepAᶜ a) (restrictState w.keepBᶜ b) *
            if w.matchStates a b then 1 else 0 := hEq PUnit.unit a b
        rw [hTab, hMρ]
        simp only [hm a b, ↓reduceIte, mul_one]
        rfl
  by_cases hInfId : ∀ N : ℕ, ∃ n ≥ N, T_seq n = mctId [D]
  · have hlim_id : T_lim = mctId [D] := by
      funext a b
      by_contra hne
      have hpos : 0 < |T_lim a b - mctId [D] a b| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hLim' := hLim a b
      rw [Metric.tendsto_atTop] at hLim'
      obtain ⟨N, hN⟩ := hLim' _ hpos
      obtain ⟨n, hn, hEqn⟩ := hInfId N
      have hdist := hN n hn
      rw [hEqn, Real.dist_eq, abs_sub_comm] at hdist
      linarith
    rw [hlim_id]
    exact MCT.isTest_id [D]
  · push Not at hInfId
    obtain ⟨N, hN⟩ := hInfId
    have hDR : ∀ n ≥ N, ∃ ρ : StateIdx [D] → ℝ,
        (∀ b, 0 ≤ ρ b) ∧ (∑ b, ρ b = 1) ∧ ∀ a b, T_seq n a b = ρ b := fun n hn =>
      (hchar (T_seq n) (hSeq n)).resolve_left (hN n hn)
    let s0 := atomicState0 D hD
    have hconst : ∀ a b : StateIdx [D], T_lim a b = T_lim s0 b := by
      intro a b
      have hev : (fun n => T_seq n a b) =ᶠ[Filter.atTop] (fun n => T_seq n s0 b) := by
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨ρ, _, _, hρ⟩ := hDR n hn
        rw [hρ a b, hρ s0 b]
      exact tendsto_nhds_unique (hLim a b) ((hLim s0 b).congr' hev.symm)
    have hnn : ∀ b : StateIdx [D], 0 ≤ T_lim s0 b := by
      intro b
      refine ge_of_tendsto (hLim s0 b) ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨ρ, hρ_nn, _, hρ⟩ := hDR n hn
      rw [hρ s0 b]; exact hρ_nn b
    have hsum1 : ∑ b : StateIdx [D], T_lim s0 b = 1 := by
      have htend : Filter.Tendsto (fun n => ∑ b : StateIdx [D], T_seq n s0 b) Filter.atTop
          (nhds (∑ b : StateIdx [D], T_lim s0 b)) :=
        tendsto_finsetSum Finset.univ fun b _ => hLim s0 b
      have hev : (fun n => ∑ b : StateIdx [D], T_seq n s0 b) =ᶠ[Filter.atTop] (fun _ => (1 : ℝ)) := by
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨ρ, _, hρ_sum, hρ⟩ := hDR n hn
        simp_rw [hρ s0]; exact hρ_sum
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
    let w : ThroughWires [D] [D] :=
      { keepA := ∅
        keepB := ∅
        equiv := Equiv.refl _
        dim_eq := fun i => False.elim (Finset.notMem_empty i.1 i.2) }
    let eB : StateIdx [D] ≃ SubState [D] w.keepBᶜ :=
      { toFun := restrictState w.keepBᶜ
        invFun := fun s j => s ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨w, fun _ _ v => T_lim s0 (eB.symm v), fun v => T_lim s0 (eB.symm v),
      fun _ _ v => hnn _, fun v => hnn _, ?_, fun _ _ => by simp, fun _ a b => ?_⟩
    · rw [← Fintype.sum_equiv eB (fun b => T_lim s0 b) (fun v => T_lim s0 (eB.symm v)) (fun b => by simp)]
      exact hsum1
    · have hm : w.matchStates a b := fun i => False.elim (Finset.notMem_empty i.1 i.2)
      have he : eB.symm (restrictState w.keepBᶜ b) = b := eB.symm_apply_apply b
      simp [hm, he, hconst a b]

/-- **Main Separation Theorem (Erba, Perinotti, Rolino, Tosini, PRA 2024)**:
Measurement incompatibility is **strictly stronger** than irreversible measurement disturbance:
1. In every causal OPT `Θ`, `HasIncompatibility → HasIrreversibility`;
2. There exists a causal classical OPT (`MCT`) with `¬ MCT.HasIncompatibility` and
   `MCT.HasIrreversibility` (which additionally satisfies no-information without disturbance
   and generalized no-broadcasting). -/
theorem incompatibility_strictly_stronger_than_disturbance :
    (∀ Θ : CausalOPT, Θ.HasIncompatibility → Θ.HasIrreversibility) ∧
    (∃ Θ : CausalOPT, ¬ Θ.HasIncompatibility ∧ Θ.HasIrreversibility) :=
  ⟨fun Θ hInc => (Θ.incompatibility_implies_irreversibility hInc).1,
   ⟨MCT, mct_all_obs_compatible, mct_has_irreversibility⟩⟩

end QatlibQuantumInformation.Papers.IncompDisturb24
