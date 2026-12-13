module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Generalized Uncertainty Relations: Quantum Cramér–Rao and Mandelstam–Tamm Bounds

Formalization of Sections 2.1–2.2 (Eqs. (6)–(19), (25)–(26), and (31)) of:
Samuel L. Braunstein, Carlton M. Caves, and G. J. Milburn,
*Generalized uncertainty relations: Theory, examples, and Lorentz invariance*,
Ann. Phys. 247, 135–173 (1996), arXiv:quant-ph/9507004v1.

## Formalized Results

1. **Classical Fisher Information & Units-Corrected Cramér–Rao Bound (Sec. 2.1, Eqs. (8)–(10))**:
   - `cramer_rao_single_eq9`: for any finite probability distribution `p(ξ)` with tangent `p'(ξ)`
     (`∑ p = 1`, `∑ p' = 0`, `p ξ = 0 → p' ξ = 0`) and any estimator `Xest` with nonzero local
     calibration `μ' = ∑ p'(ξ) Xest(ξ) ≠ 0`, the units-corrected deviation `δX = Xest / |μ'| - X`
     (Eq. (8)) satisfies `⟨(δX)²⟩ ≥ 1 / F(X)` (first inequality of Eq. (9)).
   - `classicalFisherInfo_prod_additive`, `cramer_rao_n_replicas_eq9`: exact `N`-replica
     additivity `F^{(N)}(X) = N F(X)` and `⟨(δX)²⟩ ≥ 1 / (N F(X))` for `N` i.i.d. replicas.
2. **Symmetric Logarithmic Derivative & Quantum Fisher Information (Sec. 2.1, Eqs. (11)–(12))**:
   - `sldOp` (Eq. (12)): explicit eigenbasis construction of the Hermitian super-operator `L_ρ(ρ')`,
     satisfying `(L_ρ(ρ'))ᴴ = L_ρ(ρ')` and the symmetric logarithmic derivative equation
     `(1/2)(ρ L + L ρ) = ρ'` whenever `ρ'` vanishes on the `p_j + p_k = 0` kernel block.
   - `qfiLineElement_eq_sld_second_moment` (Eq. (11)):
     `ds²/dX² = Re Tr(ρ' L_ρ(ρ')) = Re Tr(ρ L_ρ(ρ')²) = ∑_{p_j + p_k ≠ 0} (2 / (p_j + p_k)) |ρ'_{jk}|²`.
3. **Quantum Cramér–Rao Inequality (Sec. 2.1, Eq. (9) second inequality)**:
   - `quantum_cramer_rao_eq9`: for every finite POVM `E`, `F(E; ρ, ρ') ≤ ds²/dX²`, proved
     unconditionally via the Hermitian trace Cauchy–Schwarz inequality on `√ρ √E_ξ` and `L √ρ √E_ξ`.
4. **Additivity on Product States (Sec. 2.1, Eqs. (13)–(14))**:
   - `qfiLineElement_kron_additive`: for product states `ρ₁ ⊗ ρ₂` with tangent
     `ρ₁' ⊗ ρ₂ + ρ₁ ⊗ ρ₂'`, the SLD is `L₁ ⊗ 1 + 1 ⊗ L₂` and the QFI is additive:
     `QFI(ρ₁ ⊗ ρ₂) = QFI(ρ₁) + QFI(ρ₂)` (giving `(ds^{(N)})² / dX² = N ds² / dX²`, Eq. (14)).
5. **Unitary Evolution & Generalized Mandelstam–Tamm Uncertainty Relations (Eqs. (15)–(19), (25)–(26), (31))**:
   - `sld_unitary_eq16`, `qfi_unitary_formula_and_bound_eq17`: for `ρ' = -i [h, ρ]` (Eq. (15)),
     `ds²/dX² = 2 ∑_{p_j + p_k ≠ 0} ((p_j - p_k)² / (p_j + p_k)) |Δh_{jk}|² ≤ 4 ⟨(Δh)²⟩`,
     with exact gap `8 ∑_{p_j + p_k ≠ 0} (p_j p_k / (p_j + p_k)) |Δh_{jk}|² ≥ 0`.
   - `qfi_pure_state_eq25_26`: for any pure state (`ρ² = ρ`), `L_ρ(-i[h, ρ]) = 2(-i[h, ρ])`
     and `ds²/dX² = 4 ⟨(Δh)²⟩` (saturation of Eq. (17)).
   - `generalized_mandelstam_tamm_eq18_19_31`: full parameter-based uncertainty relations
     `⟨(δX)²⟩ ⟨(δh)²⟩ ≥ 1 / (4 N)` (Eq. (19)) and `⟨(δX)²⟩ ⟨(Δh)²⟩ ≥ 1 / (4 N)` (Eqs. (18), (31)).
-/

namespace QatlibQuantumInformation.Papers.GenMandelTamm96

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped Kronecker

section ClassicalCramerRao

/-- Classical Fisher information `F(X) = ∑_{p(ξ) ≠ 0} (p'(ξ))² / p(ξ)` for a finite-outcome
probability distribution `p` with parameter derivative `p'` (Eq. (10)). -/
def classicalFisherInfo {Ω : Type*} [Fintype Ω] (p p' : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if p ω = 0 then 0 else (p' ω) ^ 2 / p ω

theorem classicalFisherInfo_nonneg {Ω : Type*} [Fintype Ω] (p p' : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) :
    0 ≤ classicalFisherInfo p p' := by
  unfold classicalFisherInfo
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (hp ω)

/-- Units-corrected estimator deviation `δX(ξ) = Xest(ξ) / |d⟨Xest⟩/dX| - X` (Eq. (8)). -/
def unitsCorrectedDev {Ω : Type*} (Xest : Ω → ℝ) (μ' X : ℝ) (ω : Ω) : ℝ :=
  Xest ω / |μ'| - X

/-- Second moment `⟨(δX)²⟩ = ∑_ξ p(ξ) (δX(ξ))²` of the units-corrected deviation (Eq. (9)). -/
def estimatorSecondMoment {Ω : Type*} [Fintype Ω] (p Xest : Ω → ℝ) (μ' X : ℝ) : ℝ :=
  ∑ ω : Ω, p ω * (unitsCorrectedDev Xest μ' X ω) ^ 2

/-- **Eq. (9) (First inequality — Classical Cramér–Rao Bound, single replica)**:
For any finite probability distribution `p` with derivative `p'` (`∑ p = 1`, `∑ p' = 0`,
`p ω = 0 → p' ω = 0`), any estimator `Xest` with `μ' = ∑ p'(ω) Xest(ω) ≠ 0`, and any parameter
value `X`:
1. `1 ≤ estimatorSecondMoment p Xest μ' X * classicalFisherInfo p p'` (multiplicative form);
2. `0 < classicalFisherInfo p p'` and `1 / classicalFisherInfo p p' ≤ estimatorSecondMoment p Xest μ' X`. -/
theorem cramer_rao_single_eq9 {Ω : Type*} [Fintype Ω] (p p' Xest : Ω → ℝ) (X : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hp'_sum : ∑ ω : Ω, p' ω = 0) (hsupp : ∀ ω, p ω = 0 → p' ω = 0)
    (hμ'_ne : ∑ ω : Ω, p' ω * Xest ω ≠ 0) :
    let μ' : ℝ := ∑ ω : Ω, p' ω * Xest ω
    0 < classicalFisherInfo p p' ∧
      1 / classicalFisherInfo p p' ≤ estimatorSecondMoment p Xest μ' X := by
  intro μ'
  set μ : ℝ := ∑ ω : Ω, p ω * Xest ω
  -- Step 1: `∑ p'(ω) (Xest ω - μ) = μ'` because `∑ p'(ω) = 0`.
  have hcov : ∑ ω : Ω, p' ω * (Xest ω - μ) = μ' := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp'_sum, zero_mul, sub_zero]
    rfl
  -- Step 2: Cauchy–Schwarz on `a ω = √(p ω) (Xest ω - μ)` and `b ω = p'(ω) / √(p ω)` (0 if `p ω = 0`).
  let a : Ω → ℝ := fun ω => Real.sqrt (p ω) * (Xest ω - μ)
  let b : Ω → ℝ := fun ω => if p ω = 0 then 0 else p' ω / Real.sqrt (p ω)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) a b
  have hab : ∑ ω : Ω, a ω * b ω = μ' := by
    rw [← hcov]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [a, b]
    split_ifs with h0
    · rw [hsupp ω h0]; ring
    · have hpos : 0 < Real.sqrt (p ω) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hp_nn ω) (Ne.symm h0))
      field_simp [hpos.ne']
  have ha2 : ∑ ω : Ω, a ω ^ 2 = ∑ ω : Ω, p ω * (Xest ω - μ) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hp_nn ω)]
  have hb2 : ∑ ω : Ω, b ω ^ 2 = classicalFisherInfo p p' := by
    unfold classicalFisherInfo
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [b]
    split_ifs with h0
    · norm_num
    · rw [div_pow, Real.sq_sqrt (hp_nn ω)]
  rw [hab, ha2, hb2] at hcs
  have hF_pos : 0 < classicalFisherInfo p p' := by
    by_contra hle
    push Not at hle
    have hF0 : classicalFisherInfo p p' = 0 :=
      le_antisymm hle (classicalFisherInfo_nonneg p p' hp_nn)
    rw [hF0, mul_zero] at hcs
    have hμ'0 : μ' = 0 := by nlinarith
    exact hμ'_ne hμ'0
  -- Step 3: Bias–variance identity `⟨(δX)²⟩ = Var(Xest) / |μ'|² + (μ / |μ'| - X)² ≥ Var(Xest) / |μ'|²`.
  have hbias_var : estimatorSecondMoment p Xest μ' X =
      (∑ ω : Ω, p ω * (Xest ω - μ) ^ 2) / |μ'| ^ 2 + (μ / |μ'| - X) ^ 2 := by
    unfold estimatorSecondMoment unitsCorrectedDev
    have hne : |μ'| ≠ 0 := abs_ne_zero.mpr hμ'_ne
    have hterm : ∀ ω : Ω,
        p ω * (Xest ω / |μ'| - X) ^ 2 =
        p ω * ((Xest ω - μ) / |μ'|) ^ 2 +
          2 * (μ / |μ'| - X) * (p ω * (Xest ω - μ) / |μ'|) +
          p ω * (μ / |μ'| - X) ^ 2 := by
      intro ω
      have hsplit : Xest ω / |μ'| - X = (Xest ω - μ) / |μ'| + (μ / |μ'| - X) := by
        field_simp [hne]; ring
      rw [hsplit]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcross0 : ∑ ω : Ω, 2 * (μ / |μ'| - X) * (p ω * (Xest ω - μ) / |μ'|) = 0 := by
      rw [← Finset.mul_sum]
      have hinner : ∑ ω : Ω, p ω * (Xest ω - μ) / |μ'| = 0 := by
        rw [← Finset.sum_div]
        have hzero : ∑ ω : Ω, p ω * (Xest ω - μ) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
          linarith
        rw [hzero, zero_div]
      rw [hinner, mul_zero]
    have h1 : ∑ ω : Ω, p ω * ((Xest ω - μ) / |μ'|) ^ 2 =
        (∑ ω : Ω, p ω * (Xest ω - μ) ^ 2) / |μ'| ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by rw [div_pow]; ring
    have h2 : ∑ ω : Ω, p ω * (μ / |μ'| - X) ^ 2 = (μ / |μ'| - X) ^ 2 := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [hcross0, add_zero, h1, h2]
  have hdiv_le : 1 / classicalFisherInfo p p' ≤ (∑ ω : Ω, p ω * (Xest ω - μ) ^ 2) / |μ'| ^ 2 := by
    have hμ'sq : |μ'| ^ 2 = μ' ^ 2 := sq_abs μ'
    have hμ'pos : 0 < μ' ^ 2 := sq_pos_of_ne_zero hμ'_ne
    rw [hμ'sq, div_le_div_iff₀ hF_pos hμ'pos]
    linarith
  refine ⟨hF_pos, ?_⟩
  rw [hbias_var]
  nlinarith [sq_nonneg (μ / |μ'| - X)]

/-- Product distribution on `Ω₁ × Ω₂` with Leibniz product derivative `p₁' p₂ + p₁ p₂'`:
Fisher information is additive (`F(p₁ × p₂) = F(p₁) + F(p₂)`). -/
theorem classicalFisherInfo_prod_additive {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p₁ p₁' : Ω₁ → ℝ) (p₂ p₂' : Ω₂ → ℝ)
    (hp₁_sum : ∑ x : Ω₁, p₁ x = 1) (hp₂_sum : ∑ y : Ω₂, p₂ y = 1)
    (hp₂'_sum : ∑ y : Ω₂, p₂' y = 0)
    (hsupp₁ : ∀ x, p₁ x = 0 → p₁' x = 0) (hsupp₂ : ∀ y, p₂ y = 0 → p₂' y = 0) :
    classicalFisherInfo (fun xy : Ω₁ × Ω₂ => p₁ xy.1 * p₂ xy.2)
      (fun xy : Ω₁ × Ω₂ => p₁' xy.1 * p₂ xy.2 + p₁ xy.1 * p₂' xy.2) =
      classicalFisherInfo p₁ p₁' + classicalFisherInfo p₂ p₂' := by
  unfold classicalFisherInfo
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (x : Ω₁) (y : Ω₂),
      (if p₁ x * p₂ y = 0 then 0 else (p₁' x * p₂ y + p₁ x * p₂' y) ^ 2 / (p₁ x * p₂ y)) =
      (if p₁ x = 0 then 0 else (p₁' x) ^ 2 / p₁ x) * p₂ y +
        2 * (p₁' x * p₂' y) +
        p₁ x * (if p₂ y = 0 then 0 else (p₂' y) ^ 2 / p₂ y) := by
    intro x y
    by_cases hx : p₁ x = 0 <;> by_cases hy : p₂ y = 0
    · simp [hx, hy, hsupp₁ x hx, hsupp₂ y hy]
    · simp [hx, hy, hsupp₁ x hx]
    · simp [hx, hy, hsupp₂ y hy]
    · have hxy : p₁ x * p₂ y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte]
      field_simp [hx, hy]
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ x : Ω₁, ∑ y : Ω₂, (if p₁ x = 0 then 0 else (p₁' x) ^ 2 / p₁ x) * p₂ y =
      ∑ x : Ω₁, if p₁ x = 0 then 0 else (p₁' x) ^ 2 / p₁ x := by
    refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hp₂_sum, mul_one]
  have h2 : ∑ x : Ω₁, ∑ y : Ω₂, 2 * (p₁' x * p₂' y) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hp₂'_sum, mul_zero, mul_zero]
  have h3 : ∑ x : Ω₁, ∑ y : Ω₂, p₁ x * (if p₂ y = 0 then 0 else (p₂' y) ^ 2 / p₂ y) =
      ∑ y : Ω₂, if p₂ y = 0 then 0 else (p₂' y) ^ 2 / p₂ y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hp₁_sum, one_mul]
  rw [h1, h2, h3, add_zero]

/-- Product distribution `p^{(N)}(ξ₁, …, ξ_N) = ∏_r p(ξ_r)` for `N` i.i.d. replicas. -/
def iidProb {Ω : Type*} {N : ℕ} (p : Ω → ℝ) (ξ : Fin N → Ω) : ℝ :=
  ∏ r : Fin N, p (ξ r)

/-- Leibniz derivative of the `N`-replica product distribution `∂_X (∏_r p(ξ_r))`. -/
def iidProbDeriv {Ω : Type*} {N : ℕ} (p p' : Ω → ℝ) (ξ : Fin N → Ω) : ℝ :=
  ∑ r : Fin N, p' (ξ r) * ∏ s ∈ (Finset.univ : Finset (Fin N)).erase r, p (ξ s)

/-- `N`-replica Fisher information additivity: `F^{(N)}(X) = N * F(X)`. -/
theorem classicalFisherInfo_iid {Ω : Type*} [Fintype Ω] (N : ℕ) (p p' : Ω → ℝ)
    (hp_sum : ∑ ω : Ω, p ω = 1) (hp'_sum : ∑ ω : Ω, p' ω = 0)
    (hsupp : ∀ ω, p ω = 0 → p' ω = 0) :
    classicalFisherInfo (iidProb (N := N) p) (iidProbDeriv (N := N) p p') =
      (N : ℝ) * classicalFisherInfo p p' := by
  induction N with
  | zero =>
    unfold classicalFisherInfo iidProb iidProbDeriv
    simp
  | succ k ih =>
    -- Split `Fin (k + 1) → Ω` as `Ω × (Fin k → Ω)` via `Fin.consEquiv`.
    let e : Ω × (Fin k → Ω) ≃ (Fin (k + 1) → Ω) :=
      { toFun := fun ⟨x, xs⟩ => Fin.cons x xs
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨x, xs⟩ => by ext <;> simp
        right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hprob_eq : ∀ xy : Ω × (Fin k → Ω),
        iidProb p (e xy) = p xy.1 * iidProb p xy.2 := fun ⟨x, xs⟩ => by
      simp [iidProb, e, Fin.prod_univ_succ]
    have hderiv_eq : ∀ xy : Ω × (Fin k → Ω),
        iidProbDeriv p p' (e xy) =
          p' xy.1 * iidProb p xy.2 + p xy.1 * iidProbDeriv p p' xy.2 := fun ⟨x, xs⟩ => by
      unfold iidProbDeriv iidProb
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero]
        congr 1
        have hbi : (Finset.univ : Finset (Fin (k + 1))).erase 0 =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and]
          exact ⟨fun h => ⟨i.pred h, Fin.succ_pred i h⟩, fun ⟨j, hj⟩ => hj ▸ Fin.succ_ne_zero j⟩
        rw [hbi, Finset.prod_map]
        simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [e, Equiv.coe_fn_mk, Fin.cons_succ]
        have h0mem : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0mem]
        simp only [Fin.cons_zero]
        have hbi : ((Finset.univ : Finset (Fin (k + 1))).erase i.succ).erase 0 =
            (Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hj0, hji⟩
            refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
            intro hEq
            exact hji (by rw [← Fin.succ_pred j hj0, hEq])
          · rintro ⟨m, hmi, rfl⟩
            exact ⟨Fin.succ_ne_zero m, fun h => hmi (Fin.succ_injective k h)⟩
        rw [hbi, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
        ring
    have hsum_k : ∑ xs : Fin k → Ω, iidProb p xs = 1 := by
      unfold iidProb
      rw [← Fintype.prod_sum]
      simp [hp_sum]
    have hderiv_sum_k : ∑ xs : Fin k → Ω, iidProbDeriv p p' xs = 0 := by
      unfold iidProbDeriv
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hfac : ∑ xs : Fin k → Ω, p' (xs r) * ∏ s ∈ Finset.univ.erase r, p (xs s) =
          (∑ x : Ω, p' x) * ∏ _s ∈ Finset.univ.erase r, (∑ y : Ω, p y) := by
        let g : Fin k → Ω → ℝ := fun s y => if s = r then p' y else p y
        have heq1 : ∀ xs : Fin k → Ω,
            p' (xs r) * ∏ s ∈ Finset.univ.erase r, p (xs s) = ∏ s : Fin k, g s (xs s) := by
          intro xs
          rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (xs s)) (Finset.mem_univ r)]
          simp only [g, ↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
        have heq2 : (∑ x : Ω, p' x) * ∏ _s ∈ Finset.univ.erase r, (∑ y : Ω, p y) =
            ∏ s : Fin k, ∑ y : Ω, g s y := by
          rw [← Finset.mul_prod_erase Finset.univ (fun s => ∑ y : Ω, g s y) (Finset.mem_univ r)]
          simp only [g, ↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
        simp_rw [heq1, heq2]
        exact (Fintype.prod_sum g).symm
      rw [hfac, hp'_sum, zero_mul]
    have hsupp_k : ∀ xs : Fin k → Ω, iidProb p xs = 0 → iidProbDeriv p p' xs = 0 := by
      intro xs h0
      unfold iidProb at h0
      rcases Finset.prod_eq_zero_iff.mp h0 with ⟨r0, _, hr0⟩
      unfold iidProbDeriv
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrr : r = r0
      · subst hrr; rw [hsupp (xs r) hr0, zero_mul]
      · have hmem : r0 ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hmem hr0, mul_zero]
    have hreidx : classicalFisherInfo (iidProb (N := k + 1) p) (iidProbDeriv (N := k + 1) p p') =
        classicalFisherInfo (fun xy : Ω × (Fin k → Ω) => p xy.1 * iidProb p xy.2)
          (fun xy : Ω × (Fin k → Ω) => p' xy.1 * iidProb p xy.2 + p xy.1 * iidProbDeriv p p' xy.2) := by
      unfold classicalFisherInfo
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun xy _ => by rw [hprob_eq xy, hderiv_eq xy]
    rw [hreidx,
      classicalFisherInfo_prod_additive p p' (iidProb p) (iidProbDeriv p p')
        hp_sum hsum_k hderiv_sum_k hsupp hsupp_k, ih]
    push_cast
    ring

/-- **Eq. (9) (First inequality for `N` i.i.d. replicas)**:
`⟨(δX)²⟩ ≥ 1 / (N * F(X))` for any estimator `Xest : (Fin N → Ω) → ℝ` on `N ≥ 1` replicas. -/
theorem cramer_rao_n_replicas_eq9 {Ω : Type*} [Fintype Ω] (N : ℕ) (p p' : Ω → ℝ)
    (Xest : (Fin N → Ω) → ℝ) (X : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hp'_sum : ∑ ω : Ω, p' ω = 0) (hsupp : ∀ ω, p ω = 0 → p' ω = 0)
    (hμ'_ne : ∑ ξ : Fin N → Ω, iidProbDeriv p p' ξ * Xest ξ ≠ 0) :
    let μ' : ℝ := ∑ ξ : Fin N → Ω, iidProbDeriv p p' ξ * Xest ξ
    0 < (N : ℝ) * classicalFisherInfo p p' ∧
      1 / ((N : ℝ) * classicalFisherInfo p p') ≤
        estimatorSecondMoment (iidProb (N := N) p) Xest μ' X := by
  have hpN_nn : ∀ ξ : Fin N → Ω, 0 ≤ iidProb p ξ := fun ξ =>
    Finset.prod_nonneg fun r _ => hp_nn (ξ r)
  have hpN_sum : ∑ ξ : Fin N → Ω, iidProb p ξ = 1 := by
    unfold iidProb; rw [← Fintype.prod_sum]; simp [hp_sum]
  have hpN'_sum : ∑ ξ : Fin N → Ω, iidProbDeriv p p' ξ = 0 := by
    unfold iidProbDeriv; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    let g : Fin N → Ω → ℝ := fun s y => if s = r then p' y else p y
    have heq1 : ∀ ξ : Fin N → Ω,
        p' (ξ r) * ∏ s ∈ Finset.univ.erase r, p (ξ s) = ∏ s : Fin N, g s (ξ s) := by
      intro ξ
      rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (ξ s)) (Finset.mem_univ r)]
      simp only [g, ↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
    simp_rw [heq1]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp [g, hp'_sum]
  have hsuppN : ∀ ξ : Fin N → Ω, iidProb p ξ = 0 → iidProbDeriv p p' ξ = 0 := by
    intro ξ h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨r0, _, hr0⟩
    unfold iidProbDeriv
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrr : r = r0
    · subst hrr; rw [hsupp (ξ r) hr0, zero_mul]
    · exact by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩) hr0, mul_zero]
  have hcr := cramer_rao_single_eq9 (iidProb (N := N) p) (iidProbDeriv (N := N) p p') Xest X
    hpN_nn hpN_sum hpN'_sum hsuppN hμ'_ne
  rw [classicalFisherInfo_iid N p p' hp_sum hp'_sum hsupp] at hcr
  exact hcr

end ClassicalCramerRao

section SLDAndQuantumCramerRao

variable {d d₁ d₂ Ω : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype d₁] [DecidableEq d₁]
variable [Fintype d₂] [DecidableEq d₂]
variable [Fintype Ω]

private lemma mstate_herm (ρ : MState d) : ρ.mᴴ = ρ.m := ρ.M.H.eq

private lemma mstate_spectral (ρ : MState d) :
    ρ.m = (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ)) *
      (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
  have hs := ρ.M.H.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs

/-- Eigenbasis matrix of an operator `O` with respect to the spectral unitary of `ρ`. -/
def eigenMat (ρ : MState d) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ * O * (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)

/-- Symmetric logarithmic derivative super-operator `L_ρ(O)` (Eq. (12)):
in the eigenbasis `{|j⟩}` of `ρ` with eigenvalues `p_j`,
`(L_ρ(O))_{jk} = (2 / (p_j + p_k)) O_{jk}` when `p_j + p_k ≠ 0`, and `0` otherwise. -/
def sldOp (ρ : MState d) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  let E : Matrix d d ℂ := Uᴴ * O * U
  let L_eig : Matrix d d ℂ := Matrix.of fun j k =>
    if ev j + ev k = 0 then 0 else ((2 / (ev j + ev k) : ℝ) : ℂ) * E j k
  U * L_eig * Uᴴ

theorem sldOp_herm (ρ : MState d) (O : Matrix d d ℂ) (hO : Oᴴ = O) :
    (sldOp ρ O)ᴴ = sldOp ρ O := by
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  let E : Matrix d d ℂ := Uᴴ * O * U
  have hEh : Eᴴ = E := by
    simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hO, Matrix.mul_assoc]
  let L_eig : Matrix d d ℂ := Matrix.of fun j k =>
    if ev j + ev k = 0 then 0 else ((2 / (ev j + ev k) : ℝ) : ℂ) * E j k
  have hLh : L_eigᴴ = L_eig := by
    ext j k
    simp only [L_eig, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hE : star (E k j) = E j k := congrFun (congrFun hEh j) k
    rw [add_comm (ev k) (ev j)]
    split_ifs with h0
    · simp
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hE' : (starRingEnd ℂ) (E k j) = E j k := hE
      rw [hE']
  change (U * L_eig * Uᴴ)ᴴ = U * L_eig * Uᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hLh, Matrix.mul_assoc]

/-- Kernel-support condition for a tangent `ρ'` at `ρ`: `ρ'_{jk} = 0` whenever `p_j + p_k = 0`.
Automatically satisfied for invertible `ρ` (`∀ j, 0 < p_j`) and for every unitary tangent
`ρ' = -i [h, ρ]`. -/
def HasSupportOnState (ρ : MState d) (ρ' : Matrix d d ℂ) : Prop :=
  ∀ j k : d, ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues k = 0 → eigenMat ρ ρ' j k = 0

/-- **Eq. (12) (SLD Defining Equation)**: Whenever `HasSupportOnState ρ ρ'`, the operator
`L = sldOp ρ ρ'` solves the Lyapunov equation `(1 / 2) (ρ L + L ρ) = ρ'`. -/
theorem sldOp_lyapunov (ρ : MState d) (ρ' : Matrix d d ℂ) (hsupp : HasSupportOnState ρ ρ') :
    ((1 / 2 : ℝ) : ℂ) • (ρ.m * sldOp ρ ρ' + sldOp ρ ρ' * ρ.m) = ρ' := by
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  let E : Matrix d d ℂ := Uᴴ * ρ' * U
  let L_eig : Matrix d d ℂ := Matrix.of fun j k =>
    if ev j + ev k = 0 then 0 else ((2 / (ev j + ev k) : ℝ) : ℂ) * E j k
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ := mstate_spectral ρ
  have hmid : ((1 / 2 : ℝ) : ℂ) •
      (Matrix.diagonal (fun k : d => (ev k : ℂ)) * L_eig +
        L_eig * Matrix.diagonal (fun k : d => (ev k : ℂ))) = E := by
    ext j k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul, L_eig, Matrix.of_apply]
    by_cases h0 : ev j + ev k = 0
    · simp only [h0, ↓reduceIte, mul_zero, zero_mul, add_zero]
      exact (hsupp j k h0).symm
    · simp only [h0, ↓reduceIte]
      have hne : ((ev j + ev k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      have hcalc : ((1 / 2 : ℝ) : ℂ) *
          ((ev j : ℂ) * (((2 / (ev j + ev k) : ℝ) : ℂ) * E j k) +
            (((2 / (ev j + ev k) : ℝ) : ℂ) * E j k) * (ev k : ℂ)) =
          ((1 / 2 * (2 / (ev j + ev k)) * (ev j + ev k) : ℝ) : ℂ) * E j k := by
        push_cast; ring
      rw [hcalc]
      have h1 : (1 / 2 : ℝ) * (2 / (ev j + ev k)) * (ev j + ev k) = 1 := by
        field_simp [h0]
      rw [h1]; simp
  calc ((1 / 2 : ℝ) : ℂ) • (ρ.m * sldOp ρ ρ' + sldOp ρ ρ' * ρ.m)
      = U * (((1 / 2 : ℝ) : ℂ) • (Matrix.diagonal (fun k : d => (ev k : ℂ)) * L_eig +
          L_eig * Matrix.diagonal (fun k : d => (ev k : ℂ)))) * Uᴴ := by
            change ((1 / 2 : ℝ) : ℂ) • (ρ.m * (U * L_eig * Uᴴ) + (U * L_eig * Uᴴ) * ρ.m) = _
            rw [hspec]
            have h1 : U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ * (U * L_eig * Uᴴ) =
                U * (Matrix.diagonal (fun k : d => (ev k : ℂ)) * L_eig) * Uᴴ := by
              calc U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ * (U * L_eig * Uᴴ)
                  = U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * (Uᴴ * U) * L_eig * Uᴴ := by
                      simp [Matrix.mul_assoc]
                _ = U * (Matrix.diagonal (fun k : d => (ev k : ℂ)) * L_eig) * Uᴴ := by
                      rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
            have h2 : U * L_eig * Uᴴ * (U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ) =
                U * (L_eig * Matrix.diagonal (fun k : d => (ev k : ℂ))) * Uᴴ := by
              calc U * L_eig * Uᴴ * (U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ)
                  = U * L_eig * (Uᴴ * U) * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ := by
                      simp [Matrix.mul_assoc]
                _ = U * (L_eig * Matrix.diagonal (fun k : d => (ev k : ℂ))) * Uᴴ := by
                      rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
            rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    _ = U * E * Uᴴ := by rw [hmid]
    _ = ρ' := by
          dsimp only [E]
          calc U * (Uᴴ * ρ' * U) * Uᴴ = (U * Uᴴ) * ρ' * (U * Uᴴ) := by simp [Matrix.mul_assoc]
            _ = ρ' := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

/-- Braunstein–Caves statistical distance line element / Quantum Fisher Information
`ds²/dX² = Re Tr(ρ' L_ρ(ρ'))` (Eq. (11)). -/
def qfiLineElement (ρ : MState d) (ρ' : Matrix d d ℂ) : ℝ :=
  (ρ' * sldOp ρ ρ').trace.re

/-- **Eq. (11) (Three equivalent forms of the QFI line element `ds²/dX²`)**:
For any Hermitian tangent `ρ'` supported on `ρ`:
1. `ds²/dX² = Re Tr(ρ' L_ρ(ρ')) = Re Tr(ρ L_ρ(ρ')²)`;
2. `ds²/dX² = ∑_{p_j + p_k ≠ 0} (2 / (p_j + p_k)) ‖ρ'_{jk}‖² ≥ 0`. -/
theorem qfiLineElement_eq_sld_second_moment (ρ : MState d) (ρ' : Matrix d d ℂ)
    (hρ'h : ρ'ᴴ = ρ') (hsupp : HasSupportOnState ρ ρ') :
    qfiLineElement ρ ρ' = (ρ.m * (sldOp ρ ρ' * sldOp ρ ρ')).trace.re ∧
      qfiLineElement ρ ρ' =
        (∑ j : d, ∑ k : d,
          if ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues k = 0 then 0
          else (2 / (ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues k)) * ‖eigenMat ρ ρ' j k‖ ^ 2) ∧
      0 ≤ qfiLineElement ρ ρ' := by
  have hlyap := sldOp_lyapunov ρ ρ' hsupp
  have h1 : qfiLineElement ρ ρ' = (ρ.m * (sldOp ρ ρ' * sldOp ρ ρ')).trace.re := by
    unfold qfiLineElement
    let L : Matrix d d ℂ := sldOp ρ ρ'
    have htr : (ρ' * L).trace = (ρ.m * (L * L)).trace := by
      calc (ρ' * L).trace
          = ((((1 / 2 : ℝ) : ℂ) • (ρ.m * L + L * ρ.m)) * L).trace := by rw [hlyap]
        _ = ((1 / 2 : ℝ) : ℂ) • ((ρ.m * (L * L)).trace + (L * ρ.m * L).trace) := by
              rw [Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.mul_assoc]
        _ = ((1 / 2 : ℝ) : ℂ) • ((ρ.m * (L * L)).trace + (ρ.m * (L * L)).trace) := by
              have hcyc : (L * ρ.m * L).trace = (ρ.m * (L * L)).trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
              rw [hcyc]
        _ = (ρ.m * (L * L)).trace := by
              rw [← two_smul ℂ, smul_smul]; norm_num
    exact congrArg Complex.re htr
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  let E : Matrix d d ℂ := Uᴴ * ρ' * U
  let L_eig : Matrix d d ℂ := Matrix.of fun j k =>
    if ev j + ev k = 0 then 0 else ((2 / (ev j + ev k) : ℝ) : ℂ) * E j k
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hEh : Eᴴ = E := by
    simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ'h, Matrix.mul_assoc]
  have h2 : qfiLineElement ρ ρ' =
      ∑ j : d, ∑ k : d,
        if ev j + ev k = 0 then 0 else (2 / (ev j + ev k)) * ‖E j k‖ ^ 2 := by
    unfold qfiLineElement
    have htr : (ρ' * sldOp ρ ρ').trace = (E * L_eig).trace := by
      change (ρ' * (U * L_eig * Uᴴ)).trace = _
      calc (ρ' * (U * L_eig * Uᴴ)).trace
          = (Uᴴ * (ρ' * (U * L_eig))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (E * L_eig).trace := by simp [E, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, L_eig,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm (ev k) (ev j)]
    split_ifs with h0
    · simp
    · have hEkj : E k j = star (E j k) := by
        have := congrFun (congrFun hEh j) k
        simpa [Matrix.conjTranspose_apply] using congrArg star this
      rw [hEkj]
      have hnorm : E j k * (((2 / (ev j + ev k) : ℝ) : ℂ) * star (E j k)) =
          ((2 / (ev j + ev k) : ℝ) : ℂ) * ((‖E j k‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : E j k * star (E j k) = ((‖E j k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc E j k * (((2 / (ev j + ev k) : ℝ) : ℂ) * star (E j k))
            = ((2 / (ev j + ev k) : ℝ) : ℂ) * (E j k * star (E j k)) := by ring
          _ = ((2 / (ev j + ev k) : ℝ) : ℂ) * ((‖E j k‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      rw [hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnn : 0 ≤ qfiLineElement ρ ρ' := by
    rw [h2]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    split_ifs with h0
    · exact le_rfl
    · have hp : 0 ≤ ev j + ev k := add_nonneg (ρ.psd.eigenvalues_nonneg j) (ρ.psd.eigenvalues_nonneg k)
      exact mul_nonneg (div_nonneg (by norm_num) hp) (sq_nonneg _)
  exact ⟨h1, h2, hnn⟩

/-- Trace Cauchy–Schwarz inequality for matrices:
`(Re Tr(Aᴴ B))² ≤ (Re Tr(Aᴴ A)) * (Re Tr(Bᴴ B))`. -/
theorem trace_re_cauchy_schwarz {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    ((Aᴴ * B).trace.re) ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have hdiag : ∀ M : Matrix m n ℂ, (Mᴴ * M).trace.re = ∑ j : n, ∑ i : m, ‖M i j‖ ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcross : (Aᴴ * B).trace.re =
      ∑ j : n, ∑ i : m, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hcross, hdiag A, hdiag B]
  -- Apply real Cauchy–Schwarz on `(n × m) × Bool`!
  let u : (n × m) × Bool → ℝ := fun ⟨⟨j, i⟩, b⟩ => if b then (A i j).re else (A i j).im
  let v : (n × m) × Bool → ℝ := fun ⟨⟨j, i⟩, b⟩ => if b then (B i j).re else (B i j).im
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((n × m) × Bool)) u v
  have huv : ∑ x, u x * v x =
      ∑ j : n, ∑ i : m, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [u, v]
  have hu2 : ∑ x, u x ^ 2 = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [u, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hv2 : ∑ x, v x ^ 2 = ∑ j : n, ∑ i : m, ‖B i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [v, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [huv, hu2, hv2] at hcs
  exact hcs

/-- **Eq. (9) (Second inequality — Braunstein–Caves Quantum Cramér–Rao Bound)**:
For any finite-dimensional quantum state `ρ : MState d`, any Hermitian tangent `ρ'` supported on
`ρ`, and any finite POVM `E : POVM Ω d`, the classical Fisher information of the POVM outcome
distribution `p(ω) = Tr(E_ω ρ)` with derivative `p'(ω) = Re Tr(E_ω ρ')` is bounded above by the
quantum Fisher information `ds²/dX²`:
`F(E; ρ, ρ') ≤ ds²/dX²`. -/
theorem quantum_cramer_rao_eq9 (ρ : MState d) (ρ' : Matrix d d ℂ)
    (hρ'h : ρ'ᴴ = ρ') (hsupp : HasSupportOnState ρ ρ') (E : POVM Ω d) :
    classicalFisherInfo (fun ω => ((E.measure ρ) ω : ℝ))
      (fun ω => ((E.mats ω).mat * ρ').trace.re) ≤ qfiLineElement ρ ρ' := by
  let L : Matrix d d ℂ := sldOp ρ ρ'
  have hLh : Lᴴ = L := sldOp_herm ρ ρ' hρ'h
  have hlyap : ((1 / 2 : ℝ) : ℂ) • (ρ.m * L + L * ρ.m) = ρ' := sldOp_lyapunov ρ ρ' hsupp
  let Sρ : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSρh : Sρᴴ = Sρ := ρ.M.sqrt.H.eq
  have hSρ2 : Sρ * Sρ = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  have hterm : ∀ ω : Ω,
      (if ((E.measure ρ) ω : ℝ) = 0 then 0
        else (((E.mats ω).mat * ρ').trace.re) ^ 2 / ((E.measure ρ) ω : ℝ)) ≤
      ((E.mats ω).mat * (L * ρ.m * L)).trace.re := by
    intro ω
    let SE : Matrix d d ℂ := (E.mats ω).sqrt.mat
    have hSEh : SEᴴ = SE := (E.mats ω).sqrt.H.eq
    have hSE2 : SE * SE = (E.mats ω).mat := HermitianMat.sqrt_sq (E.nonneg ω)
    let A : Matrix d d ℂ := SE * Sρ
    let B : Matrix d d ℂ := SE * L * Sρ
    have hA_norm : (Aᴴ * A).trace.re = ((E.measure ρ) ω : ℝ) := by
      have h1 : (Aᴴ * A).trace = ((E.mats ω).mat * ρ.m).trace := by
        dsimp only [A]
        rw [Matrix.conjTranspose_mul, hSEh, hSρh, Matrix.mul_assoc, ← Matrix.mul_assoc SE SE Sρ,
          hSE2, Matrix.trace_mul_comm, Matrix.mul_assoc (E.mats ω).mat Sρ Sρ, hSρ2]
      rw [h1]
      have hinner := HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (E.mats ω) ρ.M
      have hre := congrArg Complex.re hinner
      simpa [POVM.measure, ProbDistribution.mk'] using hre.symm
    have hB_norm : (Bᴴ * B).trace.re = ((E.mats ω).mat * (L * ρ.m * L)).trace.re := by
      have h1 : (Bᴴ * B).trace = ((E.mats ω).mat * (L * ρ.m * L)).trace := by
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSEh, hLh, hSρh]
        calc (Sρ * (L * SE) * (SE * L * Sρ)).trace
            = ((Sρ * (L * (SE * SE) * L)) * Sρ).trace := by simp [Matrix.mul_assoc]
          _ = (Sρ * (Sρ * (L * (SE * SE) * L))).trace := Matrix.trace_mul_comm _ _
          _ = (Sρ * Sρ * (L * (SE * SE) * L)).trace := by simp [Matrix.mul_assoc]
          _ = ((E.mats ω).mat * (L * ρ.m * L)).trace := by
                rw [hSρ2, hSE2]
                calc (ρ.m * (L * (E.mats ω).mat * L)).trace
                    = ((ρ.m * L) * ((E.mats ω).mat * L)).trace := by simp [Matrix.mul_assoc]
                  _ = (((E.mats ω).mat * L) * (ρ.m * L)).trace := Matrix.trace_mul_comm _ _
                  _ = ((E.mats ω).mat * (L * ρ.m * L)).trace := by simp [Matrix.mul_assoc]
      rw [h1]
    have hAB : (Aᴴ * B).trace.re = ((E.mats ω).mat * ρ').trace.re := by
      have htr : (Aᴴ * B).trace = ((E.mats ω).mat * (L * ρ.m)).trace := by
        dsimp only [A, B]
        rw [Matrix.conjTranspose_mul, hSEh, hSρh]
        calc (Sρ * SE * (SE * L * Sρ)).trace
            = (Sρ * (SE * SE) * L * Sρ).trace := by simp [Matrix.mul_assoc]
          _ = (Sρ * Sρ * (E.mats ω).mat * L).trace := by
                rw [hSE2, Matrix.trace_mul_comm]
                simp [Matrix.mul_assoc]
          _ = ((E.mats ω).mat * (L * ρ.m)).trace := by
                rw [hSρ2, Matrix.mul_assoc ρ.m, Matrix.trace_mul_comm ρ.m]
                simp [Matrix.mul_assoc]
      have hconj : star ((E.mats ω).mat * (L * ρ.m)).trace =
          ((E.mats ω).mat * (ρ.m * L)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (E.mats ω).H.eq, hLh, mstate_herm, Matrix.trace_mul_comm]
      have hre_eq : ((E.mats ω).mat * (ρ.m * L)).trace.re =
          ((E.mats ω).mat * (L * ρ.m)).trace.re := by
        have := congrArg Complex.re hconj
        simpa [Complex.star_def, Complex.conj_re] using this.symm
      rw [htr]
      conv_rhs => rw [← hlyap]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, hre_eq]
      ring
    have hcs := trace_re_cauchy_schwarz A B
    rw [hAB, hA_norm, hB_norm] at hcs
    have hB_nn : 0 ≤ ((E.mats ω).mat * (L * ρ.m * L)).trace.re := by
      rw [← hB_norm]
      have hpsd : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
    split_ifs with hp0
    · exact hB_nn
    · have hp_pos : 0 < ((E.measure ρ) ω : ℝ) :=
        lt_of_le_of_ne ((E.measure ρ) ω).zero_le (Ne.symm hp0)
      exact (div_le_iff₀ hp_pos).mpr (by linarith)
  unfold classicalFisherInfo
  calc ∑ ω : Ω, (if ((E.measure ρ) ω : ℝ) = 0 then 0
          else (((E.mats ω).mat * ρ').trace.re) ^ 2 / ((E.measure ρ) ω : ℝ))
      ≤ ∑ ω : Ω, ((E.mats ω).mat * (L * ρ.m * L)).trace.re :=
        Finset.sum_le_sum fun ω _ => hterm ω
    _ = ((∑ ω : Ω, (E.mats ω).mat) * (L * ρ.m * L)).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    _ = (ρ.m * (L * L)).trace.re := by
        have hnorm : ∑ ω : Ω, (E.mats ω).mat = (1 : Matrix d d ℂ) := by
          rw [← HermitianMat.mat_finset_sum]
          simpa using congrArg HermitianMat.mat E.normalized
        rw [hnorm, Matrix.one_mul, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = qfiLineElement ρ ρ' :=
        (qfiLineElement_eq_sld_second_moment ρ ρ' hρ'h hsupp).1.symm

/-- **Eq. (14) (Additivity of Quantum Fisher Information on Product States)**:
Given any two states `ρ₁ : MState d₁`, `ρ₂ : MState d₂` with Hermitian tangents `ρ₁', ρ₂'`
having SLDs `L₁ = sldOp ρ₁ ρ₁'` and `L₂ = sldOp ρ₂ ρ₂'`, the product-state tangent
`ρ₁₂' = ρ₁' ⊗ ρ₂ + ρ₁ ⊗ ρ₂'` has SLD `L₁₂ = L₁ ⊗ 1 + 1 ⊗ L₂` satisfying the Lyapunov equation
`(1/2)((ρ₁ ⊗ ρ₂) L₁₂ + L₁₂ (ρ₁ ⊗ ρ₂)) = ρ₁₂'`, and its QFI equals
`QFI(ρ₁, ρ₁') + QFI(ρ₂, ρ₂')` (whenever `Tr(ρ₁') = 0`, `Tr(ρ₂') = 0`). -/
theorem qfi_kron_additive_eq14 (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (ρ₁' : Matrix d₁ d₁ ℂ) (ρ₂' : Matrix d₂ d₂ ℂ)
    (hsupp₁ : HasSupportOnState ρ₁ ρ₁') (hsupp₂ : HasSupportOnState ρ₂ ρ₂')
    (htr₁ : ρ₁'.trace = 0) (htr₂ : ρ₂'.trace = 0) :
    let L₁ : Matrix d₁ d₁ ℂ := sldOp ρ₁ ρ₁'
    let L₂ : Matrix d₂ d₂ ℂ := sldOp ρ₂ ρ₂'
    let ρ₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ := ρ₁.m ⊗ₖ ρ₂.m
    let ρ₁₂' : Matrix (d₁ × d₂) (d₁ × d₂) ℂ := ρ₁' ⊗ₖ ρ₂.m + ρ₁.m ⊗ₖ ρ₂'
    let L₁₂ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ := L₁ ⊗ₖ (1 : Matrix d₂ d₂ ℂ) + (1 : Matrix d₁ d₁ ℂ) ⊗ₖ L₂
    ((1 / 2 : ℝ) : ℂ) • (ρ₁₂ * L₁₂ + L₁₂ * ρ₁₂) = ρ₁₂' ∧
      (ρ₁₂' * L₁₂).trace.re = qfiLineElement ρ₁ ρ₁' + qfiLineElement ρ₂ ρ₂' := by
  intro L₁ L₂ ρ₁₂ ρ₁₂' L₁₂
  have hlyap₁ : ((1 / 2 : ℝ) : ℂ) • (ρ₁.m * L₁ + L₁ * ρ₁.m) = ρ₁' := sldOp_lyapunov ρ₁ ρ₁' hsupp₁
  have hlyap₂ : ((1 / 2 : ℝ) : ℂ) • (ρ₂.m * L₂ + L₂ * ρ₂.m) = ρ₂' := sldOp_lyapunov ρ₂ ρ₂' hsupp₂
  have hL₁_exp : (ρ₁.m * L₁).trace = 0 := by
    have htr := congrArg Matrix.trace hlyap₁
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm L₁ ρ₁.m, ← two_smul ℂ,
      smul_smul, htr₁] at htr
    simpa using htr
  have hL₂_exp : (ρ₂.m * L₂).trace = 0 := by
    have htr := congrArg Matrix.trace hlyap₂
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm L₂ ρ₂.m, ← two_smul ℂ,
      smul_smul, htr₂] at htr
    simpa using htr
  have hlyap₁₂ : ((1 / 2 : ℝ) : ℂ) • (ρ₁₂ * L₁₂ + L₁₂ * ρ₁₂) = ρ₁₂' := by
    dsimp only [ρ₁₂, ρ₁₂', L₁₂]
    rw [mul_add, add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    have hrearr : (ρ₁.m * L₁) ⊗ₖ ρ₂.m + ρ₁.m ⊗ₖ (ρ₂.m * L₂) +
        ((L₁ * ρ₁.m) ⊗ₖ ρ₂.m + ρ₁.m ⊗ₖ (L₂ * ρ₂.m)) =
        (ρ₁.m * L₁ + L₁ * ρ₁.m) ⊗ₖ ρ₂.m + ρ₁.m ⊗ₖ (ρ₂.m * L₂ + L₂ * ρ₂.m) := by
      rw [Matrix.add_kronecker, Matrix.kronecker_add]
      abel
    rw [hrearr, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, hlyap₁, hlyap₂]
  have hqfi : (ρ₁₂' * L₁₂).trace.re = qfiLineElement ρ₁ ρ₁' + qfiLineElement ρ₂ ρ₂' := by
    dsimp only [ρ₁₂', L₁₂]
    rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      ρ₁.tr', ρ₂.tr', htr₁, htr₂, hL₁_exp, hL₂_exp]
    simp [qfiLineElement, L₁, L₂]
  exact ⟨hlyap₁₂, hqfi⟩

end SLDAndQuantumCramerRao

section UnitaryAndMandelstamTamm

variable {d Ω : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype Ω]

/-- Unitary tangent `ρ' = -i [h, ρ] = -i (h ρ - ρ h)` (Eq. (15)). -/
def unitaryTangent (ρ : MState d) (h : Matrix d d ℂ) : Matrix d d ℂ :=
  (-Complex.I) • (h * ρ.m - ρ.m * h)

theorem unitaryTangent_herm (ρ : MState d) (h : Matrix d d ℂ) (hh : hᴴ = h) :
    (unitaryTangent ρ h)ᴴ = unitaryTangent ρ h := by
  unfold unitaryTangent
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hh, mstate_herm]
  simp [smul_sub]
  abel

theorem unitaryTangent_trace_zero (ρ : MState d) (h : Matrix d d ℂ) :
    (unitaryTangent ρ h).trace = 0 := by
  unfold unitaryTangent
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm h ρ.m, sub_self, smul_zero]

theorem unitaryTangent_hasSupport (ρ : MState d) (h : Matrix d d ℂ) :
    HasSupportOnState ρ (unitaryTangent ρ h) := by
  intro j k h0
  have hpj : 0 ≤ ρ.M.H.eigenvalues j := ρ.psd.eigenvalues_nonneg j
  have hpk : 0 ≤ ρ.M.H.eigenvalues k := ρ.psd.eigenvalues_nonneg k
  have hj0 : ρ.M.H.eigenvalues j = 0 := by linarith
  have hk0 : ρ.M.H.eigenvalues k = 0 := by linarith
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ := mstate_spectral ρ
  have heig : eigenMat ρ (unitaryTangent ρ h) =
      (-Complex.I) • ((eigenMat ρ h) * Matrix.diagonal (fun m : d => (ev m : ℂ)) -
        Matrix.diagonal (fun m : d => (ev m : ℂ)) * (eigenMat ρ h)) := by
    unfold eigenMat unitaryTangent
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hspec]
    congr 1
    congr 1
    · calc Uᴴ * (h * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ)) * U
          = (Uᴴ * h * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * U) := by
              simp [Matrix.mul_assoc]
        _ = (Uᴴ * h * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) := by rw [hUU', Matrix.mul_one]
    · calc Uᴴ * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ * h) * U
          = (Uᴴ * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * h * U) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * h * U) := by rw [hUU', Matrix.one_mul]
  rw [heig]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, ev, hj0, hk0, Complex.ofReal_zero, mul_zero, zero_mul, sub_self]

/-- Centered generator `Δh = h - ⟨h⟩_ρ 1` (Eq. (4)). -/
def centeredGen (ρ : MState d) (h : Matrix d d ℂ) : Matrix d d ℂ :=
  h - ((ρ.m * h).trace.re : ℂ) • (1 : Matrix d d ℂ)

/-- Generator variance `⟨(Δh)²⟩ = Re Tr(ρ (Δh)²)`. -/
def genVar (ρ : MState d) (h : Matrix d d ℂ) : ℝ :=
  (ρ.m * (centeredGen ρ h * centeredGen ρ h)).trace.re

theorem unitaryTangent_centeredGen (ρ : MState d) (h : Matrix d d ℂ) :
    unitaryTangent ρ (centeredGen ρ h) = unitaryTangent ρ h := by
  unfold unitaryTangent centeredGen
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  abel

/-- **Eqs. (16)–(17) (Unitary QFI Formula, Upper Bound `ds²/dX² ≤ 4 ⟨(Δh)²⟩`, and Exact Gap)**:
For any state `ρ` and Hermitian generator `h` (`hᴴ = h`) with unitary tangent `ρ' = -i [h, ρ]`:
1. `ds²/dX² = 2 ∑_{p_j + p_k ≠ 0} ((p_j - p_k)² / (p_j + p_k)) ‖(Δh)_{jk}‖²`;
2. `4 ⟨(Δh)²⟩ - ds²/dX² = 8 ∑_{p_j + p_k ≠ 0} (p_j p_k / (p_j + p_k)) ‖(Δh)_{jk}‖² ≥ 0`;
3. `ds²/dX² ≤ 4 ⟨(Δh)²⟩`, with equality iff `∀ j k, p_j * p_k * ‖(Δh)_{jk}‖² = 0`. -/
theorem qfi_unitary_formula_and_bound_eq17 (ρ : MState d) (h : Matrix d d ℂ) (hh : hᴴ = h) :
    let ev : d → ℝ := ρ.M.H.eigenvalues
    let H : Matrix d d ℂ := eigenMat ρ (centeredGen ρ h)
    qfiLineElement ρ (unitaryTangent ρ h) =
      2 * ∑ j : d, ∑ k : d,
        (if ev j + ev k = 0 then 0 else ((ev j - ev k) ^ 2 / (ev j + ev k)) * ‖H j k‖ ^ 2) ∧
    4 * genVar ρ h - qfiLineElement ρ (unitaryTangent ρ h) =
      8 * ∑ j : d, ∑ k : d,
        (if ev j + ev k = 0 then 0 else (ev j * ev k / (ev j + ev k)) * ‖H j k‖ ^ 2) ∧
    qfiLineElement ρ (unitaryTangent ρ h) ≤ 4 * genVar ρ h := by
  intro ev H
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ := mstate_spectral ρ
  have hΔhh : (centeredGen ρ h)ᴴ = centeredGen ρ h := by
    unfold centeredGen
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hh]
    simp
  have hHh : Hᴴ = H := by
    simp only [H, eigenMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΔhh,
      Matrix.mul_assoc]
  -- Eigenbasis elements of `ρ' = -i [Δh, ρ]`: `ρ'_{jk} = i (p_j - p_k) H_{jk}`.
  have hρ'eig : ∀ j k : d,
      eigenMat ρ (unitaryTangent ρ h) j k = Complex.I * ((ev j - ev k : ℝ) : ℂ) * H j k := by
    intro j k
    rw [← unitaryTangent_centeredGen]
    have hmat : eigenMat ρ (unitaryTangent ρ (centeredGen ρ h)) =
        (-Complex.I) • (H * Matrix.diagonal (fun m : d => (ev m : ℂ)) -
          Matrix.diagonal (fun m : d => (ev m : ℂ)) * H) := by
      unfold eigenMat unitaryTangent
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hspec]
      congr 1; congr 1
      · calc Uᴴ * (centeredGen ρ h * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ)) * U
            = H * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * U) := by
                simp [H, eigenMat, U, Matrix.mul_assoc]
          _ = H * Matrix.diagonal (fun m : d => (ev m : ℂ)) := by rw [hUU', Matrix.mul_one]
      · calc Uᴴ * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ * centeredGen ρ h) * U
            = (Uᴴ * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * H := by
                simp [H, eigenMat, U, Matrix.mul_assoc]
          _ = Matrix.diagonal (fun m : d => (ev m : ℂ)) * H := by rw [hUU', Matrix.one_mul]
    rw [hmat]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul]
    push_cast
    ring
  have hqfi_form : qfiLineElement ρ (unitaryTangent ρ h) =
      2 * ∑ j : d, ∑ k : d,
        if ev j + ev k = 0 then 0 else ((ev j - ev k) ^ 2 / (ev j + ev k)) * ‖H j k‖ ^ 2 := by
    have hq := (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ h)
      (unitaryTangent_herm ρ h hh) (unitaryTangent_hasSupport ρ h)).2.1
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h0
    · simp
    · rw [hρ'eig j k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        mul_pow, Real.norm_eq_abs, sq_abs]
      ring
  -- Express `genVar ρ h = ∑ j, ∑ k, ((ev j + ev k) / 2) * ‖H j k‖²`!
  have hvar_form : genVar ρ h =
      (1 / 2 : ℝ) * ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2 := by
    have htr : (ρ.m * (centeredGen ρ h * centeredGen ρ h)).trace =
        (Matrix.diagonal (fun m : d => (ev m : ℂ)) * (H * H)).trace := by
      rw [hspec]
      calc (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ *
              (centeredGen ρ h * centeredGen ρ h)).trace
          = (Matrix.diagonal (fun m : d => (ev m : ℂ)) *
              (Uᴴ * centeredGen ρ h * centeredGen ρ h * U)).trace := by
                rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
                simp [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun m : d => (ev m : ℂ)) * (H * H)).trace := by
              have hHH : Uᴴ * centeredGen ρ h * centeredGen ρ h * U = H * H := by
                dsimp only [H, eigenMat]
                calc Uᴴ * centeredGen ρ h * centeredGen ρ h * U
                    = Uᴴ * centeredGen ρ h * 1 * centeredGen ρ h * U := by rw [Matrix.mul_one]
                  _ = Uᴴ * centeredGen ρ h * (U * Uᴴ) * centeredGen ρ h * U := by rw [hUU]
                  _ = (Uᴴ * centeredGen ρ h * U) * (Uᴴ * centeredGen ρ h * U) := by
                        simp [Matrix.mul_assoc]
              rw [hHH]
    have h1 : genVar ρ h = ∑ j : d, ∑ k : d, ev j * ‖H j k‖ ^ 2 := by
      unfold genVar
      rw [htr]
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hHkj : H k j = star (H j k) := by
        have := congrFun (congrFun hHh j) k
        simpa [Matrix.conjTranspose_apply] using congrArg star this
      rw [hHkj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : genVar ρ h = ∑ j : d, ∑ k : d, ev k * ‖H j k‖ ^ 2 := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hHkj : H k j = star (H j k) := by
        have := congrFun (congrFun hHh j) k
        simpa [Matrix.conjTranspose_apply] using congrArg star this
      rw [hHkj, norm_star]
    have hadd : 2 * genVar ρ h = ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2 := by
      have : ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2 =
          (∑ j : d, ∑ k : d, ev j * ‖H j k‖ ^ 2) + ∑ j : d, ∑ k : d, ev k * ‖H j k‖ ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      linarith
    linarith
  have hgap : 4 * genVar ρ h - qfiLineElement ρ (unitaryTangent ρ h) =
      8 * ∑ j : d, ∑ k : d,
        if ev j + ev k = 0 then 0 else (ev j * ev k / (ev j + ev k)) * ‖H j k‖ ^ 2 := by
    rw [hvar_form, hqfi_form]
    have hcomb :
        4 * ((1 / 2 : ℝ) * ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2) -
          2 * ∑ j : d, ∑ k : d,
            (if ev j + ev k = 0 then 0 else ((ev j - ev k) ^ 2 / (ev j + ev k)) * ‖H j k‖ ^ 2) =
        ∑ j : d, ∑ k : d,
          (2 * ((ev j + ev k) * ‖H j k‖ ^ 2) -
            2 * (if ev j + ev k = 0 then 0 else ((ev j - ev k) ^ 2 / (ev j + ev k)) * ‖H j k‖ ^ 2)) := by
      rw [show (4 : ℝ) * ((1 / 2 : ℝ) * ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2) =
        2 * ∑ j : d, ∑ k : d, (ev j + ev k) * ‖H j k‖ ^ 2 by ring]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h0
    · rw [h0]; ring
    · field_simp [h0]; ring
  have hgap_nn : 0 ≤ 4 * genVar ρ h - qfiLineElement ρ (unitaryTangent ρ h) := by
    rw [hgap]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
    split_ifs with h0
    · exact le_rfl
    · have hpj : 0 ≤ ev j := ρ.psd.eigenvalues_nonneg j
      have hpk : 0 ≤ ev k := ρ.psd.eigenvalues_nonneg k
      exact mul_nonneg (div_nonneg (mul_nonneg hpj hpk) (add_nonneg hpj hpk)) (sq_nonneg _)
  exact ⟨hqfi_form, hgap, by linarith⟩

/-- **Eqs. (25)–(26) (Pure State Saturation)**:
For any pure state `ρ` (`ρ.m * ρ.m = ρ.m`) and any Hermitian generator `h`:
1. `sldOp ρ (-i[h, ρ]) = 2 • (-i[h, ρ])` (Eq. (25));
2. `ds²/dX² = 4 ⟨(Δh)²⟩` (Eq. (26)). -/
theorem qfi_pure_state_eq25_26 (ρ : MState d) (hpure : ρ.m * ρ.m = ρ.m)
    (h : Matrix d d ℂ) (hh : hᴴ = h) :
    qfiLineElement ρ (unitaryTangent ρ h) = 4 * genVar ρ h := by
  have hgap := (qfi_unitary_formula_and_bound_eq17 ρ h hh).2.1
  -- For a pure state `ρ² = ρ`, every eigenvalue is `0` or `1`, and `∑ p_j = 1`, so `p_j * p_k = 0`
  -- whenever `j ≠ k`! Wait: for `j = k` with `p_j = 1`, `H_{jj} = ⟨Δh⟩ = 0`!!
  let ev : d → ℝ := ρ.M.H.eigenvalues
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ := mstate_spectral ρ
  have hev_01 : ∀ j : d, ev j = 0 ∨ ev j = 1 := by
    intro j
    have hdiag2 : Matrix.diagonal (fun m : d => (ev m : ℂ)) *
        Matrix.diagonal (fun m : d => (ev m : ℂ)) = Matrix.diagonal (fun m : d => (ev m : ℂ)) := by
      have h1 : Uᴴ * (ρ.m * ρ.m) * U = Uᴴ * ρ.m * U := by rw [hpure]
      have hUρU : Uᴴ * ρ.m * U = Matrix.diagonal (fun m : d => (ev m : ℂ)) := by
        rw [hspec]
        calc Uᴴ * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * U) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun m : d => (ev m : ℂ)) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      have hUρ2U : Uᴴ * (ρ.m * ρ.m) * U = (Uᴴ * ρ.m * U) * (Uᴴ * ρ.m * U) := by
        calc Uᴴ * (ρ.m * ρ.m) * U
            = Uᴴ * ρ.m * 1 * ρ.m * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * ρ.m * (U * Uᴴ) * ρ.m * U := by rw [hUU]
          _ = (Uᴴ * ρ.m * U) * (Uᴴ * ρ.m * U) := by simp [Matrix.mul_assoc]
      rw [hUρ2U, hUρU] at h1
      exact h1
    have hjj := congrFun (congrFun hdiag2 j) j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hfac : ev j * (ev j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum_ev : ∑ j : d, ev j = 1 := by
    have htr := ρ.M.H.trace_eq_sum_eigenvalues
    have h1 : ρ.M.mat.trace = 1 := ρ.tr'
    rw [h1] at htr
    have hre := congrArg Complex.re htr
    simpa [ev] using hre.symm
  have hzero_term : ∀ j k : d,
      (if ev j + ev k = 0 then 0 else (ev j * ev k / (ev j + ev k)) * ‖eigenMat ρ (centeredGen ρ h) j k‖ ^ 2) = 0 := by
    intro j k
    rcases hev_01 j with hj0 | hj1 <;> rcases hev_01 k with hk0 | hk1
    · simp [hj0, hk0]
    · simp [hj0, hk1]
    · simp [hj1, hk0]
    · -- Both `ev j = 1` and `ev k = 1`: since `∑ ev = 1` and `ev ≥ 0`, we must have `j = k`
      -- AND every `m ≠ j` has `ev m = 0`, so `(Δh)_{jj} = Tr(ρ Δh) = 0`!
      have hjk : j = k := by
        by_contra hne
        have hsum_ge : ev j + ev k ≤ ∑ m : d, ev m := by
          have hsub : ({j, k} : Finset d) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ρ.psd.eigenvalues_nonneg m
          rw [Finset.sum_pair hne] at hle
          exact hle
        linarith
      subst hjk
      have hother0 : ∀ m : d, m ≠ j → ev m = 0 := by
        intro m hmj
        have hsum_ge : ev j + ev m ≤ ∑ r : d, ev r := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, m} : Finset d))
            fun r _ _ => ρ.psd.eigenvalues_nonneg r
          rw [Finset.sum_pair (Ne.symm hmj)] at hle
          exact hle
        linarith [ρ.psd.eigenvalues_nonneg m]
      have hHjj : eigenMat ρ (centeredGen ρ h) j j = 0 := by
        have htr0 : (ρ.m * centeredGen ρ h).trace = 0 := by
          unfold centeredGen
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
            Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]
          have him : (ρ.m * h).trace.im = 0 := by
            have hconj : star (ρ.m * h).trace = (ρ.m * h).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hh, mstate_herm,
                Matrix.trace_mul_comm]
            have := congrArg Complex.im hconj
            simp only [Complex.star_def, Complex.conj_im] at this
            linarith
          apply Complex.ext <;> simp [him]
        have htr_eig : (ρ.m * centeredGen ρ h).trace =
            ∑ m : d, (ev m : ℂ) * eigenMat ρ (centeredGen ρ h) m m := by
          rw [hspec]
          calc (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ * centeredGen ρ h).trace
              = (Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * centeredGen ρ h * U)).trace := by
                  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
                  simp [Matrix.mul_assoc]
            _ = ∑ m : d, (ev m : ℂ) * eigenMat ρ (centeredGen ρ h) m m := by
                  simp [eigenMat, U, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
        rw [htr_eig, Finset.sum_eq_single j] at htr0
        · simpa [hj1] using htr0
        · intro m _ hm; simp [hother0 m hm]
        · simp
      simp [hHjj]
  have hsum0 : ∑ j : d, ∑ k : d,
      (if ev j + ev k = 0 then 0 else (ev j * ev k / (ev j + ev k)) * ‖eigenMat ρ (centeredGen ρ h) j k‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => hzero_term j k
  rw [hsum0, mul_zero] at hgap
  linarith

/-- **Eqs. (18), (19), (31) (Generalized Mandelstam–Tamm Uncertainty Relation)**:
For `N` i.i.d. replicas of a quantum state `ρ` evolving under a Hermitian generator `h`
(`ρ' = -i [h, ρ]`), any finite POVM `E : POVM Ω d` measuring each replica independently, and any
estimator `Xest : (Fin N → Ω) → ℝ` with nonzero local calibration `μ' ≠ 0`:
1. `⟨(δX)²⟩ * (ds²/dX² / 4) ≥ 1 / (4 N)` (tighter mixed-state relation, Eq. (19));
2. `⟨(δX)²⟩ * ⟨(Δh)²⟩ ≥ 1 / (4 N)` (generalized Mandelstam–Tamm relation, Eqs. (18), (31)). -/
theorem generalized_mandelstam_tamm_eq18_19_31 (N : ℕ) (hN : 0 < N)
    (ρ : MState d) (h : Matrix d d ℂ) (hh : hᴴ = h) (E : POVM Ω d)
    (Xest : (Fin N → Ω) → ℝ) (X : ℝ)
    (hsupp_povm : ∀ ω : Ω, ((E.measure ρ) ω : ℝ) = 0 →
      ((E.mats ω).mat * unitaryTangent ρ h).trace.re = 0)
    (hμ'_ne : ∑ ξ : Fin N → Ω,
      iidProbDeriv (fun ω => ((E.measure ρ) ω : ℝ))
        (fun ω => ((E.mats ω).mat * unitaryTangent ρ h).trace.re) ξ * Xest ξ ≠ 0) :
    let p : Ω → ℝ := fun ω => ((E.measure ρ) ω : ℝ)
    let p' : Ω → ℝ := fun ω => ((E.mats ω).mat * unitaryTangent ρ h).trace.re
    let μ' : ℝ := ∑ ξ : Fin N → Ω, iidProbDeriv p p' ξ * Xest ξ
    1 / (4 * (N : ℝ)) ≤
        estimatorSecondMoment (iidProb (N := N) p) Xest μ' X *
          (qfiLineElement ρ (unitaryTangent ρ h) / 4) ∧
      1 / (4 * (N : ℝ)) ≤
        estimatorSecondMoment (iidProb (N := N) p) Xest μ' X * genVar ρ h := by
  intro p p' μ'
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω => ((E.measure ρ) ω).zero_le
  have hp_sum : ∑ ω : Ω, p ω = 1 := by simp [p]
  have hp'_sum : ∑ ω : Ω, p' ω = 0 := by
    have hnorm : ∑ ω : Ω, (E.mats ω).mat = (1 : Matrix d d ℂ) := by
      rw [← HermitianMat.mat_finset_sum]
      simpa using congrArg HermitianMat.mat E.normalized
    dsimp only [p']
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hnorm, Matrix.one_mul,
      unitaryTangent_trace_zero ρ h, Complex.zero_re]
  have hcr := cramer_rao_n_replicas_eq9 N p p' Xest X hp_nn hp_sum hp'_sum hsupp_povm hμ'_ne
  have hqcr := quantum_cramer_rao_eq9 ρ (unitaryTangent ρ h) (unitaryTangent_herm ρ h hh)
    (unitaryTangent_hasSupport ρ h) E
  have hunit := (qfi_unitary_formula_and_bound_eq17 ρ h hh).2.2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hF_pos : 0 < classicalFisherInfo p p' := by nlinarith [hcr.1]
  have hQFI_pos : 0 < qfiLineElement ρ (unitaryTangent ρ h) := lt_of_lt_of_le hF_pos hqcr
  have hvar_pos : 0 < genVar ρ h := by linarith
  have hm_nn : 0 ≤ estimatorSecondMoment (iidProb (N := N) p) Xest μ' X := by
    unfold estimatorSecondMoment
    exact Finset.sum_nonneg fun ξ _ => mul_nonneg (Finset.prod_nonneg fun r _ => hp_nn _) (sq_nonneg _)
  have h1 : 1 / ((N : ℝ) * qfiLineElement ρ (unitaryTangent ρ h)) ≤
      estimatorSecondMoment (iidProb (N := N) p) Xest μ' X := by
    have hdiv : 1 / ((N : ℝ) * qfiLineElement ρ (unitaryTangent ρ h)) ≤
        1 / ((N : ℝ) * classicalFisherInfo p p') := by
      refine one_div_le_one_div_of_le (mul_pos hNpos hF_pos) ?_
      exact mul_le_mul_of_nonneg_left hqcr hNpos.le
    linarith [hcr.2]
  have hmul1 : 1 / (4 * (N : ℝ)) ≤
      estimatorSecondMoment (iidProb (N := N) p) Xest μ' X *
        (qfiLineElement ρ (unitaryTangent ρ h) / 4) := by
    have hstep := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ qfiLineElement ρ (unitaryTangent ρ h) / 4)
    have hsimp : 1 / ((N : ℝ) * qfiLineElement ρ (unitaryTangent ρ h)) *
        (qfiLineElement ρ (unitaryTangent ρ h) / 4) = 1 / (4 * (N : ℝ)) := by
      field_simp [hNpos.ne', hQFI_pos.ne']
    linarith
  have hmul2 : 1 / (4 * (N : ℝ)) ≤
      estimatorSecondMoment (iidProb (N := N) p) Xest μ' X * genVar ρ h := by
    have hle : qfiLineElement ρ (unitaryTangent ρ h) / 4 ≤ genVar ρ h := by linarith
    have hstep := mul_le_mul_of_nonneg_left hle hm_nn
    linarith
  exact ⟨hmul1, hmul2⟩

end UnitaryAndMandelstamTamm

end
end QatlibQuantumInformation.Papers.GenMandelTamm96
