module

public import QatlibQuantumInformation.Papers.NumPhaseSpin23.NumPhaseSpinUncertainty

open QatlibQuantumInformation.Papers.GenMandelTamm96
open QatlibQuantumInformation.Papers.QFIVariance22
open QatlibQuantumInformation.Papers.NumPhaseSpin23
open scoped Matrix

namespace NumPhaseSpin23Consumer

/-- Consumer check: Eq. (20), Eq. (23), Eq. (24) and Eq. (12) for an angular-momentum triple. -/
example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (J : AngMomTriple d)
    {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * commExp ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B ∧
      (1 / 4 : ℝ) * mean ρ J.Jy ^ 2 ≤ genVar ρ J.Jz * genVar ρ J.Jx ∧
      (1 / 4 : ℝ) * (mean ρ J.Jx ^ 2 + mean ρ J.Jy ^ 2) ≤
        genVar ρ J.Jz * (genVar ρ J.Jx + genVar ρ J.Jy) ∧
      (genVar ρ J.Jz + 1 / 4) * (genVar ρ J.Jx + genVar ρ J.Jy) ≥
        (1 / 4 : ℝ) * (secondMoment ρ J.Jx + secondMoment ρ J.Jy) :=
  ⟨heisenberg_robertson_eq20 ρ hA hB, (heisenberg_angular_eq23 ρ J).1, heisenberg_angular_sum_eq24 ρ J,
    number_phase_eq12 ρ J⟩

/-- Consumer check: Eq. (21) chain, Eqs. (35)–(36), Eq. (40) and Eqs. (52)–(53). -/
example {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι] (ρ : MState d)
    (D : Deco d ι ρ) (J : AngMomTriple d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    {Iz Ixy M g x y c α β : ℝ}
    (hIz : ∑ k, D.prob k * genVar (D.state k) J.Jz ≤ Iz)
    (hIxy : ∑ k, D.prob k * (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy) ≤ Ixy)
    (hM : 0 ≤ M)
    (hmax : ∀ k, secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy ≤ M)
    (hvB : 0 < genVar ρ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : c ^ 2 ≤ x ^ 2 * y ^ 2) :
    (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B) ≤
        genVar ρ A * genVar ρ B ∧
      (Iz + 1 / 4) * Ixy * (4 * M) ≥
        (∑ k, D.prob k * (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy)) ^ 2 ∧
      Real.sqrt M * (∑ k, D.prob k * Real.sqrt (secondMoment (D.state k) J.Jx +
        secondMoment (D.state k) J.Jy)) ≥
        ∑ k, D.prob k * (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy) ∧
      genVar ρ A - covSym ρ A B ^ 2 / genVar ρ B ≤ genVar ρ (A + ((g : ℝ) : ℂ) • B) ∧
      genVar ρ (A + ((g : ℝ) : ℂ) • B) = genVar ρ A + 2 * g * covSym ρ A B + g ^ 2 * genVar ρ B ∧
      2 * c * Real.sqrt (α * β) ≤ α * x ^ 2 + β * y ^ 2 :=
  ⟨(heisenberg_ensemble_eq21 ρ D hA hB).1, steering_chain_eq35 ρ D J hIz hIxy hM hmax,
    sqrt_sum_lower_bound_eq36 D.prob _ D.prob_nonneg
      (fun _k => add_nonneg (secondMoment_nonneg _ J.hx) (secondMoment_nonneg _ J.hy)) hmax,
    variance_optimal_gain ρ hA hB hvB, genVar_add_smul_real ρ hA hB g,
    linearize_eq52_eq53 hx hy hc hα hβ hp⟩

/-- Consumer check: Eq. (54) and the spin-`1/2` saturation example. -/
example {vz W L α β : ℝ} (hvz : 0 ≤ vz + 1 / 4) (hW : 0 ≤ W) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h : L ≤ 4 * (vz + 1 / 4) * W) :
    Real.sqrt (α * β) * Real.sqrt L ≤ α * (vz + 1 / 4) + β * W ∧
      (genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jz + 1 / 4) *
          (genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jx +
            genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jy) =
        (1 / 4 : ℝ) * (secondMoment (blochState 1 0 0 (by norm_num)) spinHalf.Jx +
          secondMoment (blochState 1 0 0 (by norm_num)) spinHalf.Jy) :=
  ⟨linearized_eq54 hvz hW hL hα hβ h, polarized_saturates_eq12⟩

end NumPhaseSpin23Consumer
