module

public import QatlibQuantumInformation.Papers.GeoOptUR26.GeometricOptUR

open scoped Matrix
open QatlibQuantumInformation.Papers.GeoOptUR26

namespace GeoOptUR26Consumer

/-- Consumer check: Support-function spectral identity (Eq. 10), box constraints (Eq. 13),
and cutting-plane containment (Eq. 16). -/
example {d m : ℕ} (hd : 0 < d) {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (u g : Fin m → ℝ)
    {α : Fin m → ℝ} (hα : α ∈ mibs A) (i : Fin m) :
    supportFunction (mibs A) u = lambdaMax hd (effObs_isHermitian hA u) ∧
    (lambdaMin hd (hA i) ≤ α i ∧ α i ≤ lambdaMax hd (hA i)) ∧
    realDot (-g) α ≤ lambdaMax hd (effObs_isHermitian hA (-g)) :=
  ⟨supportFunction_mibs_eq_lambdaMax_eq10 hd hA u,
   mibs_box_bounds_eq13 hd hA hα i,
   cutting_plane_contains_mibs_eq16 hd hA g hα⟩

/-- Consumer check: Variance-based UR reformulation (Eqs. 26–28) & effective POVM EURs
(Eqs. 17, S3, S12, S15). -/
example {d N : ℕ} (hN : 0 < N) {m : Fin N → ℕ} {α : ℝ} (hα1 : α ≠ 1)
    {E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ} (hE : ∀ i, IsPOVM (E i))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {hT hS : ℝ}
    (hhT : hT ≤ tsallisEntropy α (bornProb (effectivePOVM E) ρ))
    (harg : 0 < 1 + (1 - α) * hT)
    (hhS : hS ≤ shannonEntropy (bornProb (effectivePOVM E) ρ)) :
    IsPOVM (effectivePOVM E) ∧
    ((N : ℝ) ^ α) * hT - ((N : ℝ) - (N : ℝ) ^ α) / (1 - α) ≤
      ∑ i : Fin N, tsallisEntropy α (bornProb (E i) ρ) ∧
    Real.log (1 + (1 - α) * hT) / (1 - α) ≤ renyiEntropy α (bornProb (effectivePOVM E) ρ) ∧
    (N : ℝ) * hS - (N : ℝ) * Real.log (N : ℝ) ≤
      ∑ i : Fin N, shannonEntropy (bornProb (E i) ρ) :=
  ⟨effectivePOVM_isPOVM_eqS3 hN hE,
   tsallis_eur_from_effective_eqS12 hN hα1 hE hρ hhT,
   renyi_eur_from_tsallis_eqS15 hN hα1 hE hρ hhT harg,
   shannon_eur_from_effective_eq17 hN hE hρ hhS⟩

/-- Consumer check: Lemma 1 affine isomorphism between MIBS and QPS (Eqs. S33, S40, S42)
and tetrahedral coarse-grained POVM (Eq. S24). -/
example {d m : ℕ} (hd : 0 < d) {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (hκ : 0 < kappaConst hd hA)
    (F : (Fin m → ℝ) → ℝ) :
    IsPOVM (lemma1POVM hd hA) ∧
    lemma1Map hd hA '' mibs A = reducedQPS (lemma1POVM hd hA) ∧
    sInf (F '' mibs A) = sInf ((F ∘ lemma1Inv hd hA) '' reducedQPS (lemma1POVM hd hA)) :=
  ⟨lemma1_isPOVM_eqS33 hd hA hκ,
   lemma1_mibs_qps_image_eqS40 hd hA,
   lemma1_optimization_equiv_eqS42 hd hA hκ F⟩

end GeoOptUR26Consumer
