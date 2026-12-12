module

public import QatlibQuantumInformation.Papers.HighOrderEUR07.HighOrderEUR

@[expose] public section

open QatlibQuantumInformation.Papers.HighOrderEUR07
open QatlibQuantumInformation.Concepts.ShannonEntropy

section ConsumerCheck

example {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y)
    {ε ε' r : ℝ} (hε' : 0 < ε')
    (hM : 0 < supportCard (marginalRight p))
    (hXY : HasSmoothMinEntropyGE (fun xy : X × Y => p xy.1 xy.2) ε r) :
    HasCondSmoothMinEntropyGE p (ε + ε')
      (r - Real.logb 2 (supportCard (marginalRight p) : ℝ) - Real.logb 2 (1 / ε')) :=
  lemma2_1_chain_rule hp hε' hM hXY

example {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.exp (-1))
    (hy_lt : x * Real.logb 2 (1 / x) < 1 / 4) :
    (x * Real.logb 2 (1 / x)) / (4 * Real.logb 2 (1 / (x * Real.logb 2 (1 / x)))) < x :=
  lemmaA1_inverse_bound hx0 hx1 hy_lt

example {Z : Type*} [Fintype Z] {n : ℕ}
    (hZ : 2 ≤ Fintype.card Z)
    {P : (Fin n → Z) → ℝ} (hP : IsProb P)
    {h lam : ℝ} (hh : 0 ≤ h) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hent : ∀ (i : Fin n) (u : Fin i.1 → Z), 0 < prefixProb P i.isLt.le u →
      h ≤ shannonEntropyBit (stepCondProb P i u)) :
    HasSmoothMinEntropyGE P
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 ((Fintype.card Z : ℝ) / lam)) ^ 2)))
      ((h - 2 * lam) * (n : ℝ)) :=
  theorem3_1_sequential_smooth_min_entropy hZ hP hh hlam0 hlam1 hent

example {n : ℕ}
    {condP : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ}
    (hcondP_nn : ∀ θ x, 0 ≤ condP θ x)
    (hcondP_sum : ∀ θ, ∑ x, condP θ x = 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hseq : ∀ (i : Fin n) (u : Fin i.1 → Fin 2 × Fin 2),
      0 < prefixProb (fun z : Fin n → Fin 2 × Fin 2 =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      (1 / 2 : ℝ) + 1 ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → Fin 2 × Fin 2 =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u)) :
    HasCondSmoothMinEntropyGE (randomBasisJoint condP)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2)))
      (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) :=
  corollary3_4_bb84_eur hcondP_nn hcondP_sum hlam0 hlam1 hseq

example {X₀ X₁ Z : Type*} [Fintype X₀] [Fintype X₁] [Fintype Z]
    {p : (X₀ × X₁) → Z → ℝ}
    (hp_nn : ∀ x z, 0 ≤ p x z)
    (hp_sum : ∑ x, ∑ z, p x z = 1)
    {ε ε' α : ℝ} (hε' : 0 < ε')
    (hH : HasCondSmoothMinEntropyGE p ε α) :
    ∃ (pExt : (X₀ × X₁) → Z → Fin 2 → ℝ),
      (∀ x z c, 0 ≤ pExt x z c) ∧
      (∀ x z, pExt x z 0 + pExt x z 1 = p x z) ∧
      HasCondSmoothMinEntropyGE
        (fun (y : X₀ ⊕ X₁) (zc : Z × Fin 2) =>
          match y, zc.2 with
          | Sum.inr x₁, 0 => ∑ x₀ : X₀, pExt (x₀, x₁) zc.1 0
          | Sum.inl x₀, 1 => ∑ x₁ : X₁, pExt (x₀, x₁) zc.1 1
          | _, _ => 0)
        (ε + ε') (α / 2 - 1 - Real.logb 2 (1 / ε')) :=
  corollary4_3_cond_min_entropy_splitting hp_nn hp_sum hε' hH

end ConsumerCheck
