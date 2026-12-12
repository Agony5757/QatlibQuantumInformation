module

public import QatlibQuantumInformation.Papers.NetIncompat25.NetworkIncompatibility

namespace NetIncompat25Consumer

open QatlibQuantumInformation.Papers.NetIncompat25

-- Busch's criterion and equatorial compatibility (Appendix A, Eq. 9).
example (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurable (equatorialXZPair η t hη0 hη1) ↔
      η * (|Real.cos t| + |Real.sin t|) ≤ 1 :=
  equatorialXZ_compatible_iff η t hη0 hη1

-- Theorem 1 (linear n-local single-incompatible violation) and Theorem 2 (Pauli XZ no-violation).
example {P₁ P₂ : ℝ} (hP₂ : 0 < P₂) (hP₂₁ : P₂ ≤ P₁) (hP₁ : P₁ ≤ 1)
    (hcrit : Real.sqrt P₁ + Real.sqrt P₂ < (P₁ + P₂) * Real.sqrt (P₁ + P₂)) :
    let r := linearOptAngle P₁ P₂
    let low := (Real.cos r + Real.sin r) / (P₁ + P₂)
    0 < low ∧ low < 1 ∧
    ∀ η₁ : ℝ, low < η₁ → η₁ ≤ 1 →
      ∃ (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1),
        ¬ JointlyMeasurable (equatorialXZPair η₁ r hη₁0 hη₁1) ∧
        ∃ (η₂ : ℝ) (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ ≤ 1),
          JointlyMeasurable (equatorialXZPair η₂ r hη₂0 hη₂1) ∧
          1 < noisyLinearBound η₁ η₂ P₁ P₂ :=
  theorem1_linear_single_incompatible hP₂ hP₂₁ hP₁ hcrit

example (n : ℕ) (E : Fin n → Fin 3 → ℝ) (hE : ∀ i j, |E i j| ≤ 1) :
    let I_n := (1 / 4 : ℝ) * ∏ i : Fin n, E i 2
    let J_n := (1 / 4 : ℝ) * ∏ i : Fin n, E i 0
    Real.sqrt |I_n| + Real.sqrt |J_n| =
      (Real.sqrt (∏ i : Fin n, |E i 0|) + Real.sqrt (∏ i : Fin n, |E i 2|)) / 2 ∧
    Real.sqrt |I_n| + Real.sqrt |J_n| ≤ 1 :=
  theorem2_linear_pauli_xz_no_violation n E hE

-- Theorem 4 (star single-incompatible violation), Appendix F erratum, and Theorem 5.
example {n : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin 3 → ℝ) (hE : ∀ i j, |E i j| ≤ 1) :
    (1 / (2 : ℝ) ^ (n - 2)) *
      ∑ h ∈ evenParityTuples n,
        ((1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)|) ^ ((1 : ℝ) / n) ≤ 1 :=
  theorem5_star_pauli_xy_no_violation hn E hE

-- Theorem 3 (n ≥ 3 non-n-local all-compatible & n = 2 bilocal HV), Theorem 6, and Theorem 7.
example {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Bool → (Fin (n - 1) → Bool) → Bool → ℝ,
      (∀ x mid y, 0 ≤ P x mid y) ∧
      (∑ x : Bool, ∑ mid : Fin (n - 1) → Bool, ∑ y : Bool, P x mid y = 1) ∧
      ¬ IsLinearChainNLocal (n := n) (by omega) (fun _ => Bool) P :=
  theorem3_chain_all_ge3_nonlocal_compatible hn

example {n : ℕ} {dC dE : Fin n → Type*} {aC : Type*} {X A : Fin n → Type*}
    [∀ k, Fintype (dC k)] [∀ k, DecidableEq (dC k)]
    [∀ k, Fintype (dE k)] [∀ k, DecidableEq (dE k)]
    [Fintype aC] [DecidableEq aC] [Nonempty aC]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Nonempty (A k)]
    (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : POVM (∀ k, dC k) aC)
    (M_e : ∀ k : Fin n, X k → POVM (dE k) (A k))
    (j : Fin n) (hcomp_j : JointlyMeasurable (M_e j)) :
    HasLocalSourceDecomp j (fun a x y =>
      starBornProb ρ (M_c.effect a).mat (fun k => ((M_e k (x k)).effect (y k)).mat)) :=
  theorem7_single_compatible_not_full_network_nonlocal ρ M_c M_e j hcomp_j

end NetIncompat25Consumer
