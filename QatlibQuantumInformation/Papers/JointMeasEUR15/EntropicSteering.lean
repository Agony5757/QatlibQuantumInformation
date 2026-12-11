module

public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Entropic steering inequality and QKD bound under joint measurability

This module formalizes the general finite-dimensional results of H. S. Karthik,
A. R. Usha Devi, and A. K. Rajagopal, *Joint measurability, steering and entropic
uncertainty* (arXiv:1410.1148v2; Phys. Rev. A 91, 012115, 2015):

* `entropic_steering_of_jointly_measurable` (Sec. III, Eq. (6)): whenever Bob's POVMs
  `B₁, B₂` are jointly measurable, the sum of conditional Shannon entropies
  `H₂(A₁ | B₁) + H₂(A₂ | B₂)` on any bipartite state `ρ` satisfies Alice's single-system
  entropic uncertainty bound `c`.
* `qkd_berta_bound_le` and `qkd_key_bound_nonpos_of_jointly_measurable` (Sec. III.B,
  Eqs. (12)–(15)): the Berta-style QKD secret-key-rate lower bound cannot be positive in
  the joint measurability regime.
* `eq3_trace_norm_weaker_witness` (erratum witness for Eq. (3) in arXiv:1410.1148v2):
  documents that replacing the operator norm by the trace norm in Krishna–Parthasarathy's
  overlap constant gives `-2` rather than `0` for the trivial two-dimensional identity POVM.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointMeasEUR15

open scoped BigOperators RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Concepts.ShannonEntropy

/-- General entropic steering inequality in the joint measurability regime (Sec. III,
Eq. (6) of arXiv:1410.1148v2). If Alice's POVMs `A₁, A₂` satisfy a single-system
entropic uncertainty bound `c ≤ H₂(A₁, σ) + H₂(A₂, σ)` for every state `σ` on `dA`, and
Bob's POVMs `B₁, B₂` are jointly measurable, then for every bipartite quantum state `ρ` on
`dA × dB`, `c ≤ H₂(A₁ | B₁) + H₂(A₂ | B₂)`. -/
theorem entropic_steering_of_jointly_measurable {dA dB X₁ X₂ Y₁ Y₂ : Type}
    [Fintype dA] [Fintype dB] [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB))
    (A₁ : POVM X₁ dA) (A₂ : POVM X₂ dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c : ℝ}
    (heur : ∀ σ : MState dA,
      c ≤ shannonEntropyBit (fun x => (A₁.measure σ x : ℝ)) +
          shannonEntropyBit (fun x => (A₂.measure σ x : ℝ)))
    (hjm : JointlyMeasurablePair B₁ B₂) :
    c ≤ condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
        condEntropyBit (bipartiteJointProb ρ A₂ B₂) := by
  rcases jointlyMeasurable_lhs_decomposition ρ A₁ A₂ B₁ B₂ hjm with
    ⟨Λ, _, w, σ, P₁, P₂, hw0, hw1, hfac₁, hfac₂⟩
  have h1 : ∑ l, w l * shannonEntropyBit (fun x => (A₁.measure (σ l) x : ℝ)) ≤
      condEntropyBit (bipartiteJointProb ρ A₁ B₁) :=
    condEntropyBit_ge_of_markov hw0 P₁.nonneg P₁.sum_one
      (fun l x => (A₁.measure (σ l) x).zero_le_coe)
      (fun l => (A₁.measure (σ l)).normalized)
      hfac₁
  have h2 : ∑ l, w l * shannonEntropyBit (fun x => (A₂.measure (σ l) x : ℝ)) ≤
      condEntropyBit (bipartiteJointProb ρ A₂ B₂) :=
    condEntropyBit_ge_of_markov hw0 P₂.nonneg P₂.sum_one
      (fun l x => (A₂.measure (σ l) x).zero_le_coe)
      (fun l => (A₂.measure (σ l)).normalized)
      hfac₂
  have havg : c ≤
      (∑ l, w l * shannonEntropyBit (fun x => (A₁.measure (σ l) x : ℝ))) +
      (∑ l, w l * shannonEntropyBit (fun x => (A₂.measure (σ l) x : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    calc
      c = ∑ l, w l * c := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ l, w l * (shannonEntropyBit (fun x => (A₁.measure (σ l) x : ℝ)) +
            shannonEntropyBit (fun x => (A₂.measure (σ l) x : ℝ))) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (heur (σ l)) (hw0 l)
      _ = ∑ l, (w l * shannonEntropyBit (fun x => (A₁.measure (σ l) x : ℝ)) +
            w l * shannonEntropyBit (fun x => (A₂.measure (σ l) x : ℝ))) :=
          Finset.sum_congr rfl fun l _ => mul_add _ _ _
  linarith

/-- Algebraic derivation of the Berta-style QKD secret-key-rate lower bound (Sec. III.B,
Eqs. (12)–(15) of arXiv:1410.1148v2): from the Devetak–Winter bound `K ≥ S(X|E) - S(X|B)`,
the tripartite uncertainty trade-off `S(X|E) + S(Z|B) ≥ c`, and measurement entropy
monotonicity `H(X|X') ≥ S(X|B)`, `H(Z|Z') ≥ S(Z|B)`, one obtains
`K ≥ c - (H(X|X') + H(Z|Z'))`. -/
theorem qkd_berta_bound_le {K S_XE S_XB S_ZB H_XX' H_ZZ' c : ℝ}
    (hDW : S_XE - S_XB ≤ K)
    (hEve : c ≤ S_XE + S_ZB)
    (hMeasX : S_XB ≤ H_XX')
    (hMeasZ : S_ZB ≤ H_ZZ') :
    c - (H_XX' + H_ZZ') ≤ K := by
  linarith

/-- Vanishing of the Berta-style QKD security lower bound under joint measurability
(Sec. III.B, Eq. (15) consequence of arXiv:1410.1148v2): whenever Bob's POVMs `B₁, B₂`
are jointly measurable, the key-rate lower bound `c - (H₂(A₁|B₁) + H₂(A₂|B₂))` is
nonpositive for every bipartite state `ρ`. -/
theorem qkd_key_bound_nonpos_of_jointly_measurable {dA dB X₁ X₂ Y₁ Y₂ : Type}
    [Fintype dA] [Fintype dB] [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB))
    (A₁ : POVM X₁ dA) (A₂ : POVM X₂ dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c : ℝ}
    (heur : ∀ σ : MState dA,
      c ≤ shannonEntropyBit (fun x => (A₁.measure σ x : ℝ)) +
          shannonEntropyBit (fun x => (A₂.measure σ x : ℝ)))
    (hjm : JointlyMeasurablePair B₁ B₂) :
    c - (condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
         condEntropyBit (bipartiteJointProb ρ A₂ B₂)) ≤ 0 := by
  have h := entropic_steering_of_jointly_measurable ρ A₁ A₂ B₁ B₂ heur hjm
  linarith

/-- Erratum witness for the parenthetical norm definition in Eq. (3) of arXiv:1410.1148v2
(p. 2): the paper writes `‖A‖ = Tr[√(A† A)]` (the trace norm) instead of the operator
norm used by Krishna–Parthasarathy. On `Fin 2`, for the trivial 1-outcome identity POVM
`E(0) = I₂`, the operator norm of `√I₂ · √I₂ = I₂` is `1` (giving `-2 log₂ 1 = 0`, matching
`H₂(E) + H₂(E) = 0`), whereas the trace norm `Tr(I₂)` equals `2`, giving
`-2 log₂ 2 = -2 < 0`. -/
theorem eq3_trace_norm_weaker_witness :
    ((1 : HermitianMat (Fin 2) ℂ).trace = 2) ∧
    (-2 * (Real.log 2 / Real.log 2) = -2) ∧
    (-2 * (Real.log 1 / Real.log 2) = 0) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
  · field_simp [hlog2]
  · simp

end QatlibQuantumInformation.Papers.JointMeasEUR15
