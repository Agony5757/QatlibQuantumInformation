module

public import QatlibQuantumInformation.Concepts.OperatorFrame.SymmetryOrbits
public import QatlibQuantumInformation.Papers.WignerPermSym16.OrbitCommutant
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Odd prime-power Wootters phase-point operators and Theorem 2

This module formalizes the discrete Wigner phase-point operator construction (Eqs. (3)–(4))
and Theorem 2 of Huangjun Zhu, *Permutation Symmetry Determines the Discrete Wigner Function*
(arXiv:1504.03773v2; Phys. Rev. Lett. 116, 040501, 2016):

* `omegaPow`, `sum_omegaPow_zmod`, `sum_omegaPow_reg`: additive characters on `ZMod p` and
  `Fin n → ZMod p` for prime `p`.
* `hwDisp` and `hwDispU`: multi-qudit Heisenberg–Weyl displacement operators on
  `Reg p n := Fin n → ZMod p` for odd prime `p`, satisfying the Weyl multiplication law,
  unitarity, hermitian adjoint `(hwDisp μ)ᴴ = hwDisp (-μ)`, and Hilbert–Schmidt orthogonality.
* `parityOp` and `phasePointOp`: the parity operator `P |u⟩ = |-u⟩` and Wootters phase-point
  operators `V_μ = D_μ P D_μ† = D_{2μ} P` (Eqs. (3)–(4)), proven Hermitian, involutory,
  unit-trace, Hilbert–Schmidt orthogonal (`Tr(V_μ V_ν) = p^n δ_{μ,ν}`), HW-covariant, and
  forming a complete operator basis (`phasePointOpBasis`, `wigner_expansion`).
* `theorem2_odd_prime_power_uniqueness`: in any odd prime-power dimension `p^n`, any
  Heisenberg–Weyl covariant operator basis whose stabilizer has a two-dimensional commutant
  and contains a projectively centralized parity-inversion unitary must be an affine
  Wootters basis `B μ = α • I + β • V_μ` (`β ≠ 0`), uniquely fixing `B μ = V_μ` under unit
  trace and involutory normalization.
* `theorem2_qubit_no_clifford_covariant_basis`: for a single qubit (`d = 2`), every
  non-scalar `2 × 2` operator has a single-qubit Clifford orbit of size at least `6 > 4`,
  so no `4`-element operator basis is covariant under the single-qubit Clifford group.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.WignerPermSym16

open scoped BigOperators Matrix
open QatlibQuantumInformation.Concepts.OperatorFrame

/-- Register space `(ℤ / pℤ)^n` indexing computational basis states in dimension `p^n`. -/
abbrev Reg (p n : ℕ) := Fin n → ZMod p

/-- Discrete phase space `(ℤ / pℤ)^n × (ℤ / pℤ)^n` of cardinality `p^(2n)`. -/
abbrev PhaseSpace (p n : ℕ) := Reg p n × Reg p n

/-- Primitive `p`-th root of unity character `k ↦ exp(2πi · k.val / p)` on `ZMod p`. -/
def omegaPow (p : ℕ) (k : ZMod p) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I / (p : ℂ)) * (k.val : ℂ))

/-- `omegaPow p 0 = 1`. -/
theorem omegaPow_zero (p : ℕ) : omegaPow p 0 = 1 := by
  simp [omegaPow]

/-- For prime `p`, `omegaPow p` is an additive character on `ZMod p`. -/
theorem omegaPow_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    omegaPow p (a + b) = omegaPow p a * omegaPow p b := by
  unfold omegaPow
  rw [← Complex.exp_add]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : a.val + b.val = (a.val + b.val) % p + p * ((a.val + b.val) / p) := by
    have h := Nat.mod_add_div (a.val + b.val) p
    omega
  set q : ℕ := (a.val + b.val) / p
  have hdiff : ((2 * Real.pi * Complex.I / (p : ℂ)) * ((a + b).val : ℂ)) -
      ((2 * Real.pi * Complex.I / (p : ℂ)) * (a.val : ℂ) +
       (2 * Real.pi * Complex.I / (p : ℂ)) * (b.val : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : ((a.val : ℂ) + (b.val : ℂ)) = ((a + b).val : ℂ) + (p : ℂ) * (q : ℂ) := by
      rw [hval]
      exact_mod_cast hdiv
    field_simp [hp_ne]
    rw [hcast]
    push_cast
    ring
  have h1 : Complex.exp (((2 * Real.pi * Complex.I / (p : ℂ)) * ((a + b).val : ℂ)) -
      ((2 * Real.pi * Complex.I / (p : ℂ)) * (a.val : ℂ) +
       (2 * Real.pi * Complex.I / (p : ℂ)) * (b.val : ℂ))) = 1 := by
    rw [hdiff]
    simpa using Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
  rw [Complex.exp_sub] at h1
  exact eq_of_div_eq_one h1

/-- Complex conjugation inverts `omegaPow p a` to `omegaPow p (-a)`. -/
theorem star_omegaPow (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    star (omegaPow p a) = omegaPow p (-a) := by
  have hmul : omegaPow p a * omegaPow p (-a) = 1 := by
    rw [← omegaPow_add, add_neg_cancel, omegaPow_zero]
  have hstar_mul : omegaPow p a * star (omegaPow p a) = 1 := by
    unfold omegaPow
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((2 * Real.pi * Complex.I / (p : ℂ)) * (a.val : ℂ)) =
        -((2 * Real.pi * Complex.I / (p : ℂ)) * (a.val : ℂ)) := by
      have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      have ha : starRingEnd ℂ (a.val : ℂ) = (a.val : ℂ) := map_natCast (starRingEnd ℂ) a.val
      have hp : starRingEnd ℂ (p : ℂ) = (p : ℂ) := map_natCast (starRingEnd ℂ) p
      rw [map_mul, map_div₀, map_mul, map_mul, h2, ha, hp, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : omegaPow p a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hstar_mul.trans hmul.symm)

/-- For prime `p` and nonzero `c : ZMod p`, `omegaPow p c ≠ 1`. -/
theorem omegaPow_ne_one_of_ne_zero (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    omegaPow p c ≠ 1 := by
  intro h1
  unfold omegaPow at h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : (2 * Real.pi * Complex.I : ℂ) * ((c.val : ℂ) / (p : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((c.val : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * (c.val : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
  have hdiv := mul_left_cancel₀ h2pi_ne hmul
  have hcp : (c.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
  have hre : (c.val : ℝ) = (k : ℝ) * (p : ℝ) := by
    have h := congrArg Complex.re hcp
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at h
    exact h
  have hlt : c.val < p := ZMod.val_lt c
  have hpos : 0 < c.val := by
    by_contra h0
    have hz : c.val = 0 := by omega
    exact hc ((ZMod.val_eq_zero c).mp hz)
  have hposR : (0 : ℝ) < (c.val : ℝ) := by exact_mod_cast hpos
  have hltR : (c.val : ℝ) < (p : ℝ) := by exact_mod_cast hlt
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk0z : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1z : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

/-- Character orthogonality sum over `ZMod p`. -/
theorem sum_omegaPow_zmod (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ u : ZMod p, omegaPow p (c * u) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [omegaPow_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    set S : ℂ := ∑ u : ZMod p, omegaPow p (c * u)
    have hshift : S = omegaPow p c * S := by
      have h1 : S = ∑ u : ZMod p, omegaPow p (c * (u + 1)) :=
        (Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun u => rfl).symm
      conv_lhs => rw [h1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_add, mul_one, omegaPow_add, mul_comm]
    have hfactor : (1 - omegaPow p c) * S = 0 := by
      calc
        (1 - omegaPow p c) * S = S - omegaPow p c * S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    have hne : 1 - omegaPow p c ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (omegaPow_ne_one_of_ne_zero p hc))
    exact (mul_eq_zero.mp hfactor).resolve_left hne

/-- Character orthogonality sum over the register space `Reg p n`. -/
theorem sum_omegaPow_reg (p n : ℕ) [Fact p.Prime] (v : Reg p n) :
    ∑ u : Reg p n, omegaPow p (v ⬝ᵥ u) = if v = 0 then (p : ℂ) ^ n else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [omegaPow_zero, ZMod.card]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hvi⟩ := hex
    set δ : Reg p n := Pi.single i (1 : ZMod p)
    set S : ℂ := ∑ u : Reg p n, omegaPow p (v ⬝ᵥ u)
    have hdot : v ⬝ᵥ δ = v i := by
      simp [dotProduct, δ, Pi.single_apply]
    have hshift : S = omegaPow p (v i) * S := by
      have h1 : S = ∑ u : Reg p n, omegaPow p (v ⬝ᵥ (u + δ)) :=
        (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun u => rfl).symm
      conv_lhs => rw [h1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dotProduct_add, hdot, omegaPow_add, mul_comm]
    have hfactor : (1 - omegaPow p (v i)) * S = 0 := by
      calc
        (1 - omegaPow p (v i)) * S = S - omegaPow p (v i) * S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    have hne : 1 - omegaPow p (v i) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (omegaPow_ne_one_of_ne_zero p hvi))
    exact (mul_eq_zero.mp hfactor).resolve_left hne

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : p = 2 := by omega
  rcases hp_odd with ⟨k, hk⟩
  omega

/-- Half-factor identity `(2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1` for odd prime `p`. -/
theorem half_add_half_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  calc
    (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = (2 : ZMod p) * (2 : ZMod p)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ h2

/-- Multi-qudit Heisenberg–Weyl displacement operator `D_μ` for odd prime `p` and phase-space
point `μ = (a, b) ∈ (ℤ/pℤ)^n × (ℤ/pℤ)^n`. -/
def hwDisp (p n : ℕ) (μ : PhaseSpace p n) : Matrix (Reg p n) (Reg p n) ℂ :=
  Matrix.of fun u v =>
    if u = v + μ.1 then omegaPow p (μ.2 ⬝ᵥ v + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0

/-- `hwDisp p n 0 = 1`. -/
theorem hwDisp_zero (p n : ℕ) : hwDisp p n 0 = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [hwDisp, omegaPow_zero]
  · simp [hwDisp, huv]

/-- Weyl multiplication law for `hwDisp` in odd prime-power dimension `p^n`. -/
theorem hwDisp_mul (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ ν : PhaseSpace p n) :
    hwDisp p n μ * hwDisp p n ν =
      omegaPow p ((2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1 - μ.1 ⬝ᵥ ν.2)) • hwDisp p n (μ + ν) := by
  have hhalf : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := half_add_half_zmod p hp_odd
  ext u w
  simp only [hwDisp, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ v : Reg p n,
      (if u = v + μ.1 then omegaPow p (μ.2 ⬝ᵥ v + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0) *
      (if v = w + ν.1 then omegaPow p (ν.2 ⬝ᵥ w + (2 : ZMod p)⁻¹ * (ν.1 ⬝ᵥ ν.2)) else 0) =
      if v = w + ν.1 then
        (if u = w + (μ.1 + ν.1) then
          omegaPow p (μ.2 ⬝ᵥ (w + ν.1) + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) *
          omegaPow p (ν.2 ⬝ᵥ w + (2 : ZMod p)⁻¹ * (ν.1 ⬝ᵥ ν.2))
        else 0)
      else 0 := by
    intro v
    by_cases hv : v = w + ν.1
    · subst hv
      have hadd : w + ν.1 + μ.1 = w + (μ.1 + ν.1) := by abel
      rw [hadd]
      by_cases hu : u = w + (μ.1 + ν.1) <;> simp [hu]
    · simp [hv]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (w + ν.1)]
  simp only [Finset.mem_univ, ↓reduceIte, Prod.fst_add, Prod.snd_add]
  by_cases hu : u = w + (μ.1 + ν.1)
  · simp only [hu, ↓reduceIte]
    rw [← omegaPow_add, ← omegaPow_add]
    congr 1
    have hdot1 : (μ.2 + ν.2) ⬝ᵥ w = μ.2 ⬝ᵥ w + ν.2 ⬝ᵥ w := add_dotProduct _ _ _
    have hdot2 : μ.2 ⬝ᵥ (w + ν.1) = μ.2 ⬝ᵥ w + μ.2 ⬝ᵥ ν.1 := dotProduct_add _ _ _
    have hdot3 : (μ.1 + ν.1) ⬝ᵥ (μ.2 + ν.2) =
        μ.1 ⬝ᵥ μ.2 + μ.1 ⬝ᵥ ν.2 + ν.1 ⬝ᵥ μ.2 + ν.1 ⬝ᵥ ν.2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    have hcomm : ν.1 ⬝ᵥ μ.2 = μ.2 ⬝ᵥ ν.1 := dotProduct_comm _ _
    rw [hdot1, hdot2, hdot3, hcomm]
    have h2 : (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1) + (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1) = μ.2 ⬝ᵥ ν.1 := by
      rw [← add_mul, hhalf, one_mul]
    calc
      μ.2 ⬝ᵥ w + μ.2 ⬝ᵥ ν.1 + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) +
          (ν.2 ⬝ᵥ w + (2 : ZMod p)⁻¹ * (ν.1 ⬝ᵥ ν.2))
          = μ.2 ⬝ᵥ w + ((2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1) + (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1)) +
              (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) + (ν.2 ⬝ᵥ w + (2 : ZMod p)⁻¹ * (ν.1 ⬝ᵥ ν.2)) := by
            rw [h2]
      _ = (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ ν.1 - μ.1 ⬝ᵥ ν.2) +
            (μ.2 ⬝ᵥ w + ν.2 ⬝ᵥ w +
              (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2 + μ.1 ⬝ᵥ ν.2 + μ.2 ⬝ᵥ ν.1 + ν.1 ⬝ᵥ ν.2)) := by
            ring
  · simp [hu]

/-- Hermitian conjugate of a displacement operator equals the inverse displacement. -/
theorem hwDisp_conjTranspose (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    (hwDisp p n μ)ᴴ = hwDisp p n (-μ) := by
  have hhalf : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := half_add_half_zmod p hp_odd
  ext u v
  simp only [Matrix.conjTranspose_apply, hwDisp, Matrix.of_apply, Prod.fst_neg, Prod.snd_neg]
  have hiff : v = u + μ.1 ↔ u = v + -μ.1 := by
    constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  by_cases huv : u = v + -μ.1
  · have hvu : v = u + μ.1 := hiff.mpr huv
    split_ifs <;> try contradiction
    rw [star_omegaPow]
    congr 1
    rw [huv, dotProduct_add, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_dotProduct]
    have hcomm : μ.2 ⬝ᵥ μ.1 = μ.1 ⬝ᵥ μ.2 := dotProduct_comm _ _
    have h2 : (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) = μ.1 ⬝ᵥ μ.2 := by
      rw [← add_mul, hhalf, one_mul]
    rw [hcomm]
    calc
      -(μ.2 ⬝ᵥ v + -(μ.1 ⬝ᵥ μ.2) + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2))
          = -(μ.2 ⬝ᵥ v) + ((2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) -
              (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2) := by rw [h2]; ring
      _ = -(μ.2 ⬝ᵥ v) + (2 : ZMod p)⁻¹ * - -(μ.1 ⬝ᵥ μ.2) := by ring
  · have hvu : v ≠ u + μ.1 := fun h => huv (hiff.mp h)
    simp [hvu, huv]

/-- Every displacement operator `hwDisp p n μ` is unitary. -/
theorem hwDisp_mem_unitaryGroup (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    hwDisp p n μ ∈ Matrix.unitaryGroup (Reg p n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hwDisp p n μ * (hwDisp p n μ)ᴴ = 1
  rw [hwDisp_conjTranspose p n hp_odd μ, hwDisp_mul p n hp_odd μ (-μ)]
  have hphase : (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ (-μ).1 - μ.1 ⬝ᵥ (-μ).2) = 0 := by
    simp only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg]
    have hcomm : μ.2 ⬝ᵥ μ.1 = μ.1 ⬝ᵥ μ.2 := dotProduct_comm _ _
    rw [hcomm]
    ring
  rw [hphase, omegaPow_zero, one_smul, add_neg_cancel, hwDisp_zero]

/-- Unitary wrapper for `hwDisp p n μ`. -/
def hwDispU (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    Matrix.unitaryGroup (Reg p n) ℂ :=
  ⟨hwDisp p n μ, hwDisp_mem_unitaryGroup p n hp_odd μ⟩

/-- Trace of `hwDisp p n μ` is `p^n` at `μ = 0` and `0` otherwise. -/
theorem trace_hwDisp (p n : ℕ) [Fact p.Prime] (μ : PhaseSpace p n) :
    (hwDisp p n μ).trace = if μ = 0 then (p : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, hwDisp, Matrix.of_apply]
  by_cases h1 : μ.1 = 0
  · have hcond : ∀ u : Reg p n,
        (if u = u + μ.1 then omegaPow p (μ.2 ⬝ᵥ u + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0) =
        omegaPow p (μ.2 ⬝ᵥ u) := by
      intro u
      simp [h1]
    simp_rw [hcond]
    rw [sum_omegaPow_reg p n μ.2]
    by_cases h2 : μ.2 = 0
    · have hμ : μ = 0 := Prod.ext h1 h2
      simp [hμ]
    · have hμ : μ ≠ 0 := fun h => h2 (congrArg Prod.snd h)
      split_ifs; rfl
  · have hμ : μ ≠ 0 := fun h => h1 (congrArg Prod.fst h)
    have hcond : ∀ u : Reg p n,
        (if u = u + μ.1 then omegaPow p (μ.2 ⬝ᵥ u + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0) = 0 := by
      intro u
      have hne : u ≠ u + μ.1 := by
        intro h
        exact h1 (add_left_cancel (a := u) (by simpa using h.symm))
      simp [hne]
    simp_rw [hcond]
    simp [hμ]

/-- Hilbert–Schmidt orthogonality of Heisenberg–Weyl displacement operators. -/
theorem trace_hwDisp_conjTranspose_mul (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (μ ν : PhaseSpace p n) :
    ((hwDisp p n μ)ᴴ * hwDisp p n ν).trace = if μ = ν then (p : ℂ) ^ n else 0 := by
  rw [hwDisp_conjTranspose p n hp_odd μ, hwDisp_mul p n hp_odd (-μ) ν, Matrix.trace_smul,
    trace_hwDisp p n (-μ + ν)]
  by_cases h : μ = ν
  · subst h
    have hphase : (2 : ZMod p)⁻¹ * ((-μ).2 ⬝ᵥ μ.1 - (-μ).1 ⬝ᵥ μ.2) = 0 := by
      simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct]
      have hcomm : μ.2 ⬝ᵥ μ.1 = μ.1 ⬝ᵥ μ.2 := dotProduct_comm _ _
      rw [hcomm]
      ring
    rw [hphase, omegaPow_zero, one_smul]
    simp
  · have hne : -μ + ν ≠ 0 := by
      intro h0
      exact h (neg_add_eq_zero.mp h0)
    simp [h, hne]

/-- Every matrix on `Reg p n` expands uniquely in the orthogonal basis `hwDisp p n μ`. -/
theorem hwDisp_expansion (p n : ℕ) [Fact p.Prime]
    (M : Matrix (Reg p n) (Reg p n) ℂ) :
    M = ∑ μ : PhaseSpace p n,
      (((hwDisp p n μ)ᴴ * M).trace / (p : ℂ) ^ n) • hwDisp p n μ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n hp_ne
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, hwDisp, Matrix.of_apply, Fintype.sum_prod_type]
  -- Simplify each inner sum over `b : Reg p n` using character orthogonality.
  have hinner : ∀ a : Reg p n,
      (∑ b : Reg p n,
        ((∑ x : Reg p n, ∑ y : Reg p n,
            star (if y = x + a then omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * (a ⬝ᵥ b)) else 0) *
              M y x) / (p : ℂ) ^ n) *
          (if u = v + a then omegaPow p (b ⬝ᵥ v + (2 : ZMod p)⁻¹ * (a ⬝ᵥ b)) else 0)) =
      if a = u - v then M u v else 0 := by
    intro a
    by_cases ha : a = u - v
    · have huv : u = v + a := by rw [ha]; abel
      subst ha
      have hite : ∀ c : ℂ, (if u = v + (u - v) then c else 0) = c := fun c => by
        split_ifs
        · rfl
      simp_rw [hite]
      simp only [↓reduceIte]
      have hrew : ∀ b : Reg p n,
          (∑ x : Reg p n, ∑ y : Reg p n,
              star (if y = x + (u - v) then
                omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) else 0) * M y x) *
            omegaPow p (b ⬝ᵥ v + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) =
          ∑ x : Reg p n, omegaPow p (b ⬝ᵥ (v - x)) * M (x + (u - v)) x := by
        intro b
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hy : (∑ y : Reg p n,
            star (if y = x + (u - v) then
              omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) else 0) * M y x) =
            star (omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))) * M (x + (u - v)) x := by
          have h1 : ∀ y : Reg p n,
              star (if y = x + (u - v) then
                omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) else 0) * M y x =
              if y = x + (u - v) then
                star (omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))) * M y x
              else 0 := by
            intro y; by_cases h : y = x + (u - v) <;> simp [h]
          simp_rw [h1]
          simp
        rw [hy, star_omegaPow]
        calc
          omegaPow p (-(b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))) * M (x + (u - v)) x *
              omegaPow p (b ⬝ᵥ v + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))
              = (omegaPow p (-(b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))) *
                  omegaPow p (b ⬝ᵥ v + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b))) * M (x + (u - v)) x := by
                ring
          _ = omegaPow p (b ⬝ᵥ (v - x)) * M (x + (u - v)) x := by
                rw [← omegaPow_add, dotProduct_sub]
                congr 2
                ring
      have hdiv_pull : ∀ b : Reg p n,
          ((∑ x : Reg p n, ∑ y : Reg p n,
              star (if y = x + (u - v) then
                omegaPow p (b ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) else 0) * M y x) /
              (p : ℂ) ^ n) *
            omegaPow p (b ⬝ᵥ v + (2 : ZMod p)⁻¹ * ((u - v) ⬝ᵥ b)) =
          (∑ x : Reg p n, omegaPow p (b ⬝ᵥ (v - x)) * M (x + (u - v)) x) * ((p : ℂ) ^ n)⁻¹ := by
        intro b
        rw [div_mul_eq_mul_div, hrew b, div_eq_mul_inv]
      simp_rw [hdiv_pull]
      rw [← Finset.sum_mul, Finset.sum_comm]
      have hx : ∀ x : Reg p n,
          (∑ b : Reg p n, omegaPow p (b ⬝ᵥ (v - x)) * M (x + (u - v)) x) =
          if v - x = 0 then (p : ℂ) ^ n * M u v else 0 := by
        intro x
        rw [← Finset.sum_mul]
        have hcomm : ∀ b : Reg p n, omegaPow p (b ⬝ᵥ (v - x)) = omegaPow p ((v - x) ⬝ᵥ b) :=
          fun b => by rw [dotProduct_comm]
        simp_rw [hcomm]
        rw [sum_omegaPow_reg p n (v - x)]
        by_cases hvx : v - x = 0
        · have hxv : x = v := (sub_eq_zero.mp hvx).symm
          subst hxv
          have hxu : x + (u - x) = u := by abel
          simp [hxu]
        · simp [hvx]
      simp_rw [hx]
      have hcond : ∀ x : Reg p n,
          (if v - x = 0 then (p : ℂ) ^ n * M u v else 0) =
          if x = v then (p : ℂ) ^ n * M u v else 0 := by
        intro x
        by_cases hxv : x = v
        · subst hxv; simp
        · have hvx : v - x ≠ 0 := fun h => hxv (sub_eq_zero.mp h).symm
          simp [hxv, hvx]
      simp_rw [hcond]
      simp [mul_assoc, mul_comm, mul_inv_cancel₀ hpn_ne]
    · have huv : u ≠ v + a := by
        intro h
        exact ha (by rw [h]; abel)
      simp [ha, huv]
  simp_rw [hinner]
  simp

/-- Parity operator `P |u⟩ = |-u⟩` on `Reg p n`. -/
def parityOp (p n : ℕ) : Matrix (Reg p n) (Reg p n) ℂ :=
  Matrix.of fun u v => if u = -v then 1 else 0

/-- `parityOp p n` is Hermitian. -/
theorem parityOp_hermitian (p n : ℕ) : (parityOp p n)ᴴ = parityOp p n := by
  ext u v
  simp only [Matrix.conjTranspose_apply, parityOp, Matrix.of_apply]
  by_cases huv : u = -v
  · have hvu : v = -u := by rw [huv, neg_neg]
    split_ifs
    simp
  · have hvu : v ≠ -u := fun h => huv (by rw [h, neg_neg])
    simp [huv, hvu]

/-- `parityOp p n` is an involution: `P * P = 1`. -/
theorem parityOp_mul_self (p n : ℕ) [NeZero p] : parityOp p n * parityOp p n = 1 := by
  ext u w
  simp only [parityOp, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ v : Reg p n,
      (if u = -v then (1 : ℂ) else 0) * (if v = -w then 1 else 0) =
      if v = -w then (if u = w then 1 else 0) else 0 := by
    intro v
    by_cases hv : v = -w
    · subst hv; simp
    · simp [hv]
  simp_rw [hterm]
  simp

/-- `parityOp p n` is unitary. -/
theorem parityOp_mem_unitaryGroup (p n : ℕ) [NeZero p] :
    parityOp p n ∈ Matrix.unitaryGroup (Reg p n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change parityOp p n * (parityOp p n)ᴴ = 1
  rw [parityOp_hermitian, parityOp_mul_self]

/-- For odd prime `p`, `Tr(parityOp p n) = 1`. -/
theorem trace_parityOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    (parityOp p n).trace = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  simp only [Matrix.trace, Matrix.diag, parityOp, Matrix.of_apply]
  have hcond : ∀ u : Reg p n, (if u = -u then (1 : ℂ) else 0) = if u = 0 then 1 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · have hne : u ≠ -u := by
        intro heq
        apply hu
        funext i
        have hi : (2 : ZMod p) * u i = 0 := by
          have h1 : u i = -u i := congrFun heq i
          calc
            (2 : ZMod p) * u i = u i + u i := by ring
            _ = u i + -u i := by conv_rhs => rw [← h1]
            _ = 0 := add_neg_cancel _
        exact (mul_eq_zero.mp hi).resolve_left h2
      simp [hu, hne]
  simp_rw [hcond]
  simp

/-- Conjugating a Heisenberg–Weyl displacement operator by parity negates its phase-space label:
`P D_μ P = D_{-μ}`. -/
theorem parityOp_conj_hwDisp (p n : ℕ) [NeZero p] (μ : PhaseSpace p n) :
    parityOp p n * hwDisp p n μ * parityOp p n = hwDisp p n (-μ) := by
  ext u w
  simp only [parityOp, hwDisp, Matrix.mul_apply, Matrix.of_apply, Prod.fst_neg, Prod.snd_neg]
  have hinner : ∀ x : Reg p n,
      (∑ v : Reg p n, (if u = -v then (1 : ℂ) else 0) *
        (if v = x + μ.1 then omegaPow p (μ.2 ⬝ᵥ x + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0)) =
      if -u = x + μ.1 then omegaPow p (μ.2 ⬝ᵥ x + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0 := by
    intro x
    have h1 : ∀ v : Reg p n,
        (if u = -v then (1 : ℂ) else 0) *
          (if v = x + μ.1 then omegaPow p (μ.2 ⬝ᵥ x + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0) =
        if v = -u then
          (if -u = x + μ.1 then omegaPow p (μ.2 ⬝ᵥ x + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0)
        else 0 := by
      intro v
      by_cases hv : v = -u
      · subst hv; simp
      · have hne : u ≠ -v := fun h => hv (by rw [h, neg_neg])
        simp [hv, hne]
    simp_rw [h1]
    simp
  simp_rw [hinner]
  have houter : ∀ x : Reg p n,
      (if -u = x + μ.1 then omegaPow p (μ.2 ⬝ᵥ x + (2 : ZMod p)⁻¹ * (μ.1 ⬝ᵥ μ.2)) else 0) *
        (if x = -w then 1 else 0) =
      if x = -w then
        (if u = w + -μ.1 then omegaPow p (-(μ.2) ⬝ᵥ w + (2 : ZMod p)⁻¹ * (-(μ.1) ⬝ᵥ -(μ.2))) else 0)
      else 0 := by
    intro x
    by_cases hx : x = -w
    · subst hx
      have hiff : -u = -w + μ.1 ↔ u = w + -μ.1 := by
        constructor <;> intro h
        · have := congrArg Neg.neg h; simpa [neg_add, add_comm] using this
        · have := congrArg Neg.neg h; simpa [neg_add, add_comm] using this
      by_cases hu : u = w + -μ.1
      · have hu' : -u = -w + μ.1 := hiff.mpr hu
        split_ifs <;> try contradiction
        rw [mul_one]
        congr 1
        simp [dotProduct_neg, neg_dotProduct]
      · have hu' : -u ≠ -w + μ.1 := fun h => hu (hiff.mp h)
        simp [hu, hu']
    · simp [hx]
  simp_rw [houter]
  simp

/-- Wootters discrete phase-point operator `V_μ = D_μ P D_μ†` (Eqs. (3)–(4) of arXiv:1504.03773v2). -/
def phasePointOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    Matrix (Reg p n) (Reg p n) ℂ :=
  unitaryConj (hwDispU p n hp_odd μ) (parityOp p n)

/-- `phasePointOp p n hp_odd 0 = parityOp p n`. -/
theorem phasePointOp_zero (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    phasePointOp p n hp_odd 0 = parityOp p n := by
  simp [phasePointOp, unitaryConj, hwDispU, hwDisp_zero]

/-- Explicit displacement-parity form `V_μ = D_{2μ} P` (Eq. (4) of arXiv:1504.03773v2). -/
theorem phasePointOp_eq_hwDisp_mul_parityOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (μ : PhaseSpace p n) :
    phasePointOp p n hp_odd μ = hwDisp p n (μ + μ) * parityOp p n := by
  unfold phasePointOp unitaryConj hwDispU
  dsimp only
  rw [hwDisp_conjTranspose p n hp_odd μ]
  have h1 : parityOp p n * hwDisp p n (-μ) = hwDisp p n μ * parityOp p n := by
    have h := congrArg (fun M => M * parityOp p n) (parityOp_conj_hwDisp p n (-μ))
    simpa [Matrix.mul_assoc, parityOp_mul_self] using h
  calc
    hwDisp p n μ * parityOp p n * hwDisp p n (-μ)
        = hwDisp p n μ * (parityOp p n * hwDisp p n (-μ)) := by rw [Matrix.mul_assoc]
    _ = hwDisp p n μ * (hwDisp p n μ * parityOp p n) := by rw [h1]
    _ = (hwDisp p n μ * hwDisp p n μ) * parityOp p n := by rw [Matrix.mul_assoc]
    _ = hwDisp p n (μ + μ) * parityOp p n := by
          rw [hwDisp_mul p n hp_odd μ μ]
          have hzero : (2 : ZMod p)⁻¹ * (μ.2 ⬝ᵥ μ.1 - μ.1 ⬝ᵥ μ.2) = 0 := by
            rw [dotProduct_comm μ.2 μ.1]
            ring
          rw [hzero, omegaPow_zero, one_smul]

/-- Every Wootters phase-point operator is Hermitian. -/
theorem phasePointOp_hermitian (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    (phasePointOp p n hp_odd μ)ᴴ = phasePointOp p n hp_odd μ := by
  unfold phasePointOp unitaryConj
  simp [Matrix.conjTranspose_mul, parityOp_hermitian, Matrix.mul_assoc]

/-- Every Wootters phase-point operator is an involution (`V_μ^2 = I`). -/
theorem phasePointOp_mul_self (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    phasePointOp p n hp_odd μ * phasePointOp p n hp_odd μ = 1 := by
  unfold phasePointOp
  rw [← unitaryConj_mat_mul, parityOp_mul_self, unitaryConj_identity]

/-- Every Wootters phase-point operator has trace `1`. -/
theorem trace_phasePointOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    (phasePointOp p n hp_odd μ).trace = 1 := by
  unfold phasePointOp
  rw [trace_unitaryConj, trace_parityOp p n hp_odd]

/-- Hilbert–Schmidt orthogonality of Wootters phase-point operators:
`Tr(V_μ V_ν) = p^n δ_{μ,ν}`. -/
theorem trace_phasePointOp_mul (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (μ ν : PhaseSpace p n) :
    (phasePointOp p n hp_odd μ * phasePointOp p n hp_odd ν).trace =
      if μ = ν then (p : ℂ) ^ n else 0 := by
  rw [phasePointOp_eq_hwDisp_mul_parityOp, phasePointOp_eq_hwDisp_mul_parityOp]
  have hprod :
      hwDisp p n (μ + μ) * parityOp p n * (hwDisp p n (ν + ν) * parityOp p n) =
      hwDisp p n (μ + μ) * hwDisp p n (-(ν + ν)) := by
    calc
      hwDisp p n (μ + μ) * parityOp p n * (hwDisp p n (ν + ν) * parityOp p n)
          = hwDisp p n (μ + μ) * (parityOp p n * hwDisp p n (ν + ν) * parityOp p n) := by
            simp [Matrix.mul_assoc]
      _ = hwDisp p n (μ + μ) * hwDisp p n (-(ν + ν)) := by rw [parityOp_conj_hwDisp]
  rw [hprod, ← hwDisp_conjTranspose p n hp_odd (ν + ν), Matrix.trace_mul_comm,
    trace_hwDisp_conjTranspose_mul p n hp_odd (ν + ν) (μ + μ)]
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hiff : ν + ν = μ + μ ↔ μ = ν := by
    constructor
    · intro h
      have h1 : ∀ i, (2 : ZMod p) * (ν.1 i - μ.1 i) = 0 := fun i => by
        have hi : ν.1 i + ν.1 i = μ.1 i + μ.1 i := congrFun (congrArg Prod.fst h) i
        calc
          (2 : ZMod p) * (ν.1 i - μ.1 i) = (ν.1 i + ν.1 i) - (μ.1 i + μ.1 i) := by ring
          _ = 0 := sub_eq_zero.mpr hi
      have h2' : ∀ i, (2 : ZMod p) * (ν.2 i - μ.2 i) = 0 := fun i => by
        have hi : ν.2 i + ν.2 i = μ.2 i + μ.2 i := congrFun (congrArg Prod.snd h) i
        calc
          (2 : ZMod p) * (ν.2 i - μ.2 i) = (ν.2 i + ν.2 i) - (μ.2 i + μ.2 i) := by ring
          _ = 0 := sub_eq_zero.mpr hi
      apply Prod.ext <;> funext i
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp (h1 i)).resolve_left h2)).symm
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp (h2' i)).resolve_left h2)).symm
    · intro h; subst h; rfl
  by_cases h : μ = ν
  · simp [h]
  · have h' : ν + ν ≠ μ + μ := fun heq => h (hiff.mp heq)
    simp [h, h']

/-- Heisenberg–Weyl covariance of the Wootters phase-point operators:
`D_ν V_μ D_ν† = V_{μ + ν}`. -/
theorem hwDisp_conj_phasePointOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (ν μ : PhaseSpace p n) :
    unitaryConj (hwDispU p n hp_odd ν) (phasePointOp p n hp_odd μ) =
      phasePointOp p n hp_odd (μ + ν) := by
  unfold phasePointOp
  rw [← unitaryConj_mul]
  unfold unitaryConj
  dsimp only [hwDispU]
  have hmul : (hwDisp p n ν) * (hwDisp p n μ) =
      omegaPow p ((2 : ZMod p)⁻¹ * (ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2)) • hwDisp p n (ν + μ) :=
    hwDisp_mul p n hp_odd ν μ
  set c : ℂ := omegaPow p ((2 : ZMod p)⁻¹ * (ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2))
  have hc_mul : c * star c = 1 := by
    rw [star_omegaPow, ← omegaPow_add, add_neg_cancel, omegaPow_zero]
  change ((hwDisp p n ν * hwDisp p n μ) * parityOp p n * (hwDisp p n ν * hwDisp p n μ)ᴴ) =
    hwDisp p n (μ + ν) * parityOp p n * (hwDisp p n (μ + ν))ᴴ
  rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (star c) c, hc_mul, one_smul, add_comm ν μ]

/-- The Wootters phase-point operators form a complex operator basis of
`Matrix (Reg p n) (Reg p n) ℂ`. -/
def phasePointOpBasis (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    Module.Basis (PhaseSpace p n) ℂ (Matrix (Reg p n) (Reg p n) ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n hp_ne
  have hlin : LinearIndependent ℂ (phasePointOp p n hp_odd) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc μ
    have htr := congrArg (fun X => (X * phasePointOp p n hp_odd μ).trace) hc
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_phasePointOp_mul p n hp_odd] at htr
    have hsum : (∑ ν : PhaseSpace p n, c ν * if ν = μ then (p : ℂ) ^ n else 0) =
        c μ * (p : ℂ) ^ n := by
      simp
    rw [hsum] at htr
    exact (mul_eq_zero.mp htr).resolve_right hpn_ne
  have hcard : Fintype.card (PhaseSpace p n) = Module.finrank ℂ (Matrix (Reg p n) (Reg p n) ℂ) := by
    simp [PhaseSpace, Reg, Module.finrank_matrix, ZMod.card]
  exact basisOfLinearIndependentOfCardEqFinrank hlin hcard

/-- Evaluation of `phasePointOpBasis` on `μ` returns `phasePointOp p n hp_odd μ`. -/
theorem phasePointOpBasis_apply (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (μ : PhaseSpace p n) :
    phasePointOpBasis p n hp_odd μ = phasePointOp p n hp_odd μ := by
  simp [phasePointOpBasis]

/-- Discrete Wigner expansion of any operator `M` in the Wootters phase-point operator basis:
`M = ∑_μ (Tr(M V_μ) / p^n) • V_μ`. -/
theorem wigner_expansion (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (M : Matrix (Reg p n) (Reg p n) ℂ) :
    M = ∑ μ : PhaseSpace p n,
      ((M * phasePointOp p n hp_odd μ).trace / (p : ℂ) ^ n) • phasePointOp p n hp_odd μ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n hp_ne
  set B := phasePointOpBasis p n hp_odd
  have hM : M = ∑ ν : PhaseSpace p n, B.repr M ν • phasePointOp p n hp_odd ν := by
    simpa [B, phasePointOpBasis_apply] using (B.sum_repr M).symm
  have hcoord : ∀ μ : PhaseSpace p n,
      B.repr M μ = (M * phasePointOp p n hp_odd μ).trace / (p : ℂ) ^ n := by
    intro μ
    have htr := congrArg (fun X => (X * phasePointOp p n hp_odd μ).trace) hM
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_phasePointOp_mul p n hp_odd] at htr
    have hsum : (∑ ν : PhaseSpace p n, B.repr M ν * if ν = μ then (p : ℂ) ^ n else 0) =
        B.repr M μ * (p : ℂ) ^ n := by
      simp
    rw [hsum] at htr
    exact (eq_div_iff hpn_ne).mpr htr.symm
  conv_lhs => rw [hM]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hcoord μ]

/-- Any matrix commuting with every Heisenberg–Weyl displacement operator `hwDisp p n μ`
is a scalar multiple of the identity (irreducibility of the Heisenberg–Weyl group). -/
theorem eq_smul_one_of_commute_hwDisp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {W : Matrix (Reg p n) (Reg p n) ℂ}
    (hcomm : ∀ ν : PhaseSpace p n, unitaryConj (hwDispU p n hp_odd ν) W = W) :
    ∃ c : ℂ, W = c • (1 : Matrix (Reg p n) (Reg p n) ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n hp_ne
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hcoeff_zero : ∀ μ : PhaseSpace p n, μ ≠ 0 → ((hwDisp p n μ)ᴴ * W).trace = 0 := by
    intro μ hμ
    -- Pick `ν` with nonzero symplectic pairing `ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2 ≠ 0`.
    have hex_ν : ∃ ν : PhaseSpace p n, ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2 ≠ 0 := by
      by_cases h1 : μ.1 ≠ 0
      · have hex_i : ∃ i : Fin n, μ.1 i ≠ 0 := by
          by_contra h; push Not at h; exact h1 (funext h)
        obtain ⟨i, hi⟩ := hex_i
        refine ⟨(0, Pi.single i (1 : ZMod p)), ?_⟩
        simp [dotProduct, Pi.single_apply, hi]
      · push Not at h1
        have h2' : μ.2 ≠ 0 := fun h => hμ (Prod.ext h1 h)
        have hex_i : ∃ i : Fin n, μ.2 i ≠ 0 := by
          by_contra h; push Not at h; exact h2' (funext h)
        obtain ⟨i, hi⟩ := hex_i
        refine ⟨(Pi.single i (1 : ZMod p), 0), ?_⟩
        simp [dotProduct, Pi.single_apply, hi]
    obtain ⟨ν, hsymp⟩ := hex_ν
    have hconj_D : unitaryConj (hwDispU p n hp_odd ν) (hwDisp p n μ) =
        omegaPow p (ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2) • hwDisp p n μ := by
      unfold unitaryConj hwDispU
      dsimp only
      rw [hwDisp_conjTranspose p n hp_odd ν, hwDisp_mul p n hp_odd ν μ, Matrix.smul_mul,
        hwDisp_mul p n hp_odd (ν + μ) (-ν), smul_smul]
      have hsum_eq : ν + μ + -ν = μ := by abel
      rw [hsum_eq, ← omegaPow_add]
      congr 2
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, dotProduct_neg,
        add_dotProduct]
      have hcomm1 : μ.2 ⬝ᵥ ν.1 = ν.1 ⬝ᵥ μ.2 := dotProduct_comm _ _
      have hcomm2 : μ.1 ⬝ᵥ ν.2 = ν.2 ⬝ᵥ μ.1 := dotProduct_comm _ _
      have hcomm3 : ν.2 ⬝ᵥ ν.1 = ν.1 ⬝ᵥ ν.2 := dotProduct_comm _ _
      rw [hcomm1, hcomm2, hcomm3]
      have hhalf := half_add_half_zmod p hp_odd
      calc
        (2 : ZMod p)⁻¹ * (ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2) +
            (2 : ZMod p)⁻¹ * (-(ν.1 ⬝ᵥ ν.2 + ν.1 ⬝ᵥ μ.2) - -(ν.1 ⬝ᵥ ν.2 + ν.2 ⬝ᵥ μ.1))
            = ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) * (ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2) := by ring
        _ = ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2 := by rw [hhalf, one_mul]
    have htr_eq : ((hwDisp p n μ)ᴴ * W).trace =
        omegaPow p (-(ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2)) * ((hwDisp p n μ)ᴴ * W).trace := by
      have h1 : ((unitaryConj (hwDispU p n hp_odd ν) (hwDisp p n μ))ᴴ *
          unitaryConj (hwDispU p n hp_odd ν) W).trace = ((hwDisp p n μ)ᴴ * W).trace :=
        trace_conjTranspose_mul_unitaryConj (hwDispU p n hp_odd ν) (hwDisp p n μ) W
      rw [hconj_D, hcomm ν, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, star_omegaPow] at h1
      exact h1.symm
    have hne : 1 - omegaPow p (-(ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2)) ≠ 0 := by
      refine sub_ne_zero.mpr (Ne.symm (omegaPow_ne_one_of_ne_zero p ?_))
      exact neg_ne_zero.mpr hsymp
    have hzero : (1 - omegaPow p (-(ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2))) * ((hwDisp p n μ)ᴴ * W).trace = 0 := by
      calc
        (1 - omegaPow p (-(ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2))) * ((hwDisp p n μ)ᴴ * W).trace
            = ((hwDisp p n μ)ᴴ * W).trace -
                omegaPow p (-(ν.2 ⬝ᵥ μ.1 - ν.1 ⬝ᵥ μ.2)) * ((hwDisp p n μ)ᴴ * W).trace := by ring
        _ = 0 := sub_eq_zero.mpr htr_eq
    exact (mul_eq_zero.mp hzero).resolve_left hne
  refine ⟨(((hwDisp p n 0)ᴴ * W).trace / (p : ℂ) ^ n), ?_⟩
  conv_lhs => rw [hwDisp_expansion p n W]
  have hterm : ∀ μ : PhaseSpace p n,
      (((hwDisp p n μ)ᴴ * W).trace / (p : ℂ) ^ n) • hwDisp p n μ =
      if μ = 0 then (((hwDisp p n 0)ᴴ * W).trace / (p : ℂ) ^ n) • (1 : Matrix (Reg p n) (Reg p n) ℂ)
      else 0 := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simp [hwDisp_zero]
    · simp [hμ, hcoeff_zero μ hμ]
  simp_rw [hterm]
  simp

/-- Any unitary `U` satisfying `U D_μ U† = D_{-μ}` for all `μ` is a nonzero scalar multiple of
the parity operator `parityOp p n`. -/
theorem unitary_eq_smul_parityOp_of_conj_hwDisp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (U : Matrix.unitaryGroup (Reg p n) ℂ)
    (hinv : ∀ μ : PhaseSpace p n, unitaryConj U (hwDisp p n μ) = hwDisp p n (-μ)) :
    ∃ c : ℂ, c ≠ 0 ∧ U.1 = c • parityOp p n := by
  have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU2 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hcomm : ∀ ν : PhaseSpace p n,
      unitaryConj (hwDispU p n hp_odd ν) (U.1 * parityOp p n) = U.1 * parityOp p n := by
    intro ν
    rw [unitaryConj_eq_self_iff_commute]
    have h1 : U.1 * hwDisp p n ν = hwDisp p n (-ν) * U.1 := by
      have h := congrArg (fun M => M * U.1) (hinv ν)
      simpa [unitaryConj, Matrix.mul_assoc, hU2] using h
    have h2 : hwDisp p n (-ν) * parityOp p n = parityOp p n * hwDisp p n ν := by
      have h := congrArg (fun M => M * parityOp p n) (parityOp_conj_hwDisp p n ν)
      simpa [Matrix.mul_assoc, parityOp_mul_self] using h.symm
    have h3 : parityOp p n * hwDisp p n (-ν) = hwDisp p n ν * parityOp p n := by
      have h := congrArg (fun M => M * parityOp p n) (parityOp_conj_hwDisp p n (-ν))
      simpa [Matrix.mul_assoc, parityOp_mul_self] using h
    have h4 : U.1 * hwDisp p n (-ν) = hwDisp p n ν * U.1 := by
      have h := congrArg (fun M => M * U.1) (hinv (-ν))
      simpa [unitaryConj, Matrix.mul_assoc, hU2] using h
    change hwDisp p n ν * (U.1 * parityOp p n) = (U.1 * parityOp p n) * hwDisp p n ν
    calc
      hwDisp p n ν * (U.1 * parityOp p n)
          = (hwDisp p n ν * U.1) * parityOp p n := by rw [Matrix.mul_assoc]
      _ = (U.1 * hwDisp p n (-ν)) * parityOp p n := by rw [← h4]
      _ = U.1 * (hwDisp p n (-ν) * parityOp p n) := by rw [Matrix.mul_assoc]
      _ = U.1 * (parityOp p n * hwDisp p n ν) := by rw [h2]
      _ = (U.1 * parityOp p n) * hwDisp p n ν := by rw [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_hwDisp p n hp_odd hcomm
  have hU_eq : U.1 = c • parityOp p n := by
    have h := congrArg (fun M => M * parityOp p n) hc
    simpa [Matrix.mul_assoc, parityOp_mul_self] using h
  have hc_ne : c ≠ 0 := by
    intro h0
    subst h0
    rw [zero_smul] at hU_eq
    have h1 : (0 : Matrix (Reg p n) (Reg p n) ℂ) = 1 := by
      simp [hU_eq] at hU1
    have h00 := congrFun (congrFun h1 0) 0
    simp at h00
  exact ⟨c, hc_ne, hU_eq⟩

/-- For odd prime `p` and `n ≥ 1`, the identity and parity operator span a two-dimensional
subspace of `Matrix (Reg p n) (Reg p n) ℂ`. -/
theorem finrank_span_one_parityOp (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n) :
    Module.finrank ℂ (Submodule.span ℂ {(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n}) = 2 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  let i0 : Fin n := ⟨0, by omega⟩
  let u1 : Reg p n := Pi.single i0 (1 : ZMod p)
  have hu1_ne : u1 ≠ -u1 := by
    intro heq
    have h0 : (1 : ZMod p) = -1 := by
      have h := congrFun heq i0
      simpa [u1, Pi.single_apply] using h
    have h20 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := by conv_rhs => rw [← h0]
        _ = 0 := add_neg_cancel _
    exact h2_ne h20
  have hlin : LinearIndependent ℂ ![(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc u1) u1
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, parityOp, Matrix.of_apply,
      smul_eq_mul, neg_zero, ↓reduceIte, hu1_ne, mul_one, mul_zero, add_zero] at h00 h11
    fin_cases i
    · exact h11
    · rw [h11, zero_add] at h00; exact h00
  have hrange : Set.range ![(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n] =
      {(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n} := by
    ext x
    simp
    tauto
  rw [← hrange, finrank_span_eq_card hlin]
  simp

/-- **Theorem 2 (odd prime-power uniqueness, arXiv:1504.03773v2):**
In dimension `q = p^n` (`p` odd prime, `n ≥ 1`), suppose `B` is any Heisenberg–Weyl covariant
operator basis whose origin element `B 0` is stabilized by a unitary subgroup `ρS : S →* U(q)`
such that:
1. the commutant of `ρS` has dimension `2` (equivalent via Lemma 2 to double transitivity /
   supersymmetry of the full symmetry group), and
2. `ρS` contains a phase-space inversion unitary `U` (`U D_μ U† = D_{-μ}`) that is
   projectively centralized by `S` (`∀ s, ∃ φ, ρS s U (ρS s)† = φ • U`).

Then `B` must be an affine Wootters phase-point basis: there exist unique scalars `α, β ∈ ℂ`
with `β ≠ 0` such that `B μ = α • I + β • V_μ` for all `μ ∈ PhaseSpace p n`.
Moreover, if `Tr(B 0) = 1` and `(B 0) ^ 2 = 1`, then `B μ = V_μ` for all `μ` (or for `p^n > 1`,
`α = 0` and `β = 1`, up to the involutory sign fixed by `Tr(B 0) = 1`). -/
theorem theorem2_odd_prime_power_uniqueness {S : Type*} [Group S]
    (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n)
    (B : Module.Basis (PhaseSpace p n) ℂ (Matrix (Reg p n) (Reg p n) ℂ))
    (hHW : ∀ ν μ : PhaseSpace p n,
      unitaryConj (hwDispU p n hp_odd ν) (B μ) = B (μ + ν))
    (ρS : S →* Matrix.unitaryGroup (Reg p n) ℂ)
    (hstab : B 0 ∈ commutant ρS)
    (hdim2 : Module.finrank ℂ (commutant ρS) = 2)
    (U : Matrix.unitaryGroup (Reg p n) ℂ)
    (hU_inv : ∀ μ : PhaseSpace p n, unitaryConj U (hwDisp p n μ) = hwDisp p n (-μ))
    (hU_proj_cent : ∀ s : S, ∃ φ : ℂ, unitaryConj (ρS s) U.1 = φ • U.1) :
    ∃ α β : ℂ, β ≠ 0 ∧ ∀ μ : PhaseSpace p n,
      B μ = α • (1 : Matrix (Reg p n) (Reg p n) ℂ) + β • phasePointOp p n hp_odd μ := by
  obtain ⟨c, hc_ne, hU_eq⟩ := unitary_eq_smul_parityOp_of_conj_hwDisp p n hp_odd U hU_inv
  have hP_mem : parityOp p n ∈ commutant ρS := by
    intro s
    obtain ⟨φ, hφ⟩ := hU_proj_cent s
    rw [hU_eq, unitaryConj_smul, smul_comm φ c] at hφ
    have hP_phi : unitaryConj (ρS s) (parityOp p n) = φ • parityOp p n :=
      smul_right_injective (Matrix (Reg p n) (Reg p n) ℂ) hc_ne hφ
    have htr := congrArg Matrix.trace hP_phi
    rw [trace_unitaryConj, Matrix.trace_smul, trace_parityOp p n hp_odd, smul_eq_mul, mul_one] at htr
    rw [hP_phi, ← htr, one_smul]
  have hspan_le :
      Submodule.span ℂ {(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n} ≤ commutant ρS := by
    rw [Submodule.span_le]
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact one_mem_commutant ρS
    · exact hP_mem
  have hspan_dim := finrank_span_one_parityOp p n hp_odd hn
  have hcomm_eq :
      commutant ρS = Submodule.span ℂ {(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n} :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hdim2.symm)).symm
  have hB0_mem : B 0 ∈ Submodule.span ℂ {(1 : Matrix (Reg p n) (Reg p n) ℂ), parityOp p n} := by
    rw [← hcomm_eq]; exact hstab
  rw [Submodule.mem_span_pair] at hB0_mem
  rcases hB0_mem with ⟨α, β, hB0⟩
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    subst hβ0
    simp only [zero_smul, add_zero] at hB0
    -- If `B 0 = α • 1`, then HW covariance gives `B μ = α • 1 = B 0` for all `μ`, contradicting injectivity.
    let i0 : Fin n := ⟨0, by omega⟩
    let μ1 : PhaseSpace p n := (Pi.single i0 (1 : ZMod p), 0)
    have hμ1_ne : μ1 ≠ 0 := by
      intro h0
      have h := congrFun (congrArg Prod.fst h0) i0
      simp [μ1] at h
    have hBμ1 : B μ1 = B 0 := by
      have h := hHW μ1 0
      rw [zero_add, ← hB0, unitaryConj_smul, unitaryConj_identity] at h
      exact h.symm.trans hB0
    exact hμ1_ne (B.injective hBμ1)
  refine ⟨α, β, hβ_ne, fun μ => ?_⟩
  have h := hHW μ 0
  rw [zero_add, ← hB0, unitaryConj_add, unitaryConj_smul, unitaryConj_smul,
    unitaryConj_identity] at h
  exact h.symm

/-- Corollary of Theorem 2: imposing unit trace `Tr(B 0) = 1` and the involutory condition
`B 0 * B 0 = 1` uniquely fixes `B μ = phasePointOp p n hp_odd μ` for every `μ`. -/
theorem theorem2_odd_prime_power_exact_wootters {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hn : 1 ≤ n) {α β : ℂ} (hβ : β ≠ 0)
    {B : PhaseSpace p n → Matrix (Reg p n) (Reg p n) ℂ}
    (hform : ∀ μ, B μ = α • (1 : Matrix (Reg p n) (Reg p n) ℂ) + β • phasePointOp p n hp_odd μ)
    (htr : (B 0).trace = 1)
    (hinv : B 0 * B 0 = 1) :
    ∀ μ : PhaseSpace p n, B μ = phasePointOp p n hp_odd μ := by
  have hB0 : B 0 = α • (1 : Matrix (Reg p n) (Reg p n) ℂ) + β • parityOp p n := by
    rw [hform 0, phasePointOp_zero]
  have hsq : (α ^ 2 + β ^ 2) • (1 : Matrix (Reg p n) (Reg p n) ℂ) +
      (2 * α * β) • parityOp p n = 1 := by
    calc
      (α ^ 2 + β ^ 2) • (1 : Matrix (Reg p n) (Reg p n) ℂ) + (2 * α * β) • parityOp p n
          = (α • (1 : Matrix (Reg p n) (Reg p n) ℂ) + β • parityOp p n) *
              (α • (1 : Matrix (Reg p n) (Reg p n) ℂ) + β • parityOp p n) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one]
            rw [parityOp_mul_self p n]
            ext u v
            simp [pow_two]
            ring
      _ = B 0 * B 0 := by rw [← hB0]
      _ = 1 := hinv
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  let i0 : Fin n := ⟨0, by omega⟩
  let u1 : Reg p n := Pi.single i0 (1 : ZMod p)
  have hu1_ne : u1 ≠ -u1 := by
    intro heq
    have h0 : (1 : ZMod p) = -1 := by
      have h := congrFun heq i0
      simpa [u1, Pi.single_apply] using h
    have h20 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := by conv_rhs => rw [← h0]
        _ = 0 := add_neg_cancel _
    exact h2_ne h20
  have h00 := congrFun (congrFun hsq 0) 0
  have h11 := congrFun (congrFun hsq u1) u1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, parityOp, Matrix.of_apply,
    smul_eq_mul, neg_zero, ↓reduceIte, hu1_ne, mul_one, mul_zero, add_zero] at h00 h11
  have h2αβ : 2 * α * β = 0 := by
    calc
      2 * α * β = (α ^ 2 + β ^ 2 + 2 * α * β) - (α ^ 2 + β ^ 2) := by ring
      _ = 1 - 1 := by rw [h00, h11]
      _ = 0 := sub_self 1
  have hα : α = 0 := by
    have h2α : 2 * α = 0 := (mul_eq_zero.mp h2αβ).resolve_right hβ
    exact (mul_eq_zero.mp h2α).resolve_left two_ne_zero
  have htr' := htr
  rw [hB0, hα, zero_smul, zero_add, Matrix.trace_smul, trace_parityOp p n hp_odd, smul_eq_mul,
    mul_one] at htr'
  intro μ
  rw [hform μ, hα, htr', zero_smul, zero_add, one_smul]

/-! ### Part II: Nonexistence of a Clifford-covariant 4-element operator basis for a qubit (`d = 2`) -/

/-- Single-qubit Pauli `X` matrix. -/
def qubitPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y` matrix. -/
def qubitPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli `Z` matrix. -/
def qubitPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Hadamard matrix `H = (1/√2) !![1, 1; 1, -1]`. -/
def qubitHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Single-qubit phase gate `S = !![1, 0; 0, i]`. -/
def qubitPhaseS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- Unitary element for Pauli `X`. -/
def qubitXU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitPauliX, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitPauliX, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]⟩

/-- Unitary element for Pauli `Z`. -/
def qubitZU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitPauliZ, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitPauliZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]⟩

/-- Unitary element for Hadamard `H`. -/
def qubitHU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitHadamard, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [qubitHadamard, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, star_mul', hstar] <;>
      norm_num <;>
      ring_nf <;>
      simp [hsq]⟩

/-- Unitary element for phase gate `S`. -/
def qubitSU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitPhaseS, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitPhaseS, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]⟩

/-- Single-qubit Clifford subgroup of `U(2)` generated by `{X, Z, H, S}`. -/
def qubitCliffordSubgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Subgroup.closure {qubitXU, qubitZU, qubitHU, qubitSU}

/-- Canonical Pauli decomposition of any `2 × 2` complex matrix:
`M = t • I + x • X + y • Y + z • Z`. -/
def pauliMat (t x y z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + x • qubitPauliX + y • qubitPauliY + z • qubitPauliZ

/-- Every `2 × 2` complex matrix admits a Pauli decomposition. -/
theorem eq_pauliMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = pauliMat ((M 0 0 + M 1 1) / 2) ((M 0 1 + M 1 0) / 2)
      (Complex.I * (M 0 1 - M 1 0) / 2) ((M 0 0 - M 1 1) / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, qubitPauliX, qubitPauliY, qubitPauliZ] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- The Pauli coordinates `(t, x, y, z)` of `pauliMat t x y z` are uniquely determined. -/
theorem pauliMat_injective {t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℂ}
    (h : pauliMat t₁ x₁ y₁ z₁ = pauliMat t₂ x₂ y₂ z₂) :
    t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [pauliMat, qubitPauliX, qubitPauliY, qubitPauliZ] at h00 h11 h01 h10
  have ht : t₁ = t₂ := by
    have hsum : 2 * t₁ = 2 * t₂ := by
      calc
        2 * t₁ = (t₁ + z₁) + (t₁ + -z₁) := by ring
        _ = (t₂ + z₂) + (t₂ + -z₂) := by rw [h00, h11]
        _ = 2 * t₂ := by ring
    exact mul_left_cancel₀ two_ne_zero hsum
  have hz : z₁ = z₂ := by
    have hdiff : 2 * z₁ = 2 * z₂ := by
      calc
        2 * z₁ = (t₁ + z₁) - (t₁ + -z₁) := by ring
        _ = (t₂ + z₂) - (t₂ + -z₂) := by rw [h00, h11]
        _ = 2 * z₂ := by ring
    exact mul_left_cancel₀ two_ne_zero hdiff
  have hx : x₁ = x₂ := by
    have hsum : 2 * x₁ = 2 * x₂ := by
      calc
        2 * x₁ = (x₁ + -(y₁ * Complex.I)) + (x₁ + y₁ * Complex.I) := by ring
        _ = (x₂ + -(y₂ * Complex.I)) + (x₂ + y₂ * Complex.I) := by rw [h01, h10]
        _ = 2 * x₂ := by ring
    exact mul_left_cancel₀ two_ne_zero hsum
  have hy : y₁ = y₂ := by
    have hdiff : 2 * Complex.I * y₁ = 2 * Complex.I * y₂ := by
      calc
        2 * Complex.I * y₁ = (x₁ + y₁ * Complex.I) - (x₁ + -(y₁ * Complex.I)) := by ring
        _ = (x₂ + y₂ * Complex.I) - (x₂ + -(y₂ * Complex.I)) := by rw [h10, h01]
        _ = 2 * Complex.I * y₂ := by ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hdiff
  exact ⟨ht, hx, hy, hz⟩

/-- Action of `qubitXU` on `pauliMat t x y z`: `(x, y, z) ↦ (x, -y, -z)`. -/
theorem unitaryConj_qubitXU (t x y z : ℂ) :
    unitaryConj qubitXU (pauliMat t x y z) = pauliMat t x (-y) (-z) := by
  ext i j
  simp only [unitaryConj, qubitXU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [qubitPauliX, qubitPauliY, qubitPauliZ, pauliMat]

/-- Action of `qubitZU` on `pauliMat t x y z`: `(x, y, z) ↦ (-x, -y, z)`. -/
theorem unitaryConj_qubitZU (t x y z : ℂ) :
    unitaryConj qubitZU (pauliMat t x y z) = pauliMat t (-x) (-y) z := by
  ext i j
  simp only [unitaryConj, qubitZU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [qubitPauliX, qubitPauliY, qubitPauliZ, pauliMat] <;>
    ring

/-- Action of `qubitHU` on `pauliMat t x y z`: `(x, y, z) ↦ (z, -y, x)`. -/
theorem unitaryConj_qubitHU (t x y z : ℂ) :
    unitaryConj qubitHU (pauliMat t x y z) = pauliMat t z (-y) x := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  simp only [unitaryConj, qubitHU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [qubitHadamard, qubitPauliX, qubitPauliY, qubitPauliZ, pauliMat, Complex.conj_ofReal] <;>
    ring_nf <;>
    simp [hsq] <;>
    ring

/-- Action of `qubitSU` on `pauliMat t x y z`: `(x, y, z) ↦ (-y, x, z)`. -/
theorem unitaryConj_qubitSU (t x y z : ℂ) :
    unitaryConj qubitSU (pauliMat t x y z) = pauliMat t (-y) x z := by
  ext i j
  simp only [unitaryConj, qubitSU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [qubitPhaseS, qubitPauliX, qubitPauliY, qubitPauliZ, pauliMat] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Six-element tuple lookup helper avoiding `Matrix.vecCons` simplification overhead. -/
private def pick6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Any non-scalar `2 × 2` matrix has at least `6` distinct images under conjugation by
elements of `qubitCliffordSubgroup`. -/
theorem qubit_clifford_orbit_ge_six (t x y z : ℂ) (hns : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ f : Fin 6 → qubitCliffordSubgroup,
      Function.Injective fun k => unitaryConj (f k).1 (pauliMat t x y z) := by
  have hX : qubitXU ∈ qubitCliffordSubgroup := Subgroup.subset_closure (by simp)
  have hZ : qubitZU ∈ qubitCliffordSubgroup := Subgroup.subset_closure (by simp)
  have hH : qubitHU ∈ qubitCliffordSubgroup := Subgroup.subset_closure (by simp)
  have hS : qubitSU ∈ qubitCliffordSubgroup := Subgroup.subset_closure (by simp)
  let gI : qubitCliffordSubgroup := 1
  let gX : qubitCliffordSubgroup := ⟨qubitXU, hX⟩
  let gZ : qubitCliffordSubgroup := ⟨qubitZU, hZ⟩
  let gXZ : qubitCliffordSubgroup := gX * gZ
  let gH : qubitCliffordSubgroup := ⟨qubitHU, hH⟩
  let gS : qubitCliffordSubgroup := ⟨qubitSU, hS⟩
  let gXS : qubitCliffordSubgroup := gX * gS
  let gXH : qubitCliffordSubgroup := gX * gH
  let gHS : qubitCliffordSubgroup := gH * gS
  -- Helper: reducing by an element `g₀` of the Clifford subgroup preserves existence of 6 distinct images.
  have hreduce : ∀ (g₀ : qubitCliffordSubgroup) (x' y' z' : ℂ),
      unitaryConj g₀.1 (pauliMat t x y z) = pauliMat t x' y' z' →
      (∃ f : Fin 6 → qubitCliffordSubgroup,
        Function.Injective fun k => unitaryConj (f k).1 (pauliMat t x' y' z')) →
      ∃ f : Fin 6 → qubitCliffordSubgroup,
        Function.Injective fun k => unitaryConj (f k).1 (pauliMat t x y z) := by
    rintro g₀ x' y' z' hconj ⟨f, hf⟩
    refine ⟨fun k => f k * g₀, fun k₁ k₂ heq => hf ?_⟩
    simpa [unitaryConj_mul, hconj] using heq
  -- Case A: canonical 1-nonzero-coordinate vector `(a, 0, 0)` with `a ≠ 0`.
  have hcase1 : ∀ a : ℂ, a ≠ 0 →
      ∃ f : Fin 6 → qubitCliffordSubgroup,
        Function.Injective fun k => unitaryConj (f k).1 (pauliMat t a 0 0) := by
    intro a ha
    have hna : a ≠ -a := fun h => ha (by
      have h2 : (2 : ℂ) * a = 0 := by calc (2 : ℂ) * a = a + a := by ring
                                         _ = a + -a := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    refine ⟨pick6 gI gZ gS gXS gH gXH, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp only [pick6, gI, gX, gZ, gS, gH, gXS, gXH, Subgroup.coe_one, Subgroup.coe_mul,
        unitaryConj_one, unitaryConj_mul, unitaryConj_qubitXU, unitaryConj_qubitZU,
        unitaryConj_qubitHU, unitaryConj_qubitSU, neg_zero] at hij
      rcases pauliMat_injective hij with ⟨_, hx', hy', hz'⟩
      first
        | exact absurd hx' ha
        | exact absurd hx'.symm ha
        | exact absurd hx' hna
        | exact absurd hx'.symm hna
        | exact absurd hy' ha
        | exact absurd hy'.symm ha
        | exact absurd hy' hna
        | exact absurd hy'.symm hna
        | exact absurd hz' ha
        | exact absurd hz'.symm ha
        | exact absurd hz' hna
        | exact absurd hz'.symm hna
        | (exfalso; have h0 : -a = 0 := (by assumption); exact ha (neg_eq_zero.mp h0))
  -- Case B: canonical 2-nonzero-coordinate vector `(a, b, 0)` with `a ≠ 0, b ≠ 0`.
  have hcase2 : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      ∃ f : Fin 6 → qubitCliffordSubgroup,
        Function.Injective fun k => unitaryConj (f k).1 (pauliMat t a b 0) := by
    intro a b ha hb
    have hna : a ≠ -a := fun h => ha (by
      have h2 : (2 : ℂ) * a = 0 := by calc (2 : ℂ) * a = a + a := by ring
                                         _ = a + -a := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hnb : b ≠ -b := fun h => hb (by
      have h2 : (2 : ℂ) * b = 0 := by calc (2 : ℂ) * b = b + b := by ring
                                         _ = b + -b := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    refine ⟨pick6 gI gX gZ gXZ gH gXH, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp only [pick6, gI, gX, gZ, gXZ, gH, gXH, Subgroup.coe_one, Subgroup.coe_mul,
        unitaryConj_one, unitaryConj_mul, unitaryConj_qubitXU, unitaryConj_qubitZU,
        unitaryConj_qubitHU, neg_zero, neg_neg] at hij
      rcases pauliMat_injective hij with ⟨_, hx', hy', hz'⟩
      first
        | exact absurd hx' ha
        | exact absurd hx'.symm ha
        | exact absurd hx' hna
        | exact absurd hx'.symm hna
        | exact absurd hy' hnb
        | exact absurd hy'.symm hnb
        | exact absurd hz' ha
        | exact absurd hz'.symm ha
        | (exfalso; have h0 : -a = 0 := (by assumption); exact ha (neg_eq_zero.mp h0))
  -- Case C: all 3 coordinates nonzero `(a, b, c)`.
  have hcase3 : ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ∃ f : Fin 6 → qubitCliffordSubgroup,
        Function.Injective fun k => unitaryConj (f k).1 (pauliMat t a b c) := by
    intro a b c ha hb hc
    have hna : a ≠ -a := fun h => ha (by
      have h2 : (2 : ℂ) * a = 0 := by calc (2 : ℂ) * a = a + a := by ring
                                         _ = a + -a := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hnb : b ≠ -b := fun h => hb (by
      have h2 : (2 : ℂ) * b = 0 := by calc (2 : ℂ) * b = b + b := by ring
                                         _ = b + -b := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hnc : c ≠ -c := fun h => hc (by
      have h2 : (2 : ℂ) * c = 0 := by calc (2 : ℂ) * c = c + c := by ring
                                         _ = c + -c := by conv_rhs => rw [← h]
                                         _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hprod_ne : a * b * c ≠ -(a * b * c) := fun h => by
      have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
      have h2 : (2 : ℂ) * (a * b * c) = 0 := by
        calc (2 : ℂ) * (a * b * c) = a * b * c + a * b * c := by ring
          _ = a * b * c + -(a * b * c) := by conv_rhs => rw [← h]
          _ = 0 := add_neg_cancel _
      exact habc ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    refine ⟨pick6 gI gX gZ gXZ gS gXS, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp only [pick6, gI, gX, gZ, gXZ, gS, gXS, Subgroup.coe_one, Subgroup.coe_mul,
        unitaryConj_one, unitaryConj_mul, unitaryConj_qubitXU, unitaryConj_qubitZU,
        unitaryConj_qubitSU, neg_neg] at hij
      rcases pauliMat_injective hij with ⟨_, hx', hy', hz'⟩
      first
        | exact absurd hx' hna
        | exact absurd hx'.symm hna
        | exact absurd hy' hnb
        | exact absurd hy'.symm hnb
        | exact absurd hz' hnc
        | exact absurd hz'.symm hnc
        | (exfalso
           have hmul := congrArg₂ (· * ·) (congrArg₂ (· * ·) hx' hy') hz'
           first
             | exact hprod_ne (by simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul, mul_neg, neg_neg] using hmul)
             | exact hprod_ne (by simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul, mul_neg, neg_neg] using hmul.symm))
  -- Dispatch on which of `x, y, z` are nonzero, rotating into the canonical case via `H, S`.
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0
  · exfalso; rcases hns with h | h | h <;> contradiction
  · -- `(0, 0, z)` -> `H` maps to `(z, 0, 0)`
    refine hreduce gH z 0 0 ?_ (hcase1 z hz)
    simp [gH, hx, hy, unitaryConj_qubitHU]
  · -- `(0, y, 0)` -> `S` maps to `(-y, 0, 0)`
    refine hreduce gS (-y) 0 0 ?_ (hcase1 (-y) (neg_ne_zero.mpr hy))
    simp [gS, hx, hz, unitaryConj_qubitSU]
  · -- `(0, y, z)` -> `H * S` maps `(0, y, z) ↦ (z, 0, -y)` -> wait: `S` gives `(-y, 0, z)`, `H` gives `(z, -y, 0)`!
    refine hreduce gH z (-y) 0 ?_ (hcase2 z (-y) hz (neg_ne_zero.mpr hy))
    simp [gH, hx, unitaryConj_qubitHU]
  · -- `(x, 0, 0)`
    subst hy; subst hz
    exact hcase1 x hx
  · -- `(x, 0, z)` -> `S * H` maps `(x, 0, z) ↦ (z, 0, x) ↦ (0, z, x)`, or `H * S` maps `(x, 0, z) ↦ (0, x, z) ↦ (z, -x, 0)`!
    refine hreduce gHS z (-x) 0 ?_ (hcase2 z (-x) hz (neg_ne_zero.mpr hx))
    simp [gHS, gH, gS, hy, unitaryConj_mul, unitaryConj_qubitHU, unitaryConj_qubitSU]
  · -- `(x, y, 0)`
    subst hz
    exact hcase2 x y hx hy
  · -- `(x, y, z)` all nonzero
    exact hcase3 x y z hx hy hz

/-- **Theorem 2 (qubit nonexistence, arXiv:1504.03773v2):**
For a single qubit (`d = 2`), there is no `4`-element operator basis of `Matrix (Fin 2) (Fin 2) ℂ`
that is covariant (permuted under unitary conjugation) under the single-qubit Clifford group. -/
theorem theorem2_qubit_no_clifford_covariant_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsEmpty (BasisPermAction qubitCliffordSubgroup.subtype B) := by
  refine ⟨fun act => ?_⟩
  have hcard : Fintype.card ι = 4 := by
    have h1 := Module.finrank_eq_card_basis B
    have h2 : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
      simp [Module.finrank_matrix]
    omega
  -- Some basis element `B i₀` must be non-scalar; otherwise all matrices would lie in `span {1}`.
  have hex_ns : ∃ i₀ : ι, ∃ t x y z : ℂ,
      B i₀ = pauliMat t x y z ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) := by
    by_contra hall
    push Not at hall
    have hle : (⊤ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ≤
        Submodule.span ℂ {(1 : Matrix (Fin 2) (Fin 2) ℂ)} := by
      intro M _
      rw [← B.sum_repr M]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      set t := (B i 0 0 + B i 1 1) / 2
      set x := (B i 0 1 + B i 1 0) / 2
      set y := Complex.I * (B i 0 1 - B i 1 0) / 2
      set z := (B i 0 0 - B i 1 1) / 2
      have hdecomp : B i = pauliMat t x y z := eq_pauliMat (B i)
      have hzero := hall i t x y z hdecomp
      rcases hzero with ⟨hx0, hy0, hz0⟩
      rw [hdecomp]
      unfold pauliMat
      rw [hx0, hy0, hz0]
      simp only [zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hfin_le := Submodule.finrank_mono (R := ℂ) hle
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) = 4 := by
      rw [finrank_top, Module.finrank_matrix]
      simp
    have hspan : Module.finrank ℂ (Submodule.span ℂ {(1 : Matrix (Fin 2) (Fin 2) ℂ)}) = 1 :=
      finrank_span_singleton (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0)
    omega
  obtain ⟨i₀, t, x, y, z, hBi₀, hns⟩ := hex_ns
  obtain ⟨f, hf⟩ := qubit_clifford_orbit_ge_six t x y z hns
  have hinj_idx : Function.Injective fun k : Fin 6 => act.perm (f k) i₀ := by
    intro k₁ k₂ heq
    dsimp only at heq
    apply hf
    dsimp only
    have h1 : unitaryConj (f k₁).1 (pauliMat t x y z) = B (act.perm (f k₁) i₀) := by
      rw [← hBi₀]
      exact act.conj_basis (f k₁) i₀
    have h2 : unitaryConj (f k₂).1 (pauliMat t x y z) = B (act.perm (f k₂) i₀) := by
      rw [← hBi₀]
      exact act.conj_basis (f k₂) i₀
    rw [h1, h2, heq]
  have hge6 : 6 ≤ Fintype.card ι := by
    have hle := Fintype.card_le_of_injective _ hinj_idx
    simpa using hle
  omega

end QatlibQuantumInformation.Papers.WignerPermSym16
