module

public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingDiscordAndRobustness
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QatlibQuantumInformation.Papers.XStateDiscord11.RealXStateTheorem

@[expose] public section

/-!
# The DQC1 state of Datta, Shaji and Caves: spectrum, entropies and measurement statistics

Formalization of the computations of Animesh Datta, Anil Shaji, Carlton M. Caves,
*Quantum discord and the power of one qubit*, `arXiv:0709.0548v1` (Phys. Rev. Lett. 100, 050502).

The final state of the DQC1 circuit with a control qubit of purity `α` and a qudit of dimension
`d = 2^n` is `ρ = (1/2d)(|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ I + α|0⟩⟨1| ⊗ U† + α|1⟩⟨0| ⊗ U)` (Eq. (9)), indexed
here by `(control qubit, qudit)`.

## Main results
1. `dqc1State_m`: the matrix of the constructed state is the matrix of Eq. (9).
2. `dqc1State_spectrum`, `dqc1State_entropy`: the eigenvalues are `(1 ± α)/(2d)`, each `d` times
   (Eq. (10)), and `S(ρ) = log d + h₂((1 - α)/2)` (Eq. (11), in nats).
3. `dqc1State_control_m`, `dqc1State_control_entropy`: the control-qubit marginal is
   `(1/2)[[1, α τ*],[α τ, 1]]`, `τ = Tr U / d` (Eq. (12)), with entropy `h₂((1 - α|τ|)/2)` (Eq. (13)).
4. `dqc1State_discord_le_control_entropy`: the discord with the control qubit measured obeys
   `D ≤ S(ρ_M)` (footnote [15]).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.DQC1Discord08

open scoped BigOperators ComplexOrder Matrix

open QatlibQuantumInformation.Papers.DiscordRobust09 QatlibQuantumInformation.Papers.DiscordUpper12

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Auxiliary sums -/

private lemma card_pos {d : Type} [Fintype d] [Nonempty d] : (0 : ℝ) < Fintype.card d := by
  exact_mod_cast Fintype.card_pos_iff.mpr inferInstance

private lemma card_ne_zero {d : Type} [Fintype d] [Nonempty d] : (Fintype.card d : ℝ) ≠ 0 :=
  ne_of_gt card_pos

/-- The eigenvector basis of Eq. (10): columns `(e_k, U e_k)/√2` and `(e_k, -U e_k)/√2`. -/
def dqc1BasisMat (U : Matrix.unitaryGroup d ℂ) : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
  Matrix.of fun (a, i) (b, j) =>
    if a = 0 then (if i = j then (invSqrt2 : ℂ) else 0)
    else (invSqrt2 : ℂ) * (if b = 0 then (1 : ℂ) else -1) * U.val i j

private lemma invSqrt2_star_cplx : star (invSqrt2 : ℂ) = invSqrt2 := by simp

private lemma invSqrt2_sq_cplx : (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [show (invSqrt2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp [invSqrt2], ← mul_inv, one_div, ← h]

private lemma invSqrt2_mul_mul (z : ℂ) : (invSqrt2 : ℂ) * z * (invSqrt2 : ℂ) = z / 2 := by
  rw [show (invSqrt2 : ℂ) * z * (invSqrt2 : ℂ) = ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) * z by ring,
    invSqrt2_sq_cplx]
  ring

private lemma sum_star_mul (U : Matrix.unitaryGroup d ℂ) (k k' : d) :
    ∑ i, star (U.val i k) * U.val i k' = if k = k' then 1 else 0 := by
  have h : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have h2 := congrFun (congrFun h k) k'
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at h2
  exact h2

private lemma sum_mul_star (U : Matrix.unitaryGroup d ℂ) (k k' : d) :
    ∑ i, U.val k i * star (U.val k' i) = if k = k' then 1 else 0 := by
  have h : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  have h2 := congrFun (congrFun h k) k'
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at h2
  exact h2

private lemma sum_delta_star (r : ℂ) (k k' : d) :
    ∑ x, star (if x = k then r else 0) * (if x = k' then r else 0) =
      if k = k' then star r * r else 0 := by
  rw [Finset.sum_eq_single k]
  · by_cases h : k = k'
    · simp [h]
    · simp [h]
  · intro x _ hx; simp [hx]
  · simp

private lemma sum_delta_star' (r : ℂ) (k k' : d) :
    ∑ x, (if k = x then r else 0) * star (if k' = x then r else 0) =
      if k = k' then r * star r else 0 := by
  rw [Finset.sum_eq_single k]
  · by_cases h : k = k'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

private lemma sum_scaled_star (U : Matrix.unitaryGroup d ℂ) (w w' : ℂ) (k k' : d) :
    ∑ x, star (w * U.val x k) * (w' * U.val x k') = star w * w' * (if k = k' then 1 else 0) := by
  have h : ∀ x, star (w * U.val x k) * (w' * U.val x k') =
      (star w * w') * (star (U.val x k) * U.val x k') := by
    intro x; simp only [star_mul]; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.mul_sum, sum_star_mul U]

private lemma sum_scaled_mul_star (U : Matrix.unitaryGroup d ℂ) (w w' : ℂ) (k k' : d) :
    ∑ x, (w * U.val k x) * star (w' * U.val k' x) = w * star w' * (if k = k' then 1 else 0) := by
  have h : ∀ x, (w * U.val k x) * star (w' * U.val k' x) =
      (w * star w') * (U.val k x * star (U.val k' x)) := by
    intro x; simp only [star_mul]; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.mul_sum, sum_mul_star U]

private lemma sum_delta_scaled_star (U : Matrix.unitaryGroup d ℂ) (r w : ℂ) (k k' : d) :
    ∑ x, (if k = x then r else 0) * star (w * U.val k' x) = r * star w * star (U.val k' k) := by
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, star_mul]
    ring
  · intro x _ hx; simp [Ne.symm hx]
  · simp

private lemma sum_scaled_delta_star (U : Matrix.unitaryGroup d ℂ) (w r : ℂ) (k k' : d) :
    ∑ x, (w * U.val k x) * star (if k' = x then r else 0) = w * U.val k k' * star r := by
  rw [Finset.sum_eq_single k']
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

private lemma sum_delta_star_w (r c : ℂ) (k k' : d) :
    ∑ x, (if k = x then r else 0) * c * star (if k' = x then r else 0) =
      c * (r * star r) * (if k = k' then 1 else 0) := by
  have h : (∑ x, (if k = x then r else 0) * c * star (if k' = x then r else 0)) =
      c * ∑ x, (if k = x then r else 0) * star (if k' = x then r else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, sum_delta_star']
  split_ifs <;> ring

private lemma sum_delta_scaled_star_w (U : Matrix.unitaryGroup d ℂ) (r w c : ℂ) (k k' : d) :
    ∑ x, (if k = x then r else 0) * c * star (w * U.val k' x) = c * (r * star w * star (U.val k' k)) := by
  have h : (∑ x, (if k = x then r else 0) * c * star (w * U.val k' x)) =
      c * ∑ x, (if k = x then r else 0) * star (w * U.val k' x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, sum_delta_scaled_star U]

private lemma sum_scaled_delta_star_w (U : Matrix.unitaryGroup d ℂ) (w r c : ℂ) (k k' : d) :
    ∑ x, (w * U.val k x) * c * star (if k' = x then r else 0) = c * (w * U.val k k' * star r) := by
  have h : (∑ x, (w * U.val k x) * c * star (if k' = x then r else 0)) =
      c * ∑ x, (w * U.val k x) * star (if k' = x then r else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, sum_scaled_delta_star U]

private lemma sum_scaled_mul_star_w (U : Matrix.unitaryGroup d ℂ) (w w' c : ℂ) (k k' : d) :
    ∑ x, (w * U.val k x) * c * star (w' * U.val k' x) =
      c * (w * star w') * (if k = k' then 1 else 0) := by
  have h : (∑ x, (w * U.val k x) * c * star (w' * U.val k' x)) =
      c * ∑ x, (w * U.val k x) * star (w' * U.val k' x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, sum_scaled_mul_star U]
  split_ifs <;> ring

/-- The eigenvector basis is unitary. -/
def dqc1Basis (U : Matrix.unitaryGroup d ℂ) : Matrix.unitaryGroup (Fin 2 × d) ℂ :=
  ⟨dqc1BasisMat U, by
    constructor
    · ext ⟨b, k⟩ ⟨b', k'⟩
      show ∑ x : Fin 2 × d, star (dqc1BasisMat U x (b, k)) * dqc1BasisMat U x (b', k') = _
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, dqc1BasisMat, Matrix.of_apply,
        Matrix.one_apply]
      fin_cases b <;> fin_cases b'
      · simp only [Fin.zero_eta, Fin.reduceEq, ite_true, ite_false, true_and,
          Prod.mk.injEq]
        rw [sum_delta_star, sum_scaled_star U (invSqrt2 * 1) (invSqrt2 * 1) k k']
        simp only [invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one]
        split_ifs <;> ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
          false_and, Prod.mk.injEq]
        rw [sum_delta_star, sum_scaled_star U (invSqrt2 * 1) (invSqrt2 * -1) k k']
        simp only [invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one, mul_neg, neg_mul]
        split_ifs <;> ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
          false_and, Prod.mk.injEq]
        rw [sum_delta_star, sum_scaled_star U (invSqrt2 * -1) (invSqrt2 * 1) k k']
        simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one, mul_neg, neg_mul]
        split_ifs <;> ring
      · simp only [Fin.mk_one, Fin.reduceEq, ite_true, ite_false, true_and,
          Prod.mk.injEq]
        rw [sum_delta_star, sum_scaled_star U (invSqrt2 * -1) (invSqrt2 * -1) k k']
        simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one, mul_neg, neg_neg, neg_mul]
        split_ifs <;> ring
    · ext ⟨b, k⟩ ⟨b', k'⟩
      show ∑ x : Fin 2 × d, dqc1BasisMat U (b, k) x * star (dqc1BasisMat U (b', k') x) = _
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, dqc1BasisMat, Matrix.of_apply,
        Matrix.one_apply]
      fin_cases b <;> fin_cases b'
      · simp only [Fin.zero_eta, Fin.reduceEq, ite_true, ite_false, true_and,
          Prod.mk.injEq]
        rw [sum_delta_star']
        simp only [invSqrt2_star_cplx, invSqrt2_sq_cplx,
          ]
        split_ifs <;> ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
          false_and, Prod.mk.injEq]
        rw [sum_delta_scaled_star U invSqrt2 (invSqrt2 * 1) k k',
          sum_delta_scaled_star U invSqrt2 (invSqrt2 * -1) k k']
        simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one, mul_neg, neg_mul]
        ring_nf
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
          false_and, Prod.mk.injEq]
        rw [sum_scaled_delta_star U (invSqrt2 * 1) invSqrt2 k k',
          sum_scaled_delta_star U (invSqrt2 * -1) invSqrt2 k k']
        simp only [invSqrt2_star_cplx,
          mul_one, mul_neg, neg_mul]
        ring_nf
      · simp only [Fin.mk_one, Fin.reduceEq, ite_true, ite_false, true_and,
          Prod.mk.injEq]
        rw [sum_scaled_mul_star U (invSqrt2 * 1) (invSqrt2 * 1) k k',
          sum_scaled_mul_star U (invSqrt2 * -1) (invSqrt2 * -1) k k']
        simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
          mul_one, mul_neg, neg_neg, neg_mul]
        split_ifs <;> ring⟩

/-! ### The state and its spectrum -/

/-- Eigenvalue distribution of the DQC1 state: `(1 ± α)/(2d)`, each with multiplicity `d`. -/
def dqc1Dist [Nonempty d] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : ProbDistribution (Fin 2 × d) :=
  ProbDistribution.mk'
    (fun x : Fin 2 × d => (if x.1 = 0 then 1 + α else 1 - α) / (2 * (Fintype.card d : ℝ)))
    (by
      obtain ⟨h0, h1⟩ := hα
      rintro ⟨b, i⟩
      fin_cases b
      · simp only [Fin.zero_eta, ite_true]
        exact div_nonneg (by linarith) (by positivity)
      · simp only [Fin.mk_one, Fin.reduceEq, ite_false]
        exact div_nonneg (by linarith) (by positivity))
    (by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hcard : (Fintype.card d : ℝ) ≠ 0 := card_ne_zero
      simp only [Fin.reduceEq, ite_true, ite_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring)

omit [DecidableEq d] in
private lemma dqc1Dist_apply [Nonempty d] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 × d) :
    (dqc1Dist α hα x : ℝ) = (if x.1 = 0 then 1 + α else 1 - α) / (2 * (Fintype.card d : ℝ)) := rfl

omit [DecidableEq d] in
private lemma dqc1Dist_prob_apply [Nonempty d] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 × d) :
    ((dqc1Dist α hα).prob x : ℝ) = (if x.1 = 0 then 1 + α else 1 - α) / (2 * (Fintype.card d : ℝ)) := rfl

/-- Matrix of Eq. (9): `(1/2d)(|0><0| ⊗ I + |1><1| ⊗ I + β|0><1| ⊗ U† + β|1><0| ⊗ U)`, with the
coherence `β = α` viewed as a complex scalar. -/
def dqc1Mat (U : Matrix.unitaryGroup d ℂ) (β : ℂ) : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
  Matrix.of fun (a, i) (b, j) =>
    ((if a = b then (1 : ℂ) else 0) * (if i = j then 1 else 0)
      + β * (if a = 0 ∧ b = 1 then 1 else 0) * (U.valᴴ : Matrix d d ℂ) i j
      + β * (if a = 1 ∧ b = 0 then 1 else 0) * U.val i j) / (2 * (Fintype.card d : ℂ))

omit [DecidableEq d] in
private lemma dqc1WeightPlus_cplx (α : ℝ) :
    (RCLike.ofReal (((1 + α) / (2 * (Fintype.card d : ℝ))) : ℝ) : ℂ) =
      (1 + RCLike.ofReal (α : ℝ) : ℂ) / (2 * (Fintype.card d : ℂ)) := by
  simp only [RCLike.ofReal_add, RCLike.ofReal_div, RCLike.ofReal_mul, RCLike.ofReal_ofNat,
    RCLike.ofReal_natCast, RCLike.ofReal_one]

omit [DecidableEq d] in
private lemma dqc1WeightMinus_cplx (α : ℝ) :
    (RCLike.ofReal (((1 - α) / (2 * (Fintype.card d : ℝ))) : ℝ) : ℂ) =
      (1 - RCLike.ofReal (α : ℝ) : ℂ) / (2 * (Fintype.card d : ℂ)) := by
  simp only [RCLike.ofReal_sub, RCLike.ofReal_div, RCLike.ofReal_mul, RCLike.ofReal_ofNat,
    RCLike.ofReal_natCast, RCLike.ofReal_one]

/-- The DQC1 final state of Eq. (9), constructed as the eigenvalue distribution conjugated by
the eigenvector basis. -/
def dqc1State [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    MState (Fin 2 × d) :=
  (MState.ofClassical (dqc1Dist α hα)).uConj (dqc1Basis U)

/-- The matrix of `dqc1State` is the matrix of Eq. (9). -/
theorem dqc1State_m [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (dqc1State U α hα).m = dqc1Mat U (RCLike.ofReal α) := by
  rw [dqc1State]
  show (((MState.ofClassical (dqc1Dist α hα)).M.conj (dqc1Basis U).val).mat) = _
  rw [HermitianMat.conj_apply_mat, MState.coe_ofClassical]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [dqc1Basis, dqc1BasisMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    HermitianMat.diagonal, HermitianMat.mat_mk, Matrix.diagonal_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, dqc1Dist_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false, true_and,
      false_and, dqc1Mat, Matrix.of_apply, one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add,
      dqc1WeightPlus_cplx, dqc1WeightMinus_cplx]
  · rw [sum_delta_star_w, sum_delta_star_w]
    simp only [invSqrt2_star_cplx, invSqrt2_sq_cplx]
    split_ifs <;> ring
  · rw [sum_delta_scaled_star_w U invSqrt2 invSqrt2 _ i j,
      sum_delta_scaled_star_w U invSqrt2 (invSqrt2 * -1) _ i j]
    simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
      mul_one, mul_neg, neg_mul, Matrix.conjTranspose_apply]
    ring
  · rw [sum_scaled_delta_star_w U invSqrt2 invSqrt2 _ i j,
      sum_scaled_delta_star_w U (invSqrt2 * -1) invSqrt2 _ i j]
    simp only [invSqrt2_star_cplx, invSqrt2_mul_mul,
      mul_one, mul_neg, neg_mul]
    ring
  · rw [sum_scaled_mul_star_w U invSqrt2 invSqrt2 _ i j,
      sum_scaled_mul_star_w U (invSqrt2 * -1) (invSqrt2 * -1) _ i j]
    simp only [star_neg, invSqrt2_star_cplx, invSqrt2_sq_cplx,
      mul_one, mul_neg, neg_mul, neg_neg]
    split_ifs <;> ring

/-- **Eq. (10)**. The spectrum of the DQC1 state is that of the diagonal state
`diag((1 + α)/(2d), (1 - α)/(2d))`, i.e. the eigenvalues `(1 ± α)/(2d)` each with multiplicity `d`. -/
theorem dqc1State_spectrum [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (dqc1State U α hα).spectrum = (MState.ofClassical (dqc1Dist α hα)).spectrum := by
  rw [dqc1State, MState.uConj_spectrum_eq]

private lemma binEntNat_one_sub (p : ℝ) : binEntNat (1 - p) = binEntNat p := by
  unfold binEntNat
  rw [sub_sub_cancel, add_comm]

/-- **Eq. (11)**. `S(ρ_{n+1}) = log d + h₂((1 - α)/2)` in nats, i.e. `n + h₂((1-α)/2)` bits
for `d = 2^n`. -/
theorem dqc1State_entropy [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Sᵥₙ (dqc1State U α hα) = Real.log (Fintype.card d) + binEntNat ((1 - α) / 2) := by
  rw [dqc1State]
  show Hₛ ((MState.ofClassical (dqc1Dist α hα)).uConj (dqc1Basis U)).spectrum = _
  rw [MState.uConj_spectrum_eq]
  show Sᵥₙ (MState.ofClassical (dqc1Dist α hα)) = _
  rw [Sᵥₙ_ofClassical]
  have hcard : (0 : ℝ) < Fintype.card d := card_pos
  have hs : Hₛ (dqc1Dist (d := d) α hα) =
      (Fintype.card d : ℝ) * Real.negMulLog (((1 + α) / (2 * (Fintype.card d : ℝ))) : ℝ) +
      (Fintype.card d : ℝ) * Real.negMulLog (((1 - α) / (2 * (Fintype.card d : ℝ))) : ℝ) := by
    unfold Hₛ
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, H₁, dqc1Dist_prob_apply, Fin.reduceEq, ite_true,
      ite_false]
  rw [hs]
  have hp : (1 + α) / (2 * (Fintype.card d : ℝ)) = (1 + α) * (1 / (2 * (Fintype.card d : ℝ))) := by
    ring
  have hm : (1 - α) / (2 * (Fintype.card d : ℝ)) = (1 - α) * (1 / (2 * (Fintype.card d : ℝ))) := by
    ring
  rw [hp, hm, Real.negMulLog_mul, Real.negMulLog_mul]
  have hinv : Real.negMulLog (1 / (2 * (Fintype.card d : ℝ))) =
      (1 / (2 * (Fintype.card d : ℝ))) * Real.log (2 * (Fintype.card d : ℝ)) := by
    simp only [Real.negMulLog_def, one_div, Real.log_inv]
    ring
  rw [hinv]
  have hlog : Real.log (2 * (Fintype.card d : ℝ)) = Real.log 2 + Real.log (Fintype.card d) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hcard)]
  rw [hlog, show (1 - α) / 2 = 1 - (1 + α) / 2 by ring, binEntNat_one_sub]
  have h2c : (2 * (Fintype.card d : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hcard)
  rcases eq_or_lt_of_le hα.2 with h1 | h1
  · subst h1
    simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), binEntNat,
      add_zero, sub_self, zero_mul,
      Real.negMulLog_def, one_div, one_add_one_eq_two, neg_zero, Real.log_zero,
      Real.log_one]
    field_simp [h2c]
    ring
  · have hne1 : (1 + α : ℝ) ≠ 0 := by linarith [hα.1]
    have hne2 : (1 - α : ℝ) ≠ 0 := by linarith
    unfold binEntNat
    simp only [Real.negMulLog_def, one_div]
    rw [show 1 - (1 + α) / 2 = (1 - α) / 2 by ring,
      show Real.log ((1 + α) / 2) = Real.log (1 + α) - Real.log 2 from
        Real.log_div hne1 (by norm_num),
      show Real.log ((1 - α) / 2) = Real.log (1 - α) - Real.log 2 from
        Real.log_div hne2 (by norm_num)]
    field_simp [h2c]
    ring

/-- Control-qubit marginal `ρ_M = (1/2)[[1, β τ*],[β τ, 1]]`, `τ = Tr U / d` (Eq. (12)), with
the coherence `β = α` viewed as a complex scalar. -/
def dqc1ControlMat (U : Matrix.unitaryGroup d ℂ) (β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b =>
    ((if a = b then (1 : ℂ) else 0)
      + β * (if a = 0 ∧ b = 1 then 1 else 0) * star (U.val.trace / (Fintype.card d : ℂ))
      + β * (if a = 1 ∧ b = 0 then 1 else 0) * (U.val.trace / (Fintype.card d : ℂ))) / 2

/-- **Eq. (12)**. The control-qubit marginal of the DQC1 state. -/
theorem dqc1State_control_m [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (dqc1State U α hα).traceRight.m = dqc1ControlMat U (RCLike.ofReal α) := by
  have hcard : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast card_ne_zero
  ext a b
  show ∑ k, (dqc1State U α hα).m (a, k) (b, k) = dqc1ControlMat U (RCLike.ofReal α) a b
  rw [dqc1State_m]
  fin_cases a <;> fin_cases b
  · simp only [dqc1Mat, dqc1ControlMat, Matrix.of_apply, Fin.zero_eta, Fin.reduceEq,
      ite_true, ite_false, true_and, false_and, zero_mul, mul_zero, add_zero,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div, mul_inv]
    have hcc : (Fintype.card d : ℂ) * ((2 : ℂ)⁻¹ * (Fintype.card d : ℂ)⁻¹) =
        ((Fintype.card d : ℂ) * (Fintype.card d : ℂ)⁻¹) * (2 : ℂ)⁻¹ := by ring
    rw [hcc, mul_inv_cancel₀ hcard, one_mul, one_div]
  · simp only [dqc1Mat, dqc1ControlMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ite_true, ite_false, true_and, false_and, mul_one, mul_zero, add_zero, zero_add,
      zero_mul, Matrix.conjTranspose_apply,
      ]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [show (∑ x, RCLike.ofReal α * star (U.val x x) / (2 * (Fintype.card d : ℂ))) =
        (RCLike.ofReal α / (2 * (Fintype.card d : ℂ))) * ∑ x, star (U.val x x) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring]
    have hd : star ((∑ x, U.val x x) / (Fintype.card d : ℂ)) =
        (Fintype.card d : ℂ)⁻¹ * star (∑ x, U.val x x) := by
      simp [div_eq_mul_inv]
      ring
    rw [hd, div_eq_mul_inv, ← star_sum]
    ring
  · simp only [dqc1Mat, dqc1ControlMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ite_true, ite_false, true_and, false_and, mul_one, mul_zero, add_zero, zero_add,
      zero_mul, Matrix.conjTranspose_apply]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [show (∑ x, RCLike.ofReal α * U.val x x / (2 * (Fintype.card d : ℂ))) =
        (RCLike.ofReal α / (2 * (Fintype.card d : ℂ))) * ∑ x, U.val x x from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring]
    ring
  · simp only [dqc1Mat, dqc1ControlMat, Matrix.of_apply, Fin.mk_one, Fin.reduceEq,
      ite_true, ite_false, true_and, false_and, zero_mul, mul_zero, add_zero,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div, mul_inv]
    have hcc : (Fintype.card d : ℂ) * ((2 : ℂ)⁻¹ * (Fintype.card d : ℂ)⁻¹) =
        ((Fintype.card d : ℂ) * (Fintype.card d : ℂ)⁻¹) * (2 : ℂ)⁻¹ := by ring
    rw [hcc, mul_inv_cancel₀ hcard, one_mul, one_div]

private lemma dqc1ControlMat_det_re (U : Matrix.unitaryGroup d ℂ) (α : ℝ) :
    ((dqc1ControlMat U (RCLike.ofReal α)).det).re =
      (1 - (α * ‖U.val.trace / (Fintype.card d : ℂ)‖) ^ 2) / 4 := by
  rw [Matrix.det_fin_two]
  have h00 : dqc1ControlMat U (RCLike.ofReal α) 0 0 = 1 / 2 := by simp [dqc1ControlMat]
  have h11 : dqc1ControlMat U (RCLike.ofReal α) 1 1 = 1 / 2 := by simp [dqc1ControlMat]
  have h01 : dqc1ControlMat U (RCLike.ofReal α) 0 1 =
      RCLike.ofReal α * star (U.val.trace / (Fintype.card d : ℂ)) / 2 := by simp [dqc1ControlMat]
  have h10 : dqc1ControlMat U (RCLike.ofReal α) 1 0 =
      RCLike.ofReal α * (U.val.trace / (Fintype.card d : ℂ)) / 2 := by simp [dqc1ControlMat]
  rw [h00, h11, h01, h10]
  have hprod : RCLike.ofReal α * star (U.val.trace / (Fintype.card d : ℂ)) / 2 *
      (RCLike.ofReal α * (U.val.trace / (Fintype.card d : ℂ)) / 2) =
      RCLike.ofReal (α * α / 4) * (star (U.val.trace / (Fintype.card d : ℂ)) *
        (U.val.trace / (Fintype.card d : ℂ))) := by
    simp only [RCLike.ofReal_mul, RCLike.ofReal_div, RCLike.ofReal_ofNat]
    ring
  rw [hprod, Complex.sub_re]
  have hs : (star (U.val.trace / (Fintype.card d : ℂ)) *
      (U.val.trace / (Fintype.card d : ℂ)) : ℂ) =
      RCLike.ofReal (‖U.val.trace / (Fintype.card d : ℂ)‖ ^ 2) := by
    rw [show (star (U.val.trace / (Fintype.card d : ℂ)) *
        (U.val.trace / (Fintype.card d : ℂ)) : ℂ) =
        starRingEnd ℂ (U.val.trace / (Fintype.card d : ℂ)) * (U.val.trace / (Fintype.card d : ℂ)) from rfl,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rfl
  have hre : (RCLike.ofReal (α * α / 4) * (star (U.val.trace / (Fintype.card d : ℂ)) *
      (U.val.trace / (Fintype.card d : ℂ)) : ℂ)).re = (α * α / 4) * ‖U.val.trace / (Fintype.card d : ℂ)‖ ^ 2 := by
    change (Complex.ofReal (α * α / 4) * (star (U.val.trace / (Fintype.card d : ℂ)) *
      (U.val.trace / (Fintype.card d : ℂ)) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hs]
    rfl
  rw [hre]
  have hsq : α * α = α ^ 2 := by ring
  have hsq' : (α * ‖U.val.trace / (Fintype.card d : ℂ)‖) ^ 2 =
      α ^ 2 * ‖U.val.trace / (Fintype.card d : ℂ)‖ ^ 2 := by ring
  rw [hsq, hsq']
  norm_num [Complex.mul_re]
  ring

/-- **Eq. (13)**. The entropy of the control-qubit marginal is `h₂((1 - α|τ|)/2)`, `τ = Tr U / d`. -/
theorem dqc1State_control_entropy [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Sᵥₙ (dqc1State U α hα).traceRight =
      binEntNat ((1 - α * ‖U.val.trace / (Fintype.card d : ℂ)‖) / 2) := by
  rw [show (1 - α * ‖U.val.trace / (Fintype.card d : ℂ)‖) / 2 =
      1 - (1 + α * ‖U.val.trace / (Fintype.card d : ℂ)‖) / 2 by ring, binEntNat_one_sub]
  exact QatlibQuantumInformation.Papers.XStateDiscord11.Sᵥₙ_fin2_eq_binEntNat_of_det _ (by
    rw [dqc1State_control_m U α hα]; exact dqc1ControlMat_det_re U α)

/-- **Footnote [15]**. The discord of the DQC1 state with the control qubit `M` measured is at most
the entropy of the control-qubit marginal, `D(ρ_M) ≤ H(M)`. The measured system is the second
tensor factor, so the state with the control qubit in the measured slot is `ρ.SWAP`. -/
theorem dqc1State_discord_le_control_entropy [Nonempty d] (U : Matrix.unitaryGroup d ℂ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    quantumDiscord (dqc1State U α hα).SWAP ≤
      binEntNat ((1 - α * ‖U.val.trace / (Fintype.card d : ℂ)‖) / 2) := by
  have hle := quantumDiscord_le_entropy_measured (dqc1State U α hα).SWAP
  rw [MState.traceLeft_SWAP, dqc1State_control_entropy U α hα] at hle
  exact hle

end QatlibQuantumInformation.Papers.DQC1Discord08
