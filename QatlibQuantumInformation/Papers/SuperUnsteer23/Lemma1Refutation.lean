module

public import QatlibQuantumInformation.Papers.SuperUnsteer23.ArbitraryMUBModels

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Refutation of Lemma 1 and Theorem 1 (Alice-to-Bob), plus deterministic-Alice repair

Formalizes two complementary results for arXiv:2307.09116v4:
1. **Confirmed counterexample to Lemma 1 and the Alice-to-Bob clause of Theorem 1**:
   Under Definition 4 (which explicitly allows arbitrary non-deterministic Alice
   response distributions `p(a|x, λ)`), box (23) admits an exact `d_λ = 2`
   **LHV-LHS** decomposition for **every** qubit MUB pair on Bob's side (including
   the canonical `projH` pair). Furthermore, the two-qubit quantum-classical state
   `ρ = (|00⟩⟨00| + |+1⟩⟨+1|)/2` of Eq. (11) produces an assemblage with a `d_λ = 2`
   LHS decomposition (Eq. (15)) for **every** Alice POVM, so it is never one-sided
   semi-device-independently steerable under Definition 5.
   The proof in Appendix B fails because it assumes every non-deterministic `d_λ = 2`
   model arises by merging disjoint subsets of distinct deterministic strategies in
   a `d_λ = 3` or `4` model, whereas in our model both Alice distributions share
   `P_D^{00}` paired with distinct Bob hidden states.
2. **Repaired restricted Lemma 1**: If Alice's responses are restricted to
   deterministic strategies `P_D^{αβ}(a|x)`, then no `d_λ = 2` LHV-LHV (and hence
   no `d_λ = 2` LHV-LHS) model of box (23) exists.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

open scoped BigOperators Matrix ComplexOrder Kronecker

/-- Explicit `d_λ = 2` LHV-LHS model of box (23) for **every** qubit MUB pair
on Bob's side, with non-deterministic Alice responses `correctedAlice2` and
Bob's hidden states `|↑₀⟩, |↓₀⟩`. -/
def lhvLshModel2_arbitrary_mub (MB : QubitMUBPair) :
    LHVLSHBoxModel box23 MB.toPOVM (Fin 2) where
  prob := ![1 / 2, 1 / 2]
  respA := correctedAlice2
  state := ![mubBasisState MB 0 0, mubBasisState MB 0 1]
  hprob_nonneg ell := by fin_cases ell <;> norm_num
  hprob_sum := by simp [Fin.sum_univ_two]; ring
  hrespA_nonneg ell x a := by
    fin_cases ell <;> fin_cases x <;> fin_cases a <;> norm_num [correctedAlice2, tab4]
  hrespA_sum ell x := by
    fin_cases ell <;> fin_cases x <;>
      norm_num [correctedAlice2, tab4, Fin.sum_univ_two]
  hmodel x y a b := by
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [correctedAlice2, box23, tab4, Fin.sum_univ_two,
        mub_prob_same, mub_prob_zero_in_one] <;> norm_num

/-- Specialization of the `d_λ = 2` LHV-LHS counterexample to the bundled
`LHVLSHModel` structure of `QuantumModel` with canonical Bob projectors `projH`. -/
def lhvLshModel2_canonical : @LHVLSHModel (Fin 2) _ _ box23 (Fin 2) _ where
  prob := ![1 / 2, 1 / 2]
  respA := correctedAlice2
  state := ![mubBasisState canonicalBobMUB 0 0, mubBasisState canonicalBobMUB 0 1]
  proj := projH
  hprob_nonneg ell := by fin_cases ell <;> norm_num
  hprob_sum := by simp [Fin.sum_univ_two]; ring
  hrespA ell x := correctedAlice2_normalized ell x
  hproj y b := ⟨projB_posSemidef y b, by change ∑ b, projB y b = 1; exact projB_sum y⟩
  hmodel x y a b := by
    have h := (lhvLshModel2_arbitrary_mub canonicalBobMUB).hmodel x y a b
    have heff : ∀ ell : Fin 2,
        ((projH y b).mat * (mubBasisState canonicalBobMUB 0 ell).m).trace =
          ((canonicalBobMUB.toPOVM.effect y b).mat *
            (mubBasisState canonicalBobMUB 0 ell).m).trace := by
      intro ell
      change (projB y b * _).trace = _
      rw [← canonicalBobMUB_effect_eq_projB y b]
    have h' : ∑ ell : Fin 2,
        ((![(1 / 2 : ℝ), 1 / 2] ell : ℝ) : ℂ) * ((correctedAlice2 ell x a : ℝ) : ℂ) *
          ((canonicalBobMUB.toPOVM.effect y b).mat *
            (mubBasisState canonicalBobMUB 0 ell).m).trace =
          ((box23 x y a b : ℝ) : ℂ) := by
      simpa [lhvLshModel2_arbitrary_mub, Complex.ofReal_mul, mul_assoc] using h
    simpa [heff] using h'

/-- **Counterexample to Lemma 1 and Theorem 1 (Alice-to-Bob)**: under Definition 4,
box (23) is NOT super-unsteerable from Alice to Bob for any qubit MUB pair `MB`. -/
theorem erratum_lemma1_false_arbitrary_mub (MB : QubitMUBPair) :
    ¬ SuperUnsteerableFromA box23 MB.toPOVM 2 := by
  intro hsup
  exact (hsup 2 le_rfl).false (lhvLshModel2_arbitrary_mub MB)

/-- Direct specialization: `lhvLshModel2_canonical` reproduces all 16 entries of
box (23) with hidden-variable dimension 2 using `projH`. -/
theorem erratum_lemma1_false_canonical (x y a b : Fin 2) :
    ∑ ell : Fin 2, lhvLshModel2_canonical.prob ell * lhvLshModel2_canonical.respA ell x a *
      ((lhvLshModel2_canonical.proj y b).mat * (lhvLshModel2_canonical.state ell).m).trace =
        box23 x y a b :=
  lhvLshModel2_canonical.hmodel x y a b

/-- Exact pinpointing of the Appendix B fallacy: Alice's two non-deterministic
responses in `lhvLshModel2_arbitrary_mub` are `(P_D^{00} + P_D^{10})/2` and
`(P_D^{00} + P_D^{11})/2`, sharing `P_D^{00}` across two distinct Bob hidden
states (`|↑₀⟩` and `|↓₀⟩`). Appendix B's case analysis only merges disjoint
subsets of distinct deterministic strategies. -/
theorem erratum_appendixB_shared_deterministic_strategy (x a : Fin 2) :
    correctedAlice2 0 x a = (respDet 0 0 x a + respDet 1 0 x a) / 2 ∧
      correctedAlice2 1 x a = (respDet 0 0 x a + respDet 1 1 x a) / 2 := by
  fin_cases x <;> fin_cases a <;>
    norm_num [correctedAlice2, respDet, mul2, xor2, tab4]

/-- The pure computational-basis ket `|0⟩` on `ℂ²`. -/
def ketZero : Ket (Fin 2) where
  vec := ![1, 0]
  normalized' := by simp [Fin.sum_univ_two]

/-- The pure computational-basis ket `|1⟩` on `ℂ²`. -/
def ketOne : Ket (Fin 2) where
  vec := ![0, 1]
  normalized' := by simp [Fin.sum_univ_two]

/-- The pure `σ_x = +1` eigenket `|+⟩ = (|0⟩ + |1⟩)/√2` on `ℂ²`. -/
def ketPlus : Ket (Fin 2) where
  vec := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  normalized' := by
    simp [Fin.sum_univ_two, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num

/-- Eq. (11) decomposes as the two-term separable mixture
`ρ = (1/2) |0⟩⟨0| ⊗ |0⟩⟨0| + (1/2) |+⟩⟨+| ⊗ |1⟩⟨1|`. -/
theorem qcState11_eq_two_term_separable :
    qcState11.m =
      (1 / 2 : ℂ) • ((MState.pure ketZero).m ⊗ₖ (MState.pure ketZero).m) +
        (1 / 2 : ℂ) • ((MState.pure ketPlus).m ⊗ₖ (MState.pure ketOne).m) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change rho11Mat (a₁, b₁) (a₂, b₂) = _
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [rho11Mat, ketZero, ketOne, ketPlus, MState.pure_apply, Ket.apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Complex.conj_ofReal] <;>
    ring_nf <;>
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- General structural theorem: every two-term separable two-qubit state
`ρ = p₀ (τ₀ ⊗ σ₀) + p₁ (τ₁ ⊗ σ₁)` induces an assemblage with a `d_λ = 2` LHS
decomposition (Eq. (15)) for **every** Alice POVM `MA`. -/
def twoTermSeparable_assemblageLHS {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (ρ : MState (dA × dB)) (p : Fin 2 → ℝ) (τ : Fin 2 → MState dA) (σB : Fin 2 → MState dB)
    (hp_nonneg : ∀ ell, 0 ≤ p ell) (hp_sum : ∑ ell, p ell = 1)
    (hdecomp : ρ.m = ∑ ell : Fin 2, ((p ell : ℝ) : ℂ) • ((τ ell).m ⊗ₖ (σB ell).m))
    (MA : BinaryPOVM dA) :
    AssemblageLHSModel (quantumAssemblage ρ MA) (Fin 2) where
  prob := p
  respA ell x a := ((MA.effect x a).mat * (τ ell).m).trace.re
  state := σB
  hprob_nonneg := hp_nonneg
  hprob_sum := hp_sum
  hrespA_nonneg ell x a := MA.prob_nonneg (τ ell) x a
  hrespA_sum ell x := MA.prob_sum (τ ell) x
  hmodel x a := by
    ext b₁ b₂
    change partialTraceLeftMul (MA.effect x a).mat ρ.m b₁ b₂ = _
    simp only [partialTraceLeftMul, Matrix.of_apply, hdecomp, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    have hre : ∀ ell : Fin 2,
        ((p ell * ((MA.effect x a).mat * (τ ell).m).trace.re : ℝ) : ℂ) =
          ((p ell : ℝ) : ℂ) * ((MA.effect x a).mat * (τ ell).m).trace := by
      intro ell
      rw [Complex.ofReal_mul, ← trace_hermitian_mul_state_eq_re (MA.effect x a) (τ ell)]
    simp_rw [hre, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    trans ∑ a₁ : dA, ∑ ell : Fin 2, ∑ a₂ : dA,
        (MA.effect x a).mat a₁ a₂ * (((p ell : ℝ) : ℂ) * ((τ ell).m a₂ a₁ * (σB ell).m b₁ b₂))
    · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ell _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => by ring

/-- Stronger refutation of Definition 5 / Observation 1 on Eq. (11): for **every**
Alice POVM `MA`, the assemblage produced from the quantum-classical state
`qcState11` admits a `d_λ = 2` LHS model and is therefore NEVER one-sided
semi-device-independently steerable (`d_A = 2`). -/
theorem erratum_qcState11_not_oneSidedSDISteerable (MA : BinaryPOVM (Fin 2)) :
    ¬ OneSidedSDISteerable (quantumAssemblage qcState11 MA) 2 := by
  intro hst
  have hdecomp : qcState11.m = ∑ ell : Fin 2,
      ((![(1 / 2 : ℝ), 1 / 2] ell : ℝ) : ℂ) •
        ((![MState.pure ketZero, MState.pure ketPlus] ell).m ⊗ₖ
          (![MState.pure ketZero, MState.pure ketOne] ell).m) := by
    rw [Fin.sum_univ_two]
    simpa [Complex.ofReal_div] using qcState11_eq_two_term_separable
  have hm : AssemblageLHSModel (quantumAssemblage qcState11 MA) (Fin 2) :=
    twoTermSeparable_assemblageLHS qcState11 ![1 / 2, 1 / 2]
      ![MState.pure ketZero, MState.pure ketPlus]
      ![MState.pure ketZero, MState.pure ketOne]
      (fun ell => by fin_cases ell <;> norm_num)
      (by simp [Fin.sum_univ_two]; ring)
      hdecomp
      MA
  exact (hst 2 le_rfl).false hm

/-- Consequently, NO pair of measurements `(MA, MB)` on the Eq. (11) state can
ever produce a super-unsteerable correlation box under Definition 4 (`d_A = 2`). -/
theorem erratum_qcState11_never_superUnsteerable
    (MA MB : BinaryPOVM (Fin 2)) :
    ¬ SuperUnsteerableFromA (boxOfAssemblage (quantumAssemblage qcState11 MA) MB) MB 2 := by
  rw [← observation1_iff]
  intro hdet
  exact erratum_qcState11_not_oneSidedSDISteerable MA (hdet (quantumAssemblage qcState11 MA) rfl)

/-- **Repaired restricted Lemma 1**: if Alice's response probabilities are
restricted to deterministic strategies `P_D^{αβ}(a|x)`, then box (23) admits NO
`d_λ = 2` LHV-LHV model (and hence no `d_λ = 2` LHV-LHS model for any Bob
measurement `MB`). -/
theorem repaired_lemma1_deterministic_alice_no_dim2
    (m : LHVModel box23 (Fin 2))
    (hdet : ∀ ell : Fin 2, ∃ α β : Fin 2, m.respA ell = respDet α β) : False := by
  rcases hdet 0 with ⟨α₀, β₀, h0⟩
  rcases hdet 1 with ⟨α₁, β₁, h1⟩
  have heq : ∀ x y a b : Fin 2,
      m.prob 0 * respDet α₀ β₀ x a * m.respB 0 y b +
        m.prob 1 * respDet α₁ β₁ x a * m.respB 1 y b = box23 x y a b := by
    intro x y a b
    have hm := m.hmodel x y a b
    simpa [Fin.sum_univ_two, h0, h1] using hm
  have hp0 := m.hprob_nonneg 0
  have hp1 := m.hprob_nonneg 1
  have hpsum : m.prob 0 + m.prob 1 = 1 := by simpa [Fin.sum_univ_two] using m.hprob_sum
  have hb000 := m.hrespB_nonneg 0 0 0
  have hb001 := m.hrespB_nonneg 0 0 1
  have hb100 := m.hrespB_nonneg 1 0 0
  have hb101 := m.hrespB_nonneg 1 0 1
  have hbsum0 : m.respB 0 0 0 + m.respB 0 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using m.hrespB_sum 0 0
  have hbsum1 : m.respB 1 0 0 + m.respB 1 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using m.hrespB_sum 1 0
  have h0000 := heq 0 0 0 0
  have h0001 := heq 0 0 0 1
  have h0010 := heq 0 0 1 0
  have h0011 := heq 0 0 1 1
  have h1000 := heq 1 0 0 0
  have h1001 := heq 1 0 0 1
  have h1010 := heq 1 0 1 0
  have h1011 := heq 1 0 1 1
  fin_cases α₀ <;> fin_cases β₀ <;> fin_cases α₁ <;> fin_cases β₁ <;>
    simp [respDet, mul2, xor2, box23, tab4] at h0000 h0001 h0010 h0011 h1000 h1001 h1010 h1011 <;>
    nlinarith

/-- Corollary: no `d_λ = 2` LHV-LHS model of box (23) exists if Alice's
responses are restricted to deterministic strategies. -/
theorem repaired_lemma1_deterministic_alice_no_dim2_lhvlsh
    {dB : Type*} [Fintype dB] [DecidableEq dB] (MB : BinaryPOVM dB)
    (m : LHVLSHBoxModel box23 MB (Fin 2))
    (hdet : ∀ ell : Fin 2, ∃ α β : Fin 2, m.respA ell = respDet α β) : False :=
  repaired_lemma1_deterministic_alice_no_dim2 m.toLHVModel hdet

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
