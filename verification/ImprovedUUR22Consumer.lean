module

public import QatlibQuantumInformation.Papers.ImprovedUUR22.ImprovedUnitaryUR

open scoped Matrix
open QatlibQuantumInformation.Papers.ImprovedUUR22

namespace ImprovedUUR22Consumer

/-- Consumer check: Theorem 1 (Eq. 7) & Theorem 2 (Eqs. 9–10) + symmetry `K̃_m = K̃_{n - m}`. -/
example {n m : ℕ} (hm : m ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B‖ ^ 2 ≤ K_m m ψ A B ∧
    K_m m ψ A B ≤ K_tilde_m m ψ A B ∧
    K_tilde_m m ψ A B = K_tilde_m (n - m) ψ A B ∧
    K_tilde ψ A B ≤ pureVar ψ A * pureVar ψ B := by
  have h2 := theorem2_perm_symm_uur_eq9 hm hv0 hv1 ψ A B
  exact ⟨h2.1, h2.2.1, K_tilde_m_symm hm ψ A B, h2.2.2.2.1⟩

/-- Consumer check: Lemma 1 (Pure State Lemma — product & sum forms, Eqs. 15–17). -/
example {n : ℕ} (hn : 0 < n) {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ u : PureState n, pureVar u A * pureVar u B ≤ mixedVar ρ A * mixedVar ρ B) ∧
    (∃ v : PureState n, pureVar v A + pureVar v B ≤ mixedVar ρ A + mixedVar ρ B) :=
  ⟨lemma1_pure_state_product_eq15 hn hρ A B, lemma1_pure_state_sum_eq16 hn hρ A B⟩

/-- Consumer check: Propositions 1–2 (Eqs. 23–24) and Theorem 3 (Eq. 25). -/
example {n l m : ℕ} (hl : 2 ≤ l) (hm : m ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ψ : PureState n) (A B C : Matrix (Fin n) (Fin n) ℂ)
    (As : Fin l → Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (K_m_v m v ψ A B * K_m_v m v ψ A C * K_m_v m v ψ B C) ≤
      pureVar ψ A * pureVar ψ B * pureVar ψ C ∧
    Real.sqrt (K_tilde_m m ψ A B * K_tilde_m m ψ A C * K_tilde_m m ψ B C) ≤
      pureVar ψ A * pureVar ψ B * pureVar ψ C ∧
    (∏ p ∈ strictPairs l, K_tilde_m m ψ (As p.1) (As p.2)) ^ ((1 : ℝ) / (l - 1 : ℕ)) ≤
      ∏ i : Fin l, pureVar ψ (As i) :=
  ⟨(prop1_three_unitary_uur_eq23 m hv0 hv1 ψ A B C).2,
   prop2_three_unitary_perm_uur_eq24 hm ψ A B C,
   theorem3_multi_unitary_perm_uur_eq25 hl hm ψ As⟩

end ImprovedUUR22Consumer
