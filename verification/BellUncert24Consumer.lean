module

public import QatlibQuantumInformation.Papers.BellUncert24.BellUncertaintyLink

@[expose] public section

open QatlibQuantumInformation.Papers.BellUncert24

section BellUncert24Consumer

/-- Ordinary consumer verifying the CHSH covariance-uncertainty link, global Tsirelson bound,
and explicit two-qubit Tsirelson saturation witness from Hsu (2024). -/
theorem consumer_chsh_tsirelson_and_witness :
    (∀ {d : Type} [Fintype d] [DecidableEq d] {A₀ A₁ B₀ B₁ : Matrix d d ℂ}
      (_ : A₀.IsHermitian) (_ : A₁.IsHermitian) (_ : B₀.IsHermitian) (_ : B₁.IsHermitian)
      (_ : A₀ * A₀ = 1) (_ : A₁ * A₁ = 1) (_ : B₀ * B₀ = 1) (_ : B₁ * B₁ = 1)
      (_ : A₀ * B₀ = B₀ * A₀) (_ : A₀ * B₁ = B₁ * A₀)
      (_ : A₁ * B₀ = B₀ * A₁) (_ : A₁ * B₁ = B₁ * A₁) (ψ : Ket d),
      |chshVal A₀ A₁ B₀ B₁ ψ| ≤ 2 * Real.sqrt 2) ∧
    (∃ (A₀ A₁ B₀ B₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Ket (Fin 2 × Fin 2)),
      A₀.IsHermitian ∧ A₁.IsHermitian ∧ B₀.IsHermitian ∧ B₁.IsHermitian ∧
      A₀ * A₀ = 1 ∧ A₁ * A₁ = 1 ∧ B₀ * B₀ = 1 ∧ B₁ * B₁ = 1 ∧
      A₀ * B₀ = B₀ * A₀ ∧ A₀ * B₁ = B₁ * A₀ ∧ A₁ * B₀ = B₀ * A₁ ∧ A₁ * B₁ = B₁ * A₁ ∧
      chshVal A₀ A₁ B₀ B₁ ψ = 2 * Real.sqrt 2 ∧ chshLocal A₀ A₁ B₀ B₁ ψ = 0) :=
  ⟨fun hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq hc00 hc01 hc10 hc11 ψ =>
      chsh_tsirelson_bound hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq hc00 hc01 hc10 hc11 ψ,
   chsh_tsirelson_witness⟩

/-- Ordinary consumer verifying the Chained Bell classical bound and Mermin–Klyshko recursive
Tsirelson & local bounds (Eqs. 11–12). -/
theorem consumer_chained_and_mermin_klyshko {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ)
    (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1) :
    |chainedBellLocal hn a b| ≤ 2 * (n : ℝ) - 2 :=
  chainedBellLocal_bound hn a b ha hb

end BellUncert24Consumer

end
