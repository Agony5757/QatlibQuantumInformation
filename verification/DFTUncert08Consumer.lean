module

public import QatlibQuantumInformation.Papers.DFTUncert08.DFTUncertainty

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.DFTUncert08
open scoped Matrix

noncomputable section

/-- Ordinary downstream consumer calling Massar–Spindel Theorem 1 Eq. (19) on any Hilbert space. -/
theorem consumer_weyl_ur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    {Φ : ℝ} (hΦ0 : 0 ≤ Φ) (hΦpi : Φ < Real.pi)
    (hWeyl : U.comp V = Complex.exp (Complex.I * (Φ : ℂ)) • (V.comp U))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    let A := Real.tan (Φ / 2)
    A ^ 2 ≤ (1 + 2 * A) * unitaryDisp U ψ * unitaryDisp V ψ +
      A ^ 2 * (unitaryDisp U ψ + unitaryDisp V ψ) :=
  theorem1_weyl_unitary_ur hU hV hΦ0 hΦpi hWeyl hψ

/-- Ordinary downstream consumer calling the `Φ = π` Pauli anticommuting limit Eq. (4). -/
theorem consumer_pauli_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    (hanti : U.comp V = -(V.comp U))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    1 ≤ unitaryDisp U ψ + unitaryDisp V ψ :=
  pauli_anticommuting_limit_eq4 hU hV hanti hψ

/-- Ordinary downstream consumer exercising the `d = 4` DFT clock/shift/parity algebra and basis
eigenstate saturation. -/
theorem consumer_dft4_algebra_and_saturation (θ : ℝ) :
    ((dftU 4)ᴴ * dftU 4 = 1 ∧ (dftV 4)ᴴ * dftV 4 = 1 ∧
      dftU 4 * dftV 4 = dftOmega 4 • (dftV 4 * dftU 4) ∧
      dftP 4 * dftP 4 = 1 ∧ (dftP 4)ᴴ = dftP 4 ∧
      dftP 4 * dftU 4 * dftP 4 = (dftU 4)ᴴ ∧
      dftP 4 * dftV 4 * dftP 4 = (dftV 4)ᴴ ∧
      dftP 4 * harperH 4 θ = harperH 4 θ * dftP 4) ∧
    (let e : ZMod 4 → ℂ := fun j => if j = (0 : ZMod 4) then 1 else 0
     let expU : ℂ := ∑ j : ZMod 4, star (e j) * ((dftU 4).mulVec e j)
     let expV : ℂ := ∑ j : ZMod 4, star (e j) * ((dftV 4).mulVec e j)
     1 - ‖expU‖ ^ 2 = 0 ∧ 1 - ‖expV‖ ^ 2 = 1) :=
  ⟨dft_weyl_and_parity_relations 4 θ, dft_basis_state_saturation 4 (by decide) 0⟩

/-- Ordinary downstream consumer calling both the corrected Appendix A Lemma 1 bound and the
explicit `d = 2` counterexample to the printed `δ² + 2ε` bound. -/
theorem consumer_appendixA_lemma1_and_erratum :
    (let ψ : ZMod 2 → ℂ := fun j =>
       if j = 0 then ((Real.sqrt (3 / 4) : ℝ) : ℂ) else ((Real.sqrt (1 / 4) : ℝ) : ℂ)
     let expU : ℂ := ∑ j : ZMod 2, star (ψ j) * ((dftU 2).mulVec ψ j)
     (∑ j : ZMod 2, ‖ψ j‖ ^ 2 = 1) ∧
     (1 - (1 / 4 : ℝ) ≤ ‖ψ 0‖ ^ 2) ∧
     ((0 : ℝ) ^ 2 + 2 * (1 / 4 : ℝ) < 1 - ‖expU‖ ^ 2)) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (p θ : ι → ℝ) (I : Finset ι) {δ ε : ℝ},
      (∀ j, 0 ≤ p j) → (∑ j : ι, p j = 1) → 0 ≤ δ → δ ≤ Real.pi / 2 → 0 ≤ ε →
      (∀ j ∈ I, |θ j| ≤ δ) → (1 - ε ≤ ∑ j ∈ I, p j) →
      1 - ‖∑ j : ι, (p j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤
        Real.sin δ ^ 2 + 4 * ε ∧ Real.sin δ ^ 2 + 4 * ε ≤ δ ^ 2 + 4 * ε :=
  ⟨erratum_appendixA_lemma1_counterexample, fun {_ _ _} p θ I {_ _} hp hsum hδ0 hδpi hε0 hangle hloc =>
    appendixA_lemma1_corrected p θ I hp hsum hδ0 hδpi hε0 hangle hloc⟩

end
