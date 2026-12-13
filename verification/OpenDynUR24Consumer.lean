module

import QatlibQuantumInformation.Papers.OpenDynUR24.OpenDynUncertainty

open QatlibQuantumInformation.Papers.OpenDynUR24

section OpenDynUR24Consumer

variable {d : Type} [Fintype d] [DecidableEq d]

example {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : d → ℂ} (hψ : IsUnitKet ψ) :
    (expVal (antiComm A B) ψ / 2 - expVal A ψ * expVal B ψ) ^ 2 +
      ‖expValC (comm A B) ψ‖ ^ 2 / 4 ≤ variance A ψ * variance B ψ :=
  robertson_schrodinger_eq36 hA hB hψ

example {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ ψ_perp : d → ℂ} (hψ : IsUnitKet ψ) (hperp : IsUnitKet ψ_perp)
    (horth : ketInner ψ ψ_perp = 0) :
    (Complex.I * expValC (comm A B) ψ).re +
      ‖ketInner ψ ((A + ((1 : ℂ) * Complex.I) • B).mulVec ψ_perp)‖ ^ 2 ≤
      variance A ψ + variance B ψ := by
  simpa using maccone_pati_sum_eq21 hA hB hψ hperp horth (s := 1) (by norm_num)

example (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    (dC : ℝ) (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC) :
    m.t ^ 2 * dC ^ 2 ≤ m.B * variance C m.Ψ :=
  (robertson_tur_eq18 m hC dC hEhrenfest).1

example (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    (dC antiTerm meanH : ℝ)
    (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC)
    (hAnti : expVal (antiComm C m.H) m.Ψ = 2 * antiTerm / m.t)
    (hMeanH : expVal m.H m.Ψ = meanH / m.t) :
    4 * (antiTerm - expVal C m.Ψ * meanH) ^ 2 + m.t ^ 2 * dC ^ 2 ≤ m.B * variance C m.Ψ :=
  (robertson_schrodinger_tur_eq38_eq40 m hC dC antiTerm meanH hEhrenfest hAnti hMeanH).1

example {τ σH : ℝ} (hτ : 0 ≤ τ) (hσH : 0 < σH)
    (hQSL : Real.pi / 2 ≤ ∫ t in (0 : ℝ)..τ, Real.sqrt (4 * t ^ 2 * σH ^ 2) / (2 * t)) :
    Real.pi / (2 * σH) ≤ τ :=
  (closed_limit_mandelstam_tamm_eq2_eq44 hτ hσH.le hQSL).2 rfl hσH

end OpenDynUR24Consumer
