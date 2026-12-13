module

public import QatlibQuantumInformation.Papers.ThermoQFI25.ThermalQFIBounds

open QatlibQuantumInformation.Papers.ThermoQFI25

namespace ThermoQFI25Consumer

/-- Consumer check: QFI chain Eq. (5), Cauchy–Schwarz Eq. (12), and TURs Eqs. (3), (13), (14). -/
example {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (ω w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < spectralUB2 β w) :
    spectralLB β ω w ≤ spectralQFI β ω w ∧
    spectralQFI β ω w ≤ spectralUB1 β ω w ∧
    spectralUB1 β ω w ≤ spectralUB2 β w ∧
    spectralUB1 β ω w ^ 2 = spectralUB2 β w * spectralLB β ω w :=
  let h := spectral_qfi_chain_eq5 hβ ω w hw
  ⟨h.2.2 hpos, h.1, h.2.1, ub1_geometric_mean β ω w hpos.ne'⟩

example {β F dθ dO susc : ℝ} (hβ : 0 < β) (hF : 0 < F) (hdθ : 0 ≤ dθ) (hdO : 0 < dO)
    (hsusc : 0 ≤ susc) (hcr : F⁻¹ ≤ dθ ^ 2) (hub1 : F ≤ β * susc) (hub2 : F ≤ β ^ 2 * dO ^ 2)
    (hlb : susc ^ 2 / dO ^ 2 ≤ F) :
    1 / β ≤ dθ * dO ∧ 1 / β ≤ dθ * (susc * dθ) ∧ (susc * dθ) ^ 2 ≤ (F * dθ ^ 2) * dO ^ 2 :=
  ⟨tur_variance_eq3 hβ hF hdθ hdO.le hcr hub2,
   tur_response_eq13 hβ hF hdθ hcr hub1,
   (indirect_precision_eq14 hF hdθ hdO hsusc hlb).1⟩

end ThermoQFI25Consumer
