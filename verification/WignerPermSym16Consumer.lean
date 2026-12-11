module

import QatlibQuantumInformation.Concepts.OperatorFrame.SymmetryOrbits
import QatlibQuantumInformation.Papers.WignerPermSym16.OrbitCommutant
import QatlibQuantumInformation.Papers.WignerPermSym16.WoottersPhasePoint

open QatlibQuantumInformation.Concepts.OperatorFrame
open QatlibQuantumInformation.Papers.WignerPermSym16

example {G d ι : Type*} [Group G] [Fintype G] [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (hd : 2 ≤ Fintype.card d)
    (hdt : DoublyTransitive act) (M : Matrix (d × d) (d × d) ℂ) :
    twoCopyTwirl ρ M = haarTwoCopyTwirl M := by
  have ⟨h12, h23, h34⟩ := theorem1_supersymmetric_iff_unitary_two_design act hd
  exact (h34.mp (h23.mp (h12.mp hdt))) M

example {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d] [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (i₀ : ι) (hcard : 2 ≤ Fintype.card ι)
    (htrans : ∀ i j : ι, ∃ g : G, act.perm g i = j)
    (hdt : DoublyTransitive act) :
    letI : MulAction G ι := act.toMulAction
    Module.finrank ℂ (commutant (restrictRep ρ (MulAction.stabilizer G i₀))) = 2 :=
  (doublyTransitive_iff_stabilizer_commutant_finrank_eq_two act i₀ hcard htrans).mp hdt

example [Fact (Nat.Prime 3)] (μ ν : PhaseSpace 3 1) :
    (phasePointOp 3 1 ⟨1, rfl⟩ μ * phasePointOp 3 1 ⟨1, rfl⟩ ν).trace =
      if μ = ν then (3 : ℂ) else 0 := by
  simpa using trace_phasePointOp_mul 3 1 ⟨1, rfl⟩ μ ν

example [Fact (Nat.Prime 3)] (M : Matrix (Reg 3 1) (Reg 3 1) ℂ) :
    M = ∑ μ : PhaseSpace 3 1,
      ((M * phasePointOp 3 1 ⟨1, rfl⟩ μ).trace / (3 : ℂ)) • phasePointOp 3 1 ⟨1, rfl⟩ μ := by
  simpa using wigner_expansion 3 1 ⟨1, rfl⟩ M

example {S : Type*} [Group S] [Fact (Nat.Prime 3)]
    (B : Module.Basis (PhaseSpace 3 1) ℂ (Matrix (Reg 3 1) (Reg 3 1) ℂ))
    (hHW : ∀ ν μ : PhaseSpace 3 1, unitaryConj (hwDispU 3 1 ⟨1, rfl⟩ ν) (B μ) = B (μ + ν))
    (ρS : S →* Matrix.unitaryGroup (Reg 3 1) ℂ)
    (hstab : B 0 ∈ commutant ρS)
    (hdim2 : Module.finrank ℂ (commutant ρS) = 2)
    (U : Matrix.unitaryGroup (Reg 3 1) ℂ)
    (hU_inv : ∀ μ : PhaseSpace 3 1, unitaryConj U (hwDisp 3 1 μ) = hwDisp 3 1 (-μ))
    (hU_proj : ∀ s : S, ∃ φ : ℂ, unitaryConj (ρS s) U.1 = φ • U.1)
    (htr : (B 0).trace = 1) (hinv : B 0 * B 0 = 1) :
    ∀ μ : PhaseSpace 3 1, B μ = phasePointOp 3 1 ⟨1, rfl⟩ μ := by
  obtain ⟨α, β, hβ, hform⟩ :=
    theorem2_odd_prime_power_uniqueness 3 1 ⟨1, rfl⟩ le_rfl B hHW ρS hstab hdim2 U hU_inv hU_proj
  exact theorem2_odd_prime_power_exact_wootters ⟨1, rfl⟩ le_rfl hβ hform htr hinv

example (B : Module.Basis (Fin 4) ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsEmpty (BasisPermAction qubitCliffordSubgroup.subtype B) :=
  theorem2_qubit_no_clifford_covariant_basis B
