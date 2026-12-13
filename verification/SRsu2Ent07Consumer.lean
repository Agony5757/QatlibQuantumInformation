module

public import QatlibQuantumInformation.Papers.SRsu2Ent07.SRsu2Entanglement

open scoped Matrix
open QatlibQuantumInformation.Papers.SRsu2Ent07

namespace SRsu2Ent07Consumer

/-- Consumer check: Eqs. (9), (12), (14), local phase-shift invariance (15), operational
equivalence (18)–(19), and linear-optical identity (17). -/
example (m : SU2Moments) (p : SU11PTMoments) (hpt : SatisfiesPTIdentities m p)
    (hsrr : SatisfiesSU11SRR p) (φ : ℝ) :
    SatisfiesEq12 m ∧ SatisfiesEq9 (rotatedMoments φ m) :=
  let h12 := eq12_srr_separability m p hpt hsrr
  ⟨h12, (eq19_eq12_equiv_rotated_eq9 m).mp h12 φ⟩

example (θ : ℝ) :
    SatisfiesEq9 (psi2Moments θ) ∧ (¬ SatisfiesEq12 (psi2Moments θ) ↔ Real.sin (2 * θ) ≠ 0) :=
  ⟨psi2_satisfies_eq9 θ, psi2_violates_eq12_iff θ⟩

example {d : Type*} [Fintype d] [DecidableEq d] (Jx Jy : Matrix d d ℂ) :
    Jx * Jy + Jy * Jx =
      ((1 / 4 : ℝ) : ℂ) • (Nminus (Real.pi / 4) Jx Jy * Nminus (Real.pi / 4) Jx Jy -
        Nminus (-(Real.pi / 4)) Jx Jy * Nminus (-(Real.pi / 4)) Jx Jy) :=
  eq17_anticomm_from_beam_splitter Jx Jy

end SRsu2Ent07Consumer
