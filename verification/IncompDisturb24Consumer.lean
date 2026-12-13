module

import QatlibQuantumInformation.Papers.IncompDisturb24.IncompatibilityVsDisturbance

open QatlibQuantumInformation.Papers.IncompDisturb24

section IncompDisturb24Consumer

example (Θ : CausalOPT)
    {A B C : Θ.Sys} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {AX : X → Θ.Transf A B} {BY : Y → Θ.Transf A C}
    (hBY : Θ.IsTest BY)
    (hnoId : Θ.DoesNotExclude AX (X := X) (Y := PUnit) (fun _ => Θ.idT A)) :
    Θ.DoesNotExclude AX BY :=
  Θ.lemma1_non_exclusion_id_implies_all hBY hnoId

example (Θ : CausalOPT) (hInc : Θ.HasIncompatibility) : Θ.HasIrreversibility :=
  (Θ.incompatibility_implies_irreversibility hInc).1

example :
    (∀ Θ : CausalOPT, Θ.HasIncompatibility → Θ.HasIrreversibility) ∧
    (∃ Θ : CausalOPT, ¬ Θ.HasIncompatibility ∧ Θ.HasIrreversibility) :=
  incompatibility_strictly_stronger_than_disturbance

example (D : ℕ+) (hD : 2 ≤ D.val) :
    MCT.IdentityAtomic [D] :=
  mct_identity_atomic D hD

example (D : ℕ+) (hD : 2 ≤ D.val)
    {X : Type} [Fintype X] (T : X → MCT.Transf [D] [D])
    (hT : MCT.IsTest T) (hNonDisturb : ∑ x : X, T x = MCT.idT [D]) :
    MCT.IsTrivialObs (fun x => MCT.comp (MCT.detEff [D]) (T x)) :=
  mct_no_info_without_disturbance D hD T hT hNonDisturb

example (D : ℕ+) (hD : 2 ≤ D.val) :
    ¬ ∃ (B : MCT.Transf [D] ([D] ++ [D])),
      MCT.IsTest (X := PUnit) (fun _ => B) ∧
      (∀ x y : StateIdx [D],
        ∑ z : StateIdx [D], B x ((splitStateIdx [D] [D]).symm (y, z)) = mctId [D] x y) ∧
      (∀ x z : StateIdx [D],
        ∑ y : StateIdx [D], B x ((splitStateIdx [D] [D]).symm (y, z)) = mctId [D] x z) :=
  mct_no_broadcasting D hD

end IncompDisturb24Consumer
