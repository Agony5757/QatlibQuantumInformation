module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The reproduction failure in Eq. (14) of arXiv:2307.09116v4

This module evaluates the response tables printed in the claimed LHS-LHV model
(14). At `(x,y,a,b) = (0,0,0,1)`, the model assigns probability zero while box
(23) assigns `1/4`. The check concerns the printed certificate and leaves Lemma
1 and the existence of a corrected model as separate questions.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

/-- A two-by-two table of real numbers. -/
def tab4 (c₀ c₁ c₂ c₃ : ℝ) (i j : Fin 2) : ℝ :=
  (!![c₀, c₁; c₂, c₃] : Matrix (Fin 2) (Fin 2) ℝ) i j

/-- A binary-input, binary-output correlation box. -/
def Box : Type := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

/-- Box (23), also printed as Eq. (12) earlier in the paper. -/
def box23 : Box := fun x y a b =>
  tab4 (tab4 (1 / 2) (1 / 4) 0 (1 / 4) a b) (tab4 (3 / 8) (3 / 8) (1 / 8) (1 / 8) a b)
    (tab4 (1 / 4) (1 / 2) (1 / 4) 0 a b) (tab4 (3 / 8) (3 / 8) (1 / 8) (1 / 8) a b) x y

/-- Binary product. -/
def mul2 (u v : Fin 2) : Fin 2 := if u = 1 ∧ v = 1 then 1 else 0

/-- Binary exclusive or. -/
def xor2 (u v : Fin 2) : Fin 2 := if u = v then 0 else 1

/-- The deterministic response `P_D^{γε}(b|y)`. -/
def respDet (γ ε : Fin 2) : Fin 2 → Fin 2 → ℝ := fun y b =>
  if b = xor2 (mul2 γ y) ε then 1 else 0

/-- Alice's two response tables in Eq. (14). -/
def alice14 : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![tab4 1 0 (1 / 2) (1 / 2), tab4 0 1 (1 / 2) (1 / 2)]

/-- Bob's two averaged deterministic response tables in Eq. (14). -/
def bob14 : Fin 2 → Fin 2 → Fin 2 → ℝ := fun ell =>
  if ell = 0 then fun y b => (respDet 0 0 y b + respDet 1 0 y b) / 2
  else fun y b => (respDet 0 0 y b + respDet 1 1 y b) / 2

/-- The joint probability assigned by the printed Eq. (14), with `p(0)=p(1)=1/2`. -/
def printed14 : Box := fun x y a b =>
  (1 / 2) * alice14 0 x a * bob14 0 y b + (1 / 2) * alice14 1 x a * bob14 1 y b

/-- Alice's printed response tables are normalized probability distributions. -/
theorem alice14_normalized (ell x : Fin 2) :
    0 ≤ alice14 ell x 0 ∧ alice14 ell x 0 + alice14 ell x 1 = 1 := by
  fin_cases ell <;> fin_cases x <;> simp [alice14, tab4] <;> ring

/-- Bob's printed response tables are normalized probability distributions. -/
theorem bob14_normalized (ell y : Fin 2) :
    0 ≤ bob14 ell y 0 ∧ bob14 ell y 0 + bob14 ell y 1 = 1 := by
  fin_cases ell <;> fin_cases y <;> simp [bob14, respDet, mul2, xor2] <;> ring

/-- The printed Eq. (14) assigns zero to `P(01|00)`, whereas box (23) assigns
`1/4`; hence the displayed model does not reproduce its target. -/
theorem erratum_eq14_P01_mismatch :
    printed14 0 0 0 1 = 0 ∧ box23 0 0 0 1 = 1 / 4 := by
  norm_num [printed14, alice14, bob14, respDet, mul2, xor2, box23, tab4]

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
