module

public import QatlibQuantumInformation.Papers.SuperUnsteer23.Eq14Counterexample

@[expose] public section

set_option autoImplicit false

/-!
# A corrected dimension-two LHV-LHV model for box (23)

The printed Eq. (14) fails, but box (23) nevertheless has the following exact
LHV-LHV decomposition with two equally weighted hidden variables. Both parties'
response probabilities are arbitrary distributions, as permitted by Definition
3. This certificate concerns superlocality and does not decide Lemma 1 or the
existence of a reverse LHS-LHV model.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

/-- Alice's corrected response tables, giving `P(a|x,λ)`. -/
def correctedAlice2 : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![tab4 1 0 (1 / 2) (1 / 2),
    tab4 (1 / 2) (1 / 2) 1 0]

/-- Bob's corrected response tables, giving `P(b|y,λ)`. -/
def correctedBob2 : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![tab4 1 0 (1 / 2) (1 / 2),
    tab4 0 1 (1 / 2) (1 / 2)]

/-- The corrected equally weighted dimension-two LHV-LHV decomposition. -/
def correctedLHV2 : Box := fun x y a b =>
  (1 / 2) * correctedAlice2 0 x a * correctedBob2 0 y b +
    (1 / 2) * correctedAlice2 1 x a * correctedBob2 1 y b

/-- Alice's corrected responses are normalized probability distributions. -/
theorem correctedAlice2_normalized (ell x : Fin 2) :
    0 ≤ correctedAlice2 ell x 0 ∧
      correctedAlice2 ell x 0 + correctedAlice2 ell x 1 = 1 := by
  fin_cases ell <;> fin_cases x <;> simp [correctedAlice2, tab4] <;> norm_num

/-- Bob's corrected responses are normalized probability distributions. -/
theorem correctedBob2_normalized (ell y : Fin 2) :
    0 ≤ correctedBob2 ell y 0 ∧
      correctedBob2 ell y 0 + correctedBob2 ell y 1 = 1 := by
  fin_cases ell <;> fin_cases y <;> simp [correctedBob2, tab4] <;> norm_num

/-- The corrected dimension-two LHV-LHV model reproduces every entry of box
(23), so the box is not superlocal under Definition 3. -/
theorem correctedLHV2_reproduces : correctedLHV2 = box23 := by
  funext x y a b
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    norm_num [correctedLHV2, correctedAlice2, correctedBob2, box23, tab4]

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
