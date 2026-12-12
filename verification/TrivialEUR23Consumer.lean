module

public import QatlibQuantumInformation.Papers.TrivialEUR23.TrivialOverlapEUR

@[expose] public section

open QatlibQuantumInformation.Papers.TrivialEUR23

namespace TrivialEUR23Consumer

theorem consumer_theorem3_and_corollary3_1 {P : ℕ} (hP : 0 < P)
    (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) :
    povmOverlap hP w₀ hw = 1 ∧
    -Real.logb 2 (povmOverlap hP w₀ hw) = 0 ∧
    ∀ (n : ℕ) (hQ : ℝ), 0 ≤ hQ →
      (n : ℝ) * (-Real.logb 2 (povmOverlap hP w₀ hw)) - 2 * (n : ℝ) * hQ ≤ 0 :=
  ⟨(theorem3_povm_overlap_eq_one hP w₀ hw).2.2.2,
   (corollary3_1_trivial_eur_bound hP w₀ hw).1,
   (corollary3_1_trivial_eur_bound hP w₀ hw).2⟩

theorem consumer_gram_and_eigenvalues {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ)
    (hw : vecNormSq w₀ = 1) (b : Fin P) :
    opNormSq ((qwProjW0 w₀).mat * (qwProjZ b).mat) = posProb w₀ b ∧
    opNormSq ((qwProjW1 w₀).mat * (qwProjZ b).mat) = 1 :=
  ⟨(eq34_36_A_gram_and_opNormSq w₀ hw b).2,
   (eq39_45_B_gram_eigenvalues_and_opNormSq w₀ hw b).2.2⟩

end TrivialEUR23Consumer
