module

import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance
import QatlibQuantumInformation.Papers.SumUncertWeak26.SumAndReverseUR

open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.SumUncertWeak26

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (φ : H) :
    (variance A φ + variance B φ) ^ 2 ≤
      (stdDev (A - B) φ * stdDev (A + B) φ) ^ 2 + 4 * ‖qCorr A B φ‖ ^ 2 :=
  urbanowski_reverse_ur_corr A B φ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (φ : H) :
    (stdDev A φ) ^ 4 + (stdDev B φ) ^ 4 ≤
      (stdDev (A - B) φ * stdDev (A + B) φ) ^ 2 + 2 * variance A φ * variance B φ :=
  urbanowski_reverse_ur_fourth A B φ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {φ : H} (hA : 0 < stdDev A φ) (hB : 0 < stdDev B φ)
    (hdenom : qCov A B φ < stdDev A φ * stdDev B φ) :
    variance A φ + variance B φ ≤
      2 * variance (A - B) φ / (1 - qCov A B φ / (stdDev A φ * stdDev B φ)) -
        2 * stdDev A φ * stdDev B φ :=
  mondal_bagchi_pati_reverse_ur hA hB hdenom

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (φ : H) :
    variance A φ + variance B φ =
      (1 / 2 : ℝ) * (variance (A + B) φ + variance (A - B) φ) :=
  variance_parallelogram_eq A B φ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (φ : H) :
    |qCov A B φ| ≤ stdDev A φ * stdDev B φ :=
  (schrodinger_robertson_dominates_stronger_sum A B φ).1
