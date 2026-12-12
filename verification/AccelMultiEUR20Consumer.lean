module

public import QatlibQuantumInformation.Papers.AccelMultiEUR20.AcceleratedMultipleEUR

@[expose] public section

open QatlibQuantumInformation.Papers.AccelMultiEUR20

section AccelMultiEUR20Consumer

/-- Ordinary consumer verifying the Joint Entropy Theorem (App. A Eq. A3), Eq. (28) multiple
Holevo QMA-EUR, Eq. (29) tripartite Holevo EUR, and invariance of the gap under arbitrary local
CPTP acceleration channels on the quantum memories. -/
theorem consumer_holevo_multiple_eur_and_invariance
    {N : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
    (sc : MultipartiteMemoryScenario N dA)
    (dE' : Fin N → Type) [∀ i, Fintype (dE' i)] [∀ i, DecidableEq (dE' i)]
    (Λ : ∀ i : Fin N, CPTPMap (sc.dE i) (dE' i))
    {B : ℝ} (hB : B ≤ ∑ i : Fin N, shannonBits (sc.p i)) :
    (B - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i) ≤
      ∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i)) ∧
    ((∑ i : Fin N, condEntropyBits (sc.p i) (fun j => Λ i (sc.σ i j))) -
      (B - ∑ i : Fin N, holevoBits (sc.p i) (fun j => Λ i (sc.σ i j))) =
      (∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i)) -
        (B - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i))) :=
  ⟨theorem_eq28_multiple_qma_eur sc hB,
   local_memory_channels_preserve_gap sc dE' Λ B⟩

/-- Ordinary consumer verifying the Sec. IV accelerated W-state post-measurement matrix minimal
polynomial (Eqs. 32, 34a–b) and constant 1-bit uncertainty–bound gap. -/
theorem consumer_wstate_spectrum_and_gap (fbar : ℝ) (F : ℂ) :
    (rhoSigmaXCMat fbar F - (wStateEigLow fbar F : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
      (rhoSigmaXCMat fbar F - (wStateEigHigh fbar F : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 0 ∧
    (wStateEigLow fbar F + wStateEigHigh fbar F = 1 / 2) :=
  ⟨rhoSigmaXC_minimal_poly fbar F, (rhoSigmaXC_eigenvalue_vieta fbar F).1⟩

end AccelMultiEUR20Consumer

end
