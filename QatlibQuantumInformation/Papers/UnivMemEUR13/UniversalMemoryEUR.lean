module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Universal Memory-Assisted Entropic Uncertainty Relation

Formalization of Sections 1–2 (Eqs. (2)–(4), (6)–(12), and Section 2.1.1–2.1.2 Werner-state
comparisons) of:
Z.-H. Ma, C.-M. Yao, Z.-H. Chen, S. Severini, and A. Serafini,
*A universal, memory-assisted entropic uncertainty relation*,
arXiv:1302.1011v1 (2013).

## Formalized Results

1. **Lemma 1 (Eqs. (6)–(9))** (`povm_shannonNat_ge_entropy_add_log_inv_c`,
   `lemma1_povm_eur_nat_eq6_8`, `lemma1_povm_eur_bits_eq6_8`, `lemma1_nondegenerate_bits_eq9`):
   proved unconditionally from first principles using the spectral decomposition of `ρ` and
   concavity of `Real.negMulLog`, yielding `H(X) ≥ log(1 / c(X)) + S(ρ)` and
   `H(X) + H(Z) ≥ log(1 / c(X)) + log(1 / c(Z)) + 2 S(ρ)` (and `H(X) + H(Z) ≥ 2 S(ρ)` when
   `c(X), c(Z) ≤ 1`).
2. **Post-Measurement Conditional Entropy Identity (Eq. (11))** (`measCondEntropyNat_eq_shannon_sub_holevo_eq11`):
   `S(X|B) = H(X) - I(ρ_{AB} | {X_j}) = H(X) + ∑_j p_j S(ρ_{B|j}) - S(ρ_B)`, derived by
   reusing `DiscordUpper12.qMutualInfo_qcState_eq_povmHolevo` on the subsystem-swapped state.
3. **Theorem 1 (Eqs. (10), (12))** (`theorem1_general_povm_universal_eur_nat`,
   `theorem1_universal_memory_eur_nat_eq10`, `theorem1_universal_memory_eur_bits_eq10`):
   for any bipartite state `ρ_{AB}` and any two non-degenerate projective (or trace-≤-1) POVMs
   `X, Z` on subsystem `A`,
   `S(X|B) + S(Z|B) ≥ 2 S(A|B) + 2 D_A(ρ_{AB})` (in both nats and bits), together with the
   general-POVM form including `log(1/c(X)) + log(1/c(Z))`.
4. **Two-Qubit & Two-Qutrit Werner State Comparisons (Secs. 2.1.1–2.1.2)**
   (`werner2_univBound_ge_bertaBound`, `werner2_univBound_gt_bertaBound`,
   `werner3_univBound_gt_patiBound`):
   strict analytic dominance of the universal bound (10) over Berta et al.'s bound (1) on
   two-qubit Werner states for every `f ∈ (0, 1)` (and over Pati et al.'s bound (5) by `log₂ 3`
   on two-qutrit Werner states). Note: on p. 5 of the paper, the displayed label `2 D_A(ρ_AB)`
   omits the `2 S(A|B) +` term, whereas the right-hand side `2 - (1-f) log₂(1-f) - (1+f) log₂(1+f)`
   is the exact value of `2 S(A|B) + 2 D_A(ρ_AB)`.
-/

namespace QatlibQuantumInformation.Papers.UnivMemEUR13

noncomputable section

open BigOperators ComplexOrder Matrix
open QatlibQuantumInformation.Papers.DiscordUpper12

section Definitions

variable {d dA dB X : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X]

/-- Swap subsystems `A` and `B` of a bipartite state `ρ_{AB} : MState (dA × dB)` to obtain
`ρ_{BA} : MState (dB × dA)`, enabling reuse of `DiscordUpper12`'s right-subsystem measurement
and quantum discord infrastructure for measurements on subsystem `A`. -/
def swapState (ρ : MState (dA × dB)) : MState (dB × dA) :=
  ρ.relabel (Equiv.prodComm dB dA)

/-- Shannon entropy `H_nat(p) = ∑_x (-p_x ln p_x)` in nats. -/
def shannonNat (p : ProbDistribution X) : ℝ :=
  ∑ x : X, Real.negMulLog (p x : ℝ)

/-- Shannon entropy `H(p) = H_nat(p) / ln 2` in bits (`log₂`). -/
def shannonBits (p : ProbDistribution X) : ℝ :=
  shannonNat p / Real.log 2

/-- Maximum effect trace `c(Λ) := max_x Tr(Λ_x)` of a finite POVM `Λ` (Lemma 1, Eq. (6)). -/
def povmMaxTrace [Nonempty X] (Λ : POVM X d) : ℝ :=
  (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x => (Λ.mats x).trace)

/-- Quantum conditional entropy `S(A|B) = S(ρ_{AB}) - S(ρ_B)` in nats (Sec. 1). -/
def qCondEntropyNat (ρ : MState (dA × dB)) : ℝ :=
  Sᵥₙ ρ - Sᵥₙ ρ.traceLeft

/-- Quantum conditional entropy `S(A|B)` in bits (`log₂`). -/
def qCondEntropyBits (ρ : MState (dA × dB)) : ℝ :=
  qCondEntropyNat ρ / Real.log 2

/-- `A`-side classical correlation `J_A(ρ_{AB})` in nats (Eq. (3)). -/
def classicalCorrA (ρ : MState (dA × dB)) : ℝ :=
  DiscordUpper12.classicalCorr (swapState ρ)

/-- `A`-side classical correlation `J_A(ρ_{AB})` in bits (`log₂`). -/
def classicalCorrABits (ρ : MState (dA × dB)) : ℝ :=
  classicalCorrA ρ / Real.log 2

/-- `A`-side quantum discord `D_A(ρ_{AB}) = I(A:B) - J_A(ρ_{AB})` in nats (Eq. (4)). -/
def quantumDiscordA (ρ : MState (dA × dB)) : ℝ :=
  DiscordUpper12.quantumDiscord (swapState ρ)

/-- `A`-side quantum discord `D_A(ρ_{AB})` in bits (`log₂`). -/
def quantumDiscordABits (ρ : MState (dA × dB)) : ℝ :=
  quantumDiscordA ρ / Real.log 2

/-- Post-measurement classical-quantum state after measuring subsystem `A` of `ρ_{AB}` with POVM `Λ`
(represented on `dB × X` via `DiscordUpper12.qcState (swapState ρ) Λ`). -/
def postMeasStateA (ρ : MState (dA × dB)) (Λ : POVM X dA) : MState (dB × X) :=
  DiscordUpper12.qcState (swapState ρ) Λ

/-- Post-measurement conditional von Neumann entropy `S(X|B) = S(ρ_{XB}) - S(ρ_B)` in nats
(Sec. 1 & Eq. (11)). -/
def measCondEntropyNat (ρ : MState (dA × dB)) (Λ : POVM X dA) : ℝ :=
  Sᵥₙ (postMeasStateA ρ Λ) - Sᵥₙ ρ.traceLeft

/-- Post-measurement conditional von Neumann entropy `S(X|B)` in bits (`log₂`). -/
def measCondEntropyBits (ρ : MState (dA × dB)) (Λ : POVM X dA) : ℝ :=
  measCondEntropyNat ρ Λ / Real.log 2

/-- Holevo accessible information `I(ρ_{AB} | {X_j}) = S(ρ_B) - ∑_j p_j S(ρ_{B|j})` in nats
for a measurement `Λ` on subsystem `A` (Sec. 1, p. 3). -/
def povmHolevoA (ρ : MState (dA × dB)) (Λ : POVM X dA) : ℝ :=
  DiscordUpper12.povmHolevo (swapState ρ) Λ

end Definitions

section SwapHelpers

variable {d dA dB X : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X]

theorem swapState_traceRight (ρ : MState (dA × dB)) :
    (swapState ρ).traceRight = ρ.traceLeft := by
  apply MState.ext_m
  ext b₁ b₂
  simp only [swapState, MState.traceRight, MState.traceLeft, HermitianMat.traceRight,
    HermitianMat.traceLeft, Matrix.traceRight, Matrix.traceLeft]
  change ∑ x : dA, (ρ.relabel (Equiv.prodComm dB dA)).m (b₁, x) (b₂, x) =
    ∑ x : dA, ρ.m (x, b₁) (x, b₂)
  simp [MState.relabel_m]

theorem swapState_traceLeft (ρ : MState (dA × dB)) :
    (swapState ρ).traceLeft = ρ.traceRight := by
  apply MState.ext_m
  ext a₁ a₂
  simp only [swapState, MState.traceRight, MState.traceLeft, HermitianMat.traceRight,
    HermitianMat.traceLeft, Matrix.traceRight, Matrix.traceLeft]
  change ∑ x : dB, (ρ.relabel (Equiv.prodComm dB dA)).m (x, a₁) (x, a₂) =
    ∑ x : dB, ρ.m (a₁, x) (a₂, x)
  simp [MState.relabel_m]

theorem Sᵥₙ_swapState (ρ : MState (dA × dB)) :
    Sᵥₙ (swapState ρ) = Sᵥₙ ρ :=
  Sᵥₙ_relabel ρ (Equiv.prodComm dB dA)

theorem qMutualInfo_swapState (ρ : MState (dA × dB)) :
    qMutualInfo (swapState ρ) = qMutualInfo ρ := by
  unfold qMutualInfo
  rw [swapState_traceRight, swapState_traceLeft, Sᵥₙ_swapState]
  ring

theorem quantumDiscordA_eq_sub (ρ : MState (dA × dB)) :
    quantumDiscordA ρ = qMutualInfo ρ - classicalCorrA ρ := by
  unfold quantumDiscordA DiscordUpper12.quantumDiscord classicalCorrA
  rw [qMutualInfo_swapState]

theorem quantumDiscordA_nonneg (ρ : MState (dA × dB)) :
    0 ≤ classicalCorrA ρ ∧
      classicalCorrA ρ ≤ qMutualInfo ρ ∧
      0 ≤ quantumDiscordA ρ := by
  have h := DiscordUpper12.quantumDiscord_nonneg (swapState ρ)
  rw [qMutualInfo_swapState] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end SwapHelpers

section Lemma1Proof

variable {d X Z : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype X]
variable [Fintype Z]

private lemma Sᵥₙ_eq_sum_negMulLog_eigenvalues (ρ : MState d) :
    Sᵥₙ ρ = ∑ k : d, Real.negMulLog (ρ.M.H.eigenvalues k) := by
  let U : Matrix.unitaryGroup d ℂ := star ρ.M.H.eigenvectorUnitary
  let Uj : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let ev : d → ℝ := ρ.M.H.eigenvalues
  have hS_conj : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := by simp [Sᵥₙ]
  have hdiag : (ρ.uConj U).M = HermitianMat.diagonal ℂ ev := by
    apply HermitianMat.ext
    have hmat : (ρ.uConj U).M.mat = Ujᴴ * ρ.M.mat * Uj := by
      change (U : Matrix d d ℂ) * ρ.M.mat * (U : Matrix d d ℂ)ᴴ = _
      simp [U, Uj, Matrix.star_eq_conjTranspose]
    rw [hmat]
    have hspec : ρ.M.mat = Uj * Matrix.diagonal (fun b : d => (ev b : ℂ)) * Ujᴴ := by
      have hs := ρ.M.H.spectral_theorem
      simpa [Uj, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def, MState.mat_M] using hs
    rw [hspec]
    have hUU : Ujᴴ * Uj = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
    calc
      Ujᴴ * (Uj * Matrix.diagonal (fun b : d => (ev b : ℂ)) * Ujᴴ) * Uj
        = (Ujᴴ * Uj) * Matrix.diagonal (fun b : d => (ev b : ℂ)) * (Ujᴴ * Uj) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun b : d => (ev b : ℂ)) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [← hS_conj, Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal]
  rfl

theorem trace_le_povmMaxTrace [Nonempty X] (Λ : POVM X d) (x : X) :
    (Λ.mats x).trace ≤ povmMaxTrace Λ :=
  Finset.le_sup' (f := fun y : X => (Λ.mats y).trace) (Finset.mem_univ x)

theorem povmMaxTrace_pos [Nonempty d] [Nonempty X] (Λ : POVM X d) :
    0 < povmMaxTrace Λ := by
  have hsum : ∑ x : X, (Λ.mats x).trace = (Fintype.card d : ℝ) := by
    have h1 : (∑ x : X, (Λ.mats x).mat) = (1 : Matrix d d ℂ) := by
      rw [← HermitianMat.mat_finset_sum]
      simpa using congrArg HermitianMat.mat Λ.normalized
    have htr := congrArg (fun M : Matrix d d ℂ => M.trace.re) h1
    rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one] at htr
    simp only [Complex.natCast_re] at htr
    simpa [HermitianMat.trace_eq_re_trace] using htr
  have hle : ∑ x : X, (Λ.mats x).trace ≤ (Fintype.card X : ℝ) * povmMaxTrace Λ := by
    calc ∑ x : X, (Λ.mats x).trace
        ≤ ∑ _x : X, povmMaxTrace Λ := Finset.sum_le_sum fun x _ => trace_le_povmMaxTrace Λ x
      _ = (Fintype.card X : ℝ) * povmMaxTrace Λ := by simp
  have hd : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **Lemma 1 (single-observable inequality, Eq. (7))** — For any state `ρ` on a finite-dimensional
space `d` and any finite POVM `Λ` on `d` with `c(Λ) = max_x Tr(Λ_x)`:
`H_nat(Λ(ρ)) ≥ ln(1 / c(Λ)) + Sᵥₙ(ρ)`.
Proved unconditionally via spectral decomposition of `ρ` and concavity of `Real.negMulLog`. -/
theorem povm_shannonNat_ge_entropy_add_log_inv_c [Nonempty d] [Nonempty X]
    (ρ : MState d) (Λ : POVM X d) :
    Real.log (1 / povmMaxTrace Λ) + Sᵥₙ ρ ≤ shannonNat (Λ.measure ρ) := by
  let U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let lam : d → ℝ := ρ.M.H.eigenvalues
  have hlam_nonneg : ∀ k : d, 0 ≤ lam k := fun k => ρ.psd.eigenvalues_nonneg k
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.M.mat = U * Matrix.diagonal (fun k : d => (lam k : ℂ)) * Uᴴ := by
    have hs := ρ.M.H.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, MState.mat_M] using hs
  -- Define matrix elements `q x k = (Uᴴ * Λ_x * U)_{k,k} ∈ ℝ_{\ge 0}`.
  let q : X → d → ℝ := fun x k => ((Uᴴ * (Λ.mats x).mat * U) k k).re
  have hq_nonneg : ∀ x k, 0 ≤ q x k := by
    intro x k
    have hpsd : (Uᴴ * (Λ.mats x).mat * U).PosSemidef := by
      have hΛ : (Λ.mats x).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg x)
      simpa using hΛ.conjTranspose_mul_mul_same U
    have hdiag := hpsd.diag_nonneg (i := k)
    exact (RCLike.nonneg_iff.mp hdiag).1
  have hq_sum_x : ∀ k : d, ∑ x : X, q x k = 1 := by
    intro k
    have hsum_mat : ∑ x : X, Uᴴ * (Λ.mats x).mat * U = (1 : Matrix d d ℂ) := by
      have hnorm : ∑ x : X, (Λ.mats x).mat = (1 : Matrix d d ℂ) := by
        simpa using congrArg HermitianMat.mat Λ.normalized
      calc ∑ x : X, Uᴴ * (Λ.mats x).mat * U
          = Uᴴ * (∑ x : X, (Λ.mats x).mat) * U := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = Uᴴ * 1 * U := by rw [hnorm]
        _ = 1 := by rw [Matrix.mul_one, hUU']
    have hkk : (∑ x : X, Uᴴ * (Λ.mats x).mat * U) k k = (1 : ℂ) := by
      rw [hsum_mat, Matrix.one_apply_eq]
    have hre := congrArg Complex.re hkk
    simpa [q, Matrix.sum_apply] using hre
  have hq_sum_k : ∀ x : X, ∑ k : d, q x k = (Λ.mats x).trace := by
    intro x
    have htr : (Uᴴ * (Λ.mats x).mat * U).trace = (Λ.mats x).mat.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    rw [HermitianMat.trace_eq_re_trace]
    simpa [q, Matrix.trace, Matrix.diag_apply] using hre
  have hp_eq : ∀ x : X, ((Λ.measure ρ) x : ℝ) = ∑ k : d, q x k * lam k := by
    intro x
    have h1 : ((Λ.measure ρ) x : ℝ) = ((Λ.mats x).mat * ρ.M.mat).trace.re := by
      have hinner := HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (Λ.mats x) ρ.M
      have hre := congrArg Complex.re hinner
      simpa [POVM.measure, ProbDistribution.mk'] using hre
    rw [h1, hspec]
    have htr : ((Λ.mats x).mat * (U * Matrix.diagonal (fun k : d => (lam k : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * (Λ.mats x).mat * U) * Matrix.diagonal (fun k : d => (lam k : ℂ))).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, q]
  -- Pointwise Jensen inequality for each outcome `x : X`:
  -- `negMulLog (p x) + p x * log (Tr Λ_x) ≥ ∑ k, q x k * negMulLog (lam k)`.
  have hc_pos : 0 < povmMaxTrace Λ := povmMaxTrace_pos Λ
  have hpoint : ∀ x : X,
      ∑ k : d, q x k * Real.negMulLog (lam k) ≤
        Real.negMulLog ((Λ.measure ρ) x : ℝ) + ((Λ.measure ρ) x : ℝ) * Real.log (povmMaxTrace Λ) := by
    intro x
    set t : ℝ := (Λ.mats x).trace
    have ht_nonneg : 0 ≤ t := by
      dsimp only [t]
      rw [← hq_sum_k x]
      exact Finset.sum_nonneg fun k _ => hq_nonneg x k
    by_cases ht0 : t = 0
    · have hq0 : ∀ k : d, q x k = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq_nonneg x j).mp
          (by rw [hq_sum_k x]; exact ht0) k (Finset.mem_univ k)
      have hp0 : ((Λ.measure ρ) x : ℝ) = 0 := by
        rw [hp_eq x]
        exact Finset.sum_eq_zero fun k _ => by rw [hq0 k, zero_mul]
      have hsum0 : ∑ k : d, q x k * Real.negMulLog (lam k) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hq0 k, zero_mul]
      rw [hsum0, hp0, Real.negMulLog_zero, zero_mul, add_zero]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
      have hconc := Real.concaveOn_negMulLog.le_map_sum
        (t := Finset.univ) (w := fun k : d => q x k / t) (p := lam)
        (fun k _ => div_nonneg (hq_nonneg x k) ht_pos.le)
        (by rw [← Finset.sum_div, hq_sum_k x, div_self ht_pos.ne'])
        (fun k _ => hlam_nonneg k)
      have havg : ∑ k : d, (q x k / t) * lam k = ((Λ.measure ρ) x : ℝ) / t := by
        rw [hp_eq x, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hconc' : ∑ k : d, (q x k / t) * Real.negMulLog (lam k) ≤
          Real.negMulLog (((Λ.measure ρ) x : ℝ) / t) := by
        simpa [smul_eq_mul, havg] using hconc
      have hmul := mul_le_mul_of_nonneg_left hconc' ht_pos.le
      have hlhs : t * ∑ k : d, (q x k / t) * Real.negMulLog (lam k) =
          ∑ k : d, q x k * Real.negMulLog (lam k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by field_simp [ht_pos.ne']
      have hrhs : t * Real.negMulLog (((Λ.measure ρ) x : ℝ) / t) =
          Real.negMulLog ((Λ.measure ρ) x : ℝ) + ((Λ.measure ρ) x : ℝ) * Real.log t := by
        by_cases hp0 : ((Λ.measure ρ) x : ℝ) = 0
        · simp [hp0, Real.negMulLog_zero]
        · unfold Real.negMulLog
          rw [Real.log_div hp0 ht_pos.ne']
          field_simp [ht_pos.ne']
          ring
      have hlog_le : Real.log t ≤ Real.log (povmMaxTrace Λ) :=
        Real.log_le_log ht_pos (trace_le_povmMaxTrace Λ x)
      have hp_nn : 0 ≤ ((Λ.measure ρ) x : ℝ) := ((Λ.measure ρ) x).zero_le
      have hterm_le : ((Λ.measure ρ) x : ℝ) * Real.log t ≤
          ((Λ.measure ρ) x : ℝ) * Real.log (povmMaxTrace Λ) :=
        mul_le_mul_of_nonneg_left hlog_le hp_nn
      linarith [hlhs, hrhs, hmul, hterm_le]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  have hlhs_sum : ∑ x : X, ∑ k : d, q x k * Real.negMulLog (lam k) = Sᵥₙ ρ := by
    rw [Finset.sum_comm, Sᵥₙ_eq_sum_negMulLog_eigenvalues]
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, hq_sum_x k, one_mul]
  have hrhs_sum : ∑ x : X, (Real.negMulLog ((Λ.measure ρ) x : ℝ) +
      ((Λ.measure ρ) x : ℝ) * Real.log (povmMaxTrace Λ)) =
      shannonNat (Λ.measure ρ) + Real.log (povmMaxTrace Λ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hp1 : ∑ x : X, ((Λ.measure ρ) x : ℝ) = 1 := by
      simp
    rw [hp1, one_mul]
    rfl
  rw [hlhs_sum, hrhs_sum] at hsum
  have hlog_inv : Real.log (1 / povmMaxTrace Λ) = -Real.log (povmMaxTrace Λ) := by
    rw [one_div, Real.log_inv]
  linarith

/-- **Lemma 1 (Eqs. (6), (8), in nats)** — For arbitrary POVMs `Λ₁, Λ₂` on `d` and any state `ρ`:
`H_nat(Λ₁) + H_nat(Λ₂) ≥ ln(1 / c(Λ₁)) + ln(1 / c(Λ₂)) + 2 Sᵥₙ(ρ)`. -/
theorem lemma1_povm_eur_nat_eq6_8 [Nonempty d] [Nonempty X] [Nonempty Z]
    (ρ : MState d) (Λ₁ : POVM X d) (Λ₂ : POVM Z d) :
    Real.log (1 / povmMaxTrace Λ₁) + Real.log (1 / povmMaxTrace Λ₂) + 2 * Sᵥₙ ρ ≤
      shannonNat (Λ₁.measure ρ) + shannonNat (Λ₂.measure ρ) := by
  have h1 := povm_shannonNat_ge_entropy_add_log_inv_c ρ Λ₁
  have h2 := povm_shannonNat_ge_entropy_add_log_inv_c ρ Λ₂
  linarith

/-- **Lemma 1 (Eqs. (6), (8), in bits `log₂`)**. -/
theorem lemma1_povm_eur_bits_eq6_8 [Nonempty d] [Nonempty X] [Nonempty Z]
    (ρ : MState d) (Λ₁ : POVM X d) (Λ₂ : POVM Z d) :
    Real.log (1 / povmMaxTrace Λ₁) / Real.log 2 +
      Real.log (1 / povmMaxTrace Λ₂) / Real.log 2 + 2 * S_bit ρ ≤
      shannonBits (Λ₁.measure ρ) + shannonBits (Λ₂.measure ρ) := by
  have h := lemma1_povm_eur_nat_eq6_8 ρ Λ₁ Λ₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold shannonBits S_bit
  have hdiv := div_le_div_of_nonneg_right h hlog2.le
  linarith [add_div (Real.log (1 / povmMaxTrace Λ₁) + Real.log (1 / povmMaxTrace Λ₂))
    (2 * Sᵥₙ ρ) (Real.log 2),
    add_div (Real.log (1 / povmMaxTrace Λ₁)) (Real.log (1 / povmMaxTrace Λ₂)) (Real.log 2),
    mul_div_assoc (2 : ℝ) (Sᵥₙ ρ) (Real.log 2),
    add_div (shannonNat (Λ₁.measure ρ)) (shannonNat (Λ₂.measure ρ)) (Real.log 2)]

/-- **Lemma 1 specialization for non-degenerate observables (Eq. (9), in nats)**:
when every POVM element has trace `≤ 1` (in particular, all rank-1 orthogonal projectors),
`H_nat(Λ₁) + H_nat(Λ₂) ≥ 2 Sᵥₙ(ρ)`. -/
theorem lemma1_nondegenerate_nat_eq9 [Nonempty d] [Nonempty X] [Nonempty Z]
    (ρ : MState d) (Λ₁ : POVM X d) (Λ₂ : POVM Z d)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * Sᵥₙ ρ ≤ shannonNat (Λ₁.measure ρ) + shannonNat (Λ₂.measure ρ) := by
  have hbase := lemma1_povm_eur_nat_eq6_8 ρ Λ₁ Λ₂
  have hc1_le : povmMaxTrace Λ₁ ≤ 1 := Finset.sup'_le _ _ fun x _ => h1 x
  have hc2_le : povmMaxTrace Λ₂ ≤ 1 := Finset.sup'_le _ _ fun z _ => h2 z
  have hc1_pos : 0 < povmMaxTrace Λ₁ := povmMaxTrace_pos Λ₁
  have hc2_pos : 0 < povmMaxTrace Λ₂ := povmMaxTrace_pos Λ₂
  have hlog1 : 0 ≤ Real.log (1 / povmMaxTrace Λ₁) :=
    Real.log_nonneg ((one_le_div hc1_pos).mpr hc1_le)
  have hlog2 : 0 ≤ Real.log (1 / povmMaxTrace Λ₂) :=
    Real.log_nonneg ((one_le_div hc2_pos).mpr hc2_le)
  linarith

/-- **Lemma 1 specialization for non-degenerate observables (Eq. (9), in bits `log₂`)**. -/
theorem lemma1_nondegenerate_bits_eq9 [Nonempty d] [Nonempty X] [Nonempty Z]
    (ρ : MState d) (Λ₁ : POVM X d) (Λ₂ : POVM Z d)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * S_bit ρ ≤ shannonBits (Λ₁.measure ρ) + shannonBits (Λ₂.measure ρ) := by
  have h := lemma1_nondegenerate_nat_eq9 ρ Λ₁ Λ₂ h1 h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold shannonBits S_bit
  have hdiv := div_le_div_of_nonneg_right h hlog2.le
  linarith [mul_div_assoc (2 : ℝ) (Sᵥₙ ρ) (Real.log 2),
    add_div (shannonNat (Λ₁.measure ρ)) (shannonNat (Λ₂.measure ρ)) (Real.log 2)]

end Lemma1Proof

section Theorem1Proof

variable {dA dB X Z : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X]
variable [Fintype Z] [DecidableEq Z]

private lemma unnormPostMat_apply_eq (σ : MState (dB × dA)) (E : HermitianMat dA ℂ) (b₁ b₂ : dB) :
    DiscordUpper12.unnormPostMat σ E b₁ b₂ =
      ∑ a₁ : dA, ∑ a₂ : dA, σ.m (b₁, a₁) (b₂, a₂) * E.mat a₂ a₁ := by
  simp only [DiscordUpper12.unnormPostMat, Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_eq_single b₂]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

private lemma qcState_m_apply_eq (σ : MState (dB × dA)) (Λ : POVM X dA)
    (b₁ b₂ : dB) (x₁ x₂ : X) :
    (DiscordUpper12.qcState σ Λ).m (b₁, x₁) (b₂, x₂) =
      if x₁ = x₂ then DiscordUpper12.unnormPostMat σ (Λ.mats x₁) b₁ b₂ else 0 := by
  have hmeas : ∀ (a₁ a₂ : dA),
      Λ.measureDiscard.map (Matrix.single a₁ a₂ (1 : ℂ)) x₁ x₂ =
        if x₁ = x₂ then (Λ.mats x₁).mat a₂ a₁ else 0 := by
    intro a₁ a₂
    have hcomp : Λ.measureDiscard.map (Matrix.single a₁ a₂ (1 : ℂ)) =
        Matrix.traceLeft (Λ.measurementMap.map (Matrix.single a₁ a₂ (1 : ℂ))) := rfl
    rw [hcomp, Λ.measurementMap_apply_matrix]
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      have hsingle : ∀ a : dA,
          (∑ x : X, if x = x₁ ∧ x = x₁ then
            (((Λ.mats x) ^ (1 / 2 : ℝ)).mat * Matrix.single a₁ a₂ (1 : ℂ) *
              ((Λ.mats x) ^ (1 / 2 : ℝ)).mat) a a else 0) =
          (((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * Matrix.single a₁ a₂ (1 : ℂ) *
            ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat) a a := by
        intro a
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      simp_rw [hsingle]
      change Matrix.trace
        (((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * Matrix.single a₁ a₂ (1 : ℂ) *
          ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat) = (Λ.mats x₁).mat a₂ a₁
      rw [Matrix.trace_mul_cycle]
      have hsq : ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat =
          (Λ.mats x₁).mat := HermitianMat.pow_half_mul (Λ.nonneg x₁)
      rw [hsq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬ (x = x₁ ∧ x = x₂) := fun ⟨h1, h2⟩ => hx (h1.symm.trans h2)
      simp [hne]
  rw [DiscordUpper12.qcState, CPTPMap.mat_coe_eq_apply_mat]
  change ((CPTPMap.id (dIn := dB)).map.kron Λ.measureDiscard.map) σ.m (b₁, x₁) (b₂, x₂) = _
  rw [MatrixMap.kron_def]
  simp only [CPTPMap.id_map, LinearMap.id_apply, hmeas]
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  split_ifs with hx
  · rw [unnormPostMat_apply_eq]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [and_self, ↓reduceIte]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      · intro b' _ hb; simp [hb]
      · simp
    · intro b' _ hb; simp [hb]
    · simp
  · simp

private lemma qcState_traceRight_eq (σ : MState (dB × dA)) (Λ : POVM X dA) :
    (DiscordUpper12.qcState σ Λ).traceRight = σ.traceRight := by
  apply MState.ext_m
  ext b₁ b₂
  simp only [MState.traceRight, MState.m, HermitianMat.traceRight, Matrix.traceRight,
    HermitianMat.mat_mk, Matrix.of_apply]
  change ∑ x : X, (DiscordUpper12.qcState σ Λ).m (b₁, x) (b₂, x) = ∑ a : dA, σ.m (b₁, a) (b₂, a)
  have hterm : ∀ x : X, (DiscordUpper12.qcState σ Λ).m (b₁, x) (b₂, x) =
      ∑ a₁ : dA, ∑ a₂ : dA, σ.m (b₁, a₁) (b₂, a₂) * (Λ.mats x).mat a₂ a₁ := by
    intro x
    rw [qcState_m_apply_eq]
    simp only [↓reduceIte, unnormPostMat_apply_eq]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁
    rw [Finset.sum_comm]
  have hsum : ∀ a₁ a₂ : dA,
      ∑ x : X, σ.m (b₁, a₁) (b₂, a₂) * (Λ.mats x).mat a₂ a₁ =
        σ.m (b₁, a₁) (b₂, a₂) * (1 : Matrix dA dA ℂ) a₂ a₁ := by
    intro a₁ a₂
    rw [← Finset.mul_sum]
    congr 1
    have h1 := congrArg (fun M : HermitianMat dA ℂ => M.mat a₂ a₁) Λ.normalized
    rw [HermitianMat.mat_finset_sum] at h1
    simpa [Matrix.sum_apply] using h1
  simp_rw [hsum, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_eq_single a₁]
  · simp
  · intro a₂ _ ha; simp [ha]
  · simp

private lemma qcState_traceLeft_eq (σ : MState (dB × dA)) (Λ : POVM X dA) :
    (DiscordUpper12.qcState σ Λ).traceLeft = MState.ofClassical (DiscordUpper12.povmOutcomeProb σ Λ) := by
  apply MState.ext_m
  ext x₁ x₂
  simp only [MState.traceLeft, MState.m, HermitianMat.traceLeft, Matrix.traceLeft,
    HermitianMat.mat_mk, Matrix.of_apply, MState.coe_ofClassical, HermitianMat.diagonal_mat,
    Matrix.diagonal_apply]
  change ∑ b : dB, (DiscordUpper12.qcState σ Λ).m (b, x₁) (b, x₂) = _
  simp_rw [qcState_m_apply_eq]
  split_ifs with hx
  · subst hx
    change (DiscordUpper12.unnormPostMat σ (Λ.mats x₁)).trace =
      ((DiscordUpper12.povmOutcomeProb σ Λ x₁ : ℝ) : ℂ)
    unfold DiscordUpper12.unnormPostMat DiscordUpper12.povmOutcomeProb
    rw [Matrix.traceRight_trace, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]
    have hinner := HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (Λ.mats x₁) σ.traceLeft.M
    simpa [POVM.measure, ProbDistribution.mk'] using hinner.symm
  · simp

private lemma Sᵥₙ_ofClassical_eq_shannonNat (p : ProbDistribution X) :
    Sᵥₙ (MState.ofClassical p) = shannonNat p := by
  rw [Sᵥₙ_ofClassical]
  rfl

/-- **Post-Measurement Conditional Entropy Identity (Eq. (11) & first equality of Eq. (12))**:
for any bipartite state `ρ_{AB}` and any finite POVM `Λ` on subsystem `A`,
`S(X|B) = H(X) - I(ρ_{AB} | {X_j}) = H(X) + ∑_j p_j S(ρ_{B|j}) - S(ρ_B)`. -/
theorem measCondEntropyNat_eq_shannon_sub_holevo_eq11 (ρ : MState (dA × dB)) (Λ : POVM X dA) :
    measCondEntropyNat ρ Λ = shannonNat (Λ.measure ρ.traceRight) - povmHolevoA ρ Λ := by
  have hmi := DiscordUpper12.qMutualInfo_qcState_eq_povmHolevo (swapState ρ) Λ
  have htrR := qcState_traceRight_eq (swapState ρ) Λ
  have htrL := qcState_traceLeft_eq (swapState ρ) Λ
  have hp : DiscordUpper12.povmOutcomeProb (swapState ρ) Λ = Λ.measure ρ.traceRight := by
    unfold DiscordUpper12.povmOutcomeProb
    rw [swapState_traceLeft]
  unfold qMutualInfo at hmi
  rw [htrR, htrL, hp, swapState_traceRight, Sᵥₙ_ofClassical_eq_shannonNat] at hmi
  unfold measCondEntropyNat postMeasStateA povmHolevoA
  linarith

/-- Explicit Eq. (11) expansion `S(X|B) = ∑_j p_j S(ρ_{B|j}) + H(X) - S(ρ_B)`. -/
theorem measCondEntropyNat_eq11_expanded (ρ : MState (dA × dB)) (Λ : POVM X dA) :
    measCondEntropyNat ρ Λ =
      (∑ x : X, (DiscordUpper12.povmOutcomeProb (swapState ρ) Λ x : ℝ) *
        Sᵥₙ (DiscordUpper12.postState (swapState ρ) Λ x)) +
        shannonNat (Λ.measure ρ.traceRight) - Sᵥₙ ρ.traceLeft := by
  rw [measCondEntropyNat_eq_shannon_sub_holevo_eq11]
  unfold povmHolevoA DiscordUpper12.povmHolevo
  rw [swapState_traceRight]
  ring

private lemma povmHolevo_le_entropy (σ : MState (dB × dA)) (Λ : POVM X dA) :
    qMutualInfo (DiscordUpper12.qcState σ Λ) ≤ Sᵥₙ σ.traceRight := by
  rw [DiscordUpper12.qMutualInfo_qcState_eq_povmHolevo]
  unfold DiscordUpper12.povmHolevo
  have hnn : 0 ≤ ∑ x : X, (DiscordUpper12.povmOutcomeProb σ Λ x : ℝ) *
      Sᵥₙ (DiscordUpper12.postState σ Λ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (DiscordUpper12.povmOutcomeProb σ Λ x).zero_le (Sᵥₙ_nonneg _)
  linarith

private lemma povm_nonempty_fin (n : ℕ+) (d : Type) [Fintype d] [DecidableEq d] :
    Nonempty (POVM (Fin n) d) :=
  ⟨{ mats := fun i => if i.val = 0 then 1 else 0
     nonneg := fun i => by
       split_ifs
       · exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
       · exact le_rfl
     normalized := by
       rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
       · simp
       · intro b _ hb
         have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
         simp [hb0]
       · simp }⟩

omit [DecidableEq X] in
/-- Every finite POVM on `A` has accessible information `I(ρ_{AB} | {X_j}) ≤ J_A(ρ_{AB})`. -/
theorem povmHolevoA_le_classicalCorrA [Nonempty X] (ρ : MState (dA × dB)) (Λ : POVM X dA) :
    povmHolevoA ρ Λ ≤ classicalCorrA ρ := by
  let σ : MState (dB × dA) := swapState ρ
  let n : ℕ+ := ⟨Fintype.card X, Fintype.card_pos⟩
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  let Λ' : POVM (Fin n) dA :=
    { mats := fun i => Λ.mats (e i)
      nonneg := fun i => Λ.nonneg (e i)
      normalized := by
        rw [Equiv.sum_comp e (fun x => Λ.mats x)]
        exact Λ.normalized }
  have hI : qMutualInfo (DiscordUpper12.qcState σ Λ') = povmHolevoA ρ Λ := by
    rw [DiscordUpper12.qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevoA DiscordUpper12.povmHolevo
    congr 1
    rw [← Equiv.sum_comp e (fun x =>
      (DiscordUpper12.povmOutcomeProb σ Λ x : ℝ) * Sᵥₙ (DiscordUpper12.postState σ Λ x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (DiscordUpper12.povmOutcomeProb σ Λ' i : ℝ) =
        (DiscordUpper12.povmOutcomeProb σ Λ (e i) : ℝ) := rfl
    have hps : DiscordUpper12.postState σ Λ' i = DiscordUpper12.postState σ Λ (e i) := by
      apply MState.ext_m
      by_cases h0 : (DiscordUpper12.povmOutcomeProb σ Λ (e i) : ℝ) = 0
      · have h0' : (DiscordUpper12.povmOutcomeProb σ Λ' i : ℝ) = 0 := by rwa [hp]
        simp [DiscordUpper12.postState, h0, h0']
      · simp [DiscordUpper12.postState, h0, hp, Λ']
    rw [hp, hps]
  have hbdd_inner : ∀ m : ℕ+,
      BddAbove (Set.range fun Γ : POVM (Fin m) dA => qMutualInfo (DiscordUpper12.qcState σ Γ)) :=
    fun m => ⟨Sᵥₙ σ.traceRight, by rintro _ ⟨Γ, rfl⟩; exact povmHolevo_le_entropy σ Γ⟩
  have hbdd_outer :
      BddAbove (Set.range fun m : ℕ+ =>
        ⨆ Γ : POVM (Fin m) dA, qMutualInfo (DiscordUpper12.qcState σ Γ)) := by
    refine ⟨Sᵥₙ σ.traceRight, ?_⟩
    rintro _ ⟨m, rfl⟩
    have _ : Nonempty (POVM (Fin m) dA) := povm_nonempty_fin m dA
    exact ciSup_le fun Γ => povmHolevo_le_entropy σ Γ
  rw [← hI]
  exact le_trans (le_ciSup (hbdd_inner n) Λ') (le_ciSup hbdd_outer n)

/-- First inequality step of Eq. (12): `S(X|B) ≥ H(X) - J_A(ρ_{AB})`. -/
theorem measCondEntropyNat_ge_shannon_sub_classicalCorrA [Nonempty X]
    (ρ : MState (dA × dB)) (Λ : POVM X dA) :
    shannonNat (Λ.measure ρ.traceRight) - classicalCorrA ρ ≤ measCondEntropyNat ρ Λ := by
  rw [measCondEntropyNat_eq_shannon_sub_holevo_eq11]
  linarith [povmHolevoA_le_classicalCorrA ρ Λ]

/-- Algebraic identity connecting `S(ρ_A) - J_A(ρ_{AB})` to `S(A|B) + D_A(ρ_{AB})` (last line of
Eq. (12)). -/
theorem entropy_sub_classicalCorrA_eq_cond_add_discord (ρ : MState (dA × dB)) :
    Sᵥₙ ρ.traceRight - classicalCorrA ρ = qCondEntropyNat ρ + quantumDiscordA ρ := by
  rw [quantumDiscordA_eq_sub]
  unfold qMutualInfo qCondEntropyNat
  ring

/-- **Generalized Theorem 1 (arbitrary POVMs, in nats)** — For any bipartite state `ρ_{AB}` and any
two finite POVMs `Λ₁, Λ₂` on subsystem `A`:
`S(X|B) + S(Z|B) ≥ ln(1 / c(X)) + ln(1 / c(Z)) + 2 S(A|B) + 2 D_A(ρ_{AB})`. -/
theorem theorem1_general_povm_universal_eur_nat [Nonempty dA] [Nonempty X] [Nonempty Z]
    (ρ : MState (dA × dB)) (Λ₁ : POVM X dA) (Λ₂ : POVM Z dA) :
    Real.log (1 / povmMaxTrace Λ₁) + Real.log (1 / povmMaxTrace Λ₂) +
      2 * qCondEntropyNat ρ + 2 * quantumDiscordA ρ ≤
      measCondEntropyNat ρ Λ₁ + measCondEntropyNat ρ Λ₂ := by
  have h1 := measCondEntropyNat_ge_shannon_sub_classicalCorrA ρ Λ₁
  have h2 := measCondEntropyNat_ge_shannon_sub_classicalCorrA ρ Λ₂
  have hlem := lemma1_povm_eur_nat_eq6_8 ρ.traceRight Λ₁ Λ₂
  have hid := entropy_sub_classicalCorrA_eq_cond_add_discord ρ
  linarith

/-- **Theorem 1 (Eqs. (10), (12), in nats)** — Universal memory-assisted entropic uncertainty
relation for any bipartite state `ρ_{AB}` and any two non-degenerate Hermitian observables
(more generally, any two POVMs with `Tr(X_j) ≤ 1` and `Tr(Z_k) ≤ 1`) on subsystem `A`:
`S(X|B) + S(Z|B) ≥ 2 S(A|B) + 2 D_A(ρ_{AB})`. -/
theorem theorem1_universal_memory_eur_nat_eq10 [Nonempty dA] [Nonempty X] [Nonempty Z]
    (ρ : MState (dA × dB)) (Λ₁ : POVM X dA) (Λ₂ : POVM Z dA)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * qCondEntropyNat ρ + 2 * quantumDiscordA ρ ≤
      measCondEntropyNat ρ Λ₁ + measCondEntropyNat ρ Λ₂ := by
  have hstep1 := measCondEntropyNat_ge_shannon_sub_classicalCorrA ρ Λ₁
  have hstep2 := measCondEntropyNat_ge_shannon_sub_classicalCorrA ρ Λ₂
  have hlem := lemma1_nondegenerate_nat_eq9 ρ.traceRight Λ₁ Λ₂ h1 h2
  have hid := entropy_sub_classicalCorrA_eq_cond_add_discord ρ
  linarith

/-- **Theorem 1 (Eqs. (10), (12), in bits `log₂`)** — Universal memory-assisted entropic uncertainty
relation in bit units matching Eq. (10) of Ma et al. (2013):
`S_bit(X|B) + S_bit(Z|B) ≥ 2 S_bit(A|B) + 2 D_A_bit(ρ_{AB})`. -/
theorem theorem1_universal_memory_eur_bits_eq10 [Nonempty dA] [Nonempty X] [Nonempty Z]
    (ρ : MState (dA × dB)) (Λ₁ : POVM X dA) (Λ₂ : POVM Z dA)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * qCondEntropyBits ρ + 2 * quantumDiscordABits ρ ≤
      measCondEntropyBits ρ Λ₁ + measCondEntropyBits ρ Λ₂ := by
  have h := theorem1_universal_memory_eur_nat_eq10 ρ Λ₁ Λ₂ h1 h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold qCondEntropyBits quantumDiscordABits measCondEntropyBits
  have hdiv := div_le_div_of_nonneg_right h hlog2.le
  linarith [add_div (2 * qCondEntropyNat ρ) (2 * quantumDiscordA ρ) (Real.log 2),
    mul_div_assoc (2 : ℝ) (qCondEntropyNat ρ) (Real.log 2),
    mul_div_assoc (2 : ℝ) (quantumDiscordA ρ) (Real.log 2),
    add_div (measCondEntropyNat ρ Λ₁) (measCondEntropyNat ρ Λ₂) (Real.log 2)]

end Theorem1Proof

section WernerComparisons

/-- Two-qubit Werner state universal lower bound `2 S(A|B) + 2 D_A(ρ_W)` in bits (Sec. 2.1.1, p. 5):
`2 - (1 - f) log₂(1 - f) - (1 + f) log₂(1 + f)`. -/
def werner2UnivBound (f : ℝ) : ℝ :=
  2 - ((1 - f) * Real.log (1 - f) + (1 + f) * Real.log (1 + f)) / Real.log 2

/-- Two-qubit Werner state Berta et al. lower bound (Eq. (1), Sec. 2.1.1, p. 6):
`2 - ((1 + 3f)/4) log₂(1 + 3f) - (3(1 - f)/4) log₂(1 - f)`. -/
def werner2BertaBound (f : ℝ) : ℝ :=
  2 - (((1 + 3 * f) / 4) * Real.log (1 + 3 * f) +
    (3 * (1 - f) / 4) * Real.log (1 - f)) / Real.log 2

/-- Gap function `φ(f) = (1 + 3f) ln(1 + 3f) - (1 - f) ln(1 - f) - 4 (1 + f) ln(1 + f)`
proportional to `4 ln 2 * (werner2UnivBound f - werner2BertaBound f)`. -/
private def werner2Gap (f : ℝ) : ℝ :=
  (1 + 3 * f) * Real.log (1 + 3 * f) - (1 - f) * Real.log (1 - f) - 4 * (1 + f) * Real.log (1 + f)

private lemma werner2Gap_zero : werner2Gap 0 = 0 := by
  simp [werner2Gap]

private lemma werner2Gap_one : werner2Gap 1 = 0 := by
  unfold werner2Gap
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  norm_num
  linarith

private lemma hasDerivAt_werner2Gap {f : ℝ} (hf0 : -1 / 3 < f) (hf1 : f < 1) :
    HasDerivAt werner2Gap
      (3 * Real.log (1 + 3 * f) + Real.log (1 - f) - 4 * Real.log (1 + f)) f := by
  have h1p : 0 < 1 + 3 * f := by linarith
  have h2p : 0 < 1 - f := by linarith
  have h3p : 0 < 1 + f := by linarith
  have ha1 : HasDerivAt (fun x : ℝ => 1 + 3 * x) 3 f := by
    simpa using ((hasDerivAt_id f).const_mul 3).const_add (1 : ℝ)
  have d1 : HasDerivAt (fun x : ℝ => (1 + 3 * x) * Real.log (1 + 3 * x))
      (3 * Real.log (1 + 3 * f) + 3) f := by
    have hb : HasDerivAt (fun x : ℝ => Real.log (1 + 3 * x)) (3 / (1 + 3 * f)) f := by
      simpa using ha1.log h1p.ne'
    have hprod := ha1.mul hb
    convert hprod using 1
    field_simp [h1p.ne']
  have ha2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) f := by
    simpa using (hasDerivAt_id f).const_sub (1 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      (-Real.log (1 - f) - 1) f := by
    have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - f)) f := by
      simpa using ha2.log h2p.ne'
    have hprod := ha2.mul hb
    convert hprod using 1
    field_simp [h2p.ne']
    ring
  have ha3 : HasDerivAt (fun x : ℝ => 1 + x) 1 f := by
    simpa using (hasDerivAt_id f).const_add (1 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ => 4 * (1 + x) * Real.log (1 + x))
      (4 * Real.log (1 + f) + 4) f := by
    have ha3' : HasDerivAt (fun x : ℝ => 4 * (1 + x)) 4 f := by
      simpa using ha3.const_mul 4
    have hb : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + f)) f := by
      simpa using ha3.log h3p.ne'
    have hprod := ha3'.mul hb
    convert hprod using 1
    field_simp [h3p.ne']
  have hsub := (d1.sub d2).sub d3
  have heq : (fun x : ℝ => (1 + 3 * x) * Real.log (1 + 3 * x) - (1 - x) * Real.log (1 - x) -
      4 * (1 + x) * Real.log (1 + x)) = werner2Gap := rfl
  rw [← heq]
  convert hsub using 1
  ring

private lemma hasDerivAt_werner2GapDeriv {f : ℝ} (hf0 : -1 / 3 < f) (hf1 : f < 1) :
    HasDerivAt (fun x => 3 * Real.log (1 + 3 * x) + Real.log (1 - x) - 4 * Real.log (1 + x))
      (4 * (1 - 3 * f) / ((1 + 3 * f) * (1 - f) * (1 + f))) f := by
  have h1p : 0 < 1 + 3 * f := by linarith
  have h2p : 0 < 1 - f := by linarith
  have h3p : 0 < 1 + f := by linarith
  have ha1 : HasDerivAt (fun x : ℝ => 1 + 3 * x) 3 f := by
    simpa using ((hasDerivAt_id f).const_mul 3).const_add (1 : ℝ)
  have d1 : HasDerivAt (fun x : ℝ => 3 * Real.log (1 + 3 * x)) (9 / (1 + 3 * f)) f := by
    have hb := (ha1.log h1p.ne').const_mul 3
    convert hb using 1
    ring
  have ha2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) f := by
    simpa using (hasDerivAt_id f).const_sub (1 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - f)) f := by
    simpa using ha2.log h2p.ne'
  have ha3 : HasDerivAt (fun x : ℝ => 1 + x) 1 f := by
    simpa using (hasDerivAt_id f).const_add (1 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ => 4 * Real.log (1 + x)) (4 / (1 + f)) f := by
    have hb := (ha3.log h3p.ne').const_mul 4
    convert hb using 1
    ring
  have hcomb := (d1.add d2).sub d3
  convert hcomb using 1
  field_simp [h1p.ne', h2p.ne', h3p.ne']
  ring

private lemma continuousOn_werner2Gap : ContinuousOn werner2Gap (Set.Icc 0 1) := by
  have hc1 : Continuous (fun x : ℝ => (1 + 3 * x) * Real.log (1 + 3 * x)) :=
    Real.continuous_mul_log.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc3 : Continuous (fun x : ℝ => 4 * (1 + x) * Real.log (1 + x)) := by
    have h0 : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have h := h0.const_mul 4
    convert h using 1
    funext x; ring
  exact ((hc1.sub hc2).sub hc3).continuousOn

private lemma werner2Gap_deriv_pos_on_left {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 3) :
    0 < 3 * Real.log (1 + 3 * f) + Real.log (1 - f) - 4 * Real.log (1 + f) := by
  have h1p : 0 < 1 + 3 * f := by linarith
  have h2p : 0 < 1 - f := by linarith
  have h3p : 0 < 1 + f := by linarith
  have hpoly : (1 + f) ^ 4 < (1 + 3 * f) ^ 3 * (1 - f) := by
    have hdiff : (1 + 3 * f) ^ 3 * (1 - f) - (1 + f) ^ 4 =
        4 * f * (1 + 3 * f - f ^ 2 - 7 * f ^ 3) := by ring
    have hpos : 0 < 1 + 3 * f - f ^ 2 - 7 * f ^ 3 := by nlinarith
    nlinarith
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (1 + f) ^ 4) hpoly
  rw [Real.log_mul (by positivity) h2p.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma werner2Gap_pos_on_Ioo {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    0 < werner2Gap f := by
  -- Step 1: On `[0, 1/3]`, `werner2Gap'` is strictly positive on `(0, 1/3]`, so `werner2Gap`
  -- is strictly increasing on `[0, 1/3]`, hence `0 = werner2Gap 0 < werner2Gap x` for `x ∈ (0, 1/3]`.
  have hleft : ∀ x : ℝ, 0 < x → x ≤ 1 / 3 → 0 < werner2Gap x := by
    intro x hx0 hx1
    have hmono : StrictMonoOn werner2Gap (Set.Icc 0 (1 / 3)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3))
        (continuousOn_werner2Gap.mono (Set.Icc_subset_Icc le_rfl (by norm_num))) ?_
      intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_werner2Gap (by linarith [hy.1]) (by linarith [hy.2])).deriv]
      exact werner2Gap_deriv_pos_on_left hy.1 hy.2.le
    rw [← werner2Gap_zero]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx1⟩ hx0
  by_cases hle : f ≤ 1 / 3
  · exact hleft f hf0 hle
  · -- Step 2: On `[1/3, 1]`, `werner2Gap'' < 0` on `(1/3, 1)`, so `werner2Gap` is strictly concave
    -- on `[1/3, 1]` and hence exceeds the convex combination of `werner2Gap (1/3) > 0` and
    -- `werner2Gap 1 = 0`!
    push Not at hle
    have hconc : StrictConcaveOn ℝ (Set.Icc (1 / 3 : ℝ) 1) werner2Gap := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc (1 / 3 : ℝ) 1)
        (continuousOn_werner2Gap.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) ?_
      intro y hy
      rw [interior_Icc] at hy
      have hd1 : deriv werner2Gap =ᶠ[nhds y]
          (fun x => 3 * Real.log (1 + 3 * x) + Real.log (1 - x) - 4 * Real.log (1 + x)) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
        exact (hasDerivAt_werner2Gap (by linarith [hx.1]) hx.2).deriv
      have hd2 : deriv (deriv werner2Gap) y =
          4 * (1 - 3 * y) / ((1 + 3 * y) * (1 - y) * (1 + y)) := by
        rw [hd1.deriv_eq]
        exact (hasDerivAt_werner2GapDeriv (by linarith [hy.1]) hy.2).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd2]
      have hden : 0 < (1 + 3 * y) * (1 - y) * (1 + y) := by
        have h1 : 0 < 1 + 3 * y := by linarith [hy.1]
        have h2 : 0 < 1 - y := by linarith [hy.2]
        have h3 : 0 < 1 + y := by linarith [hy.1]
        positivity
      exact div_neg_of_neg_of_pos (by linarith [hy.1]) hden
    set a : ℝ := (1 - f) / (2 / 3 : ℝ)
    set b : ℝ := (f - 1 / 3) / (2 / 3 : ℝ)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hcomb : a * (1 / 3 : ℝ) + b * 1 = f := by dsimp [a, b]; ring
    have hstrict := hconc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) ha hb hab
    simp only [smul_eq_mul, hcomb, werner2Gap_one, mul_zero, add_zero] at hstrict
    have h13 : 0 < werner2Gap (1 / 3) := hleft (1 / 3) (by norm_num) le_rfl
    nlinarith

/-- **Section 2.1.1 (Two-Qubit Werner State Comparison)** — For every `f ∈ [0, 1]`, the universal
memory-assisted bound (10) is at least Berta et al.'s bound (1) on two-qubit Werner states,
with strict improvement for every `f ∈ (0, 1)`. -/
theorem werner2_univBound_ge_bertaBound {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    werner2BertaBound f ≤ werner2UnivBound f := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : werner2UnivBound f - werner2BertaBound f = werner2Gap f / (4 * Real.log 2) := by
    unfold werner2UnivBound werner2BertaBound werner2Gap
    field_simp [hlog2.ne']
    ring
  have hgap : 0 ≤ werner2Gap f := by
    rcases eq_or_lt_of_le hf0 with rfl | hpos
    · rw [werner2Gap_zero]
    · rcases eq_or_lt_of_le hf1 with rfl | hlt
      · rw [werner2Gap_one]
      · exact (werner2Gap_pos_on_Ioo hpos hlt).le
  have hdiv : 0 ≤ werner2Gap f / (4 * Real.log 2) := div_nonneg hgap (by positivity)
  linarith

theorem werner2_univBound_gt_bertaBound {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    werner2BertaBound f < werner2UnivBound f := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : werner2UnivBound f - werner2BertaBound f = werner2Gap f / (4 * Real.log 2) := by
    unfold werner2UnivBound werner2BertaBound werner2Gap
    field_simp [hlog2.ne']
    ring
  have hdiv : 0 < werner2Gap f / (4 * Real.log 2) :=
    div_pos (werner2Gap_pos_on_Ioo hf0 hf1) (by positivity)
  linarith

/-- Two-qutrit Werner state universal lower bound (10) (Sec. 2.1.2, p. 6). -/
def werner3UnivBound (f : ℝ) : ℝ :=
  f + 3 - ((1 - f) * Real.log (1 - f) + (1 + f) * Real.log (1 + f)) / Real.log 2

/-- Two-qutrit Werner state Pati et al. lower bound (5) (Sec. 2.1.2, p. 6). -/
def werner3PatiBound (f : ℝ) : ℝ :=
  f + 3 - Real.log 3 / Real.log 2 -
    ((1 - f) * Real.log (1 - f) + (1 + f) * Real.log (1 + f)) / Real.log 2

/-- **Section 2.1.2 (Two-Qutrit Werner State Strict Improvement over Pati et al. Eq. (5))** —
On two-qutrit Werner states with `SU(3)` generators `X, Z`, the universal bound (10) strictly
exceeds Pati et al.'s bound (5) by exactly `log₂ 3 > 0` for all `f`. -/
theorem werner3_univBound_gt_patiBound (f : ℝ) :
    werner3UnivBound f - werner3PatiBound f = Real.log 3 / Real.log 2 ∧
      werner3PatiBound f < werner3UnivBound f := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiff : werner3UnivBound f - werner3PatiBound f = Real.log 3 / Real.log 2 := by
    unfold werner3UnivBound werner3PatiBound
    ring
  exact ⟨hdiff, by linarith [div_pos hlog3 hlog2]⟩

end WernerComparisons

end
end QatlibQuantumInformation.Papers.UnivMemEUR13
