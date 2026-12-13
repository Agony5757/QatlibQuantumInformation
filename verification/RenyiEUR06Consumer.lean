module

public import QatlibQuantumInformation.Papers.RenyiEUR06.RenyiEntropies

open scoped BigOperators Topology
open QatlibQuantumInformation.Papers.RenyiEUR06

namespace RenyiEUR06Consumer

/-- Consumer check: Eq. (31) for `α > 1` and for every admissible `α`, the conjugate-exponent
identities, and the symmetrized relation (Eqs. 42–43). -/
example {N : ℕ} [NeZero N] (D : DFTNormPair N) (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1)
    {α β α' β' : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2)
    (hα' : 1 / 2 < α') (hα'1 : α' ≠ 1) (hβ' : 1 / α' + 1 / β' = 2)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s < 1) (hs : s ≠ 0) :
    renyiEntropy α (fun k => ‖D.fourier k‖ ^ 2) + renyiEntropy β (fun l => ‖D.amp l‖ ^ 2) ≥
        Real.log N ∧
      renyiEntropy α' (fun k => ‖D.fourier k‖ ^ 2) +
          renyiEntropy β' (fun l => ‖D.amp l‖ ^ 2) ≥ Real.log N ∧
      symmetrizedRenyi s (fun k => ‖D.fourier k‖ ^ 2) +
          symmetrizedRenyi s (fun l => ‖D.amp l‖ ^ 2) ≥ Real.log N ∧
      symmetrizedRenyi (-s) (fun l => ‖D.amp l‖ ^ 2) =
        symmetrizedRenyi s (fun l => ‖D.amp l‖ ^ 2) ∧
      β = α / (2 * α - 1) ∧ 0 < β ∧ β ≤ 1 :=
  ⟨renyi_ur_eq31_of_gt D hnorm hα hβα, renyi_ur_eq31 D hnorm hα' hα'1 hβ',
    symmetrized_renyi_ur_eq31 D hnorm hs0 hs1 hs, symmetrizedRenyi_symm s _,
    conj_beta_eq hα hβα, conj_beta_pos hα hβα, conj_beta_le_one hα hβα⟩

/-- Consumer check: Eq. (31) for binary mixtures (Eqs. 34–37) for `α > 1` and for every admissible
`α`, saturation for localized states, and the Shannon limit (Eq. 2). -/
example {N : ℕ} [NeZero N] (D₁ D₂ : DFTNormPair N) (l₀ : ZMod N)
    (hn1 : ∑ l, ‖D₁.amp l‖ ^ 2 = 1) (hn2 : ∑ l, ‖D₂.amp l‖ ^ 2 = 1)
    (hloc : ∀ l, ‖D₁.amp l‖ ^ 2 = if l = l₀ then 1 else 0)
    (hflat : ∀ k, ‖D₁.fourier k‖ ^ 2 = 1 / (N : ℝ))
    {lam α β α' β' : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 1 < α) (hβα : 1 / α + 1 / β = 2)
    (hα1 : α ≠ 1) (hβ0 : β ≠ 0) (hα' : 1 / 2 < α') (hα'1 : α' ≠ 1) (hβ' : 1 / α' + 1 / β' = 2)
    {p : Fin 5 → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    renyiEntropy α (fun k => lam * ‖D₁.fourier k‖ ^ 2 + (1 - lam) * ‖D₂.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => lam * ‖D₁.amp l‖ ^ 2 + (1 - lam) * ‖D₂.amp l‖ ^ 2) ≥
        Real.log N ∧
      renyiEntropy α' (fun k => lam * ‖D₁.fourier k‖ ^ 2 + (1 - lam) * ‖D₂.fourier k‖ ^ 2) +
          renyiEntropy β' (fun l => lam * ‖D₁.amp l‖ ^ 2 + (1 - lam) * ‖D₂.amp l‖ ^ 2) ≥
        Real.log N ∧
      renyiEntropy α (fun k => ‖D₁.fourier k‖ ^ 2) + renyiEntropy β (fun l => ‖D₁.amp l‖ ^ 2) =
        Real.log N ∧
      renyiEntropy α (fun _k : ZMod N => 1 / (N : ℝ)) +
          renyiEntropy β (fun l : ZMod N => if l = l₀ then (1 : ℝ) else 0) = Real.log N ∧
      Filter.Tendsto (fun α => renyiEntropy α p) (𝓝[≠] 1) (𝓝 (shannonEntropy p)) ∧
      1 ≤ ∑ k, p k ^ ((1 : ℝ) / 2) :=
  ⟨renyi_ur_eq31_mixed_of_gt D₁ D₂ hn1 hn2 hlam0 hlam1 hα hβα,
    renyi_ur_eq31_mixed D₁ D₂ hn1 hn2 hlam0 hlam1 hα' hα'1 hβ',
    renyi_ur_eq31_eq_of_localized D₁ l₀ hloc hflat hα1 hβ0,
    renyi_entropy_uniform_add_delta l₀ hα1 hβ0, renyiEntropy_tendsto_shannon hp0 hp1,
    one_le_sum_rpow (β := 1 / 2) hp0 hp1 (by norm_num)⟩

/-- Consumer check: the Minkowski inequalities (Eqs. 34a/34b), homogeneity and nonnegativity of the
quasi-norm, and the squared form of the norm bound (33). -/
example {N : ℕ} [NeZero N] (D : DFTNormPair N) {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2)
    {f g : Fin 5 → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) {c : ℝ} (hc : 0 ≤ c)
    {x : ℝ} (hx : 0 ≤ x) :
    lnorm 2 (fun k => f k + g k) ≤ lnorm 2 f + lnorm 2 g ∧
      lnorm (1 / 2) f + lnorm (1 / 2) g ≤ lnorm (1 / 2) (fun k => f k + g k) ∧
      lnorm (1 / 2) (fun k => c * f k) = c * lnorm (1 / 2) f ∧
      0 ≤ lnorm (1 / 2) f ∧ (x ^ 2) ^ α = x ^ (2 * α) ∧
      (∑ k, ‖D.fourier k‖ ^ (2 * α)) ^ (1 / α) ≤
        (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * (∑ l, ‖D.amp l‖ ^ (2 * β)) ^ (1 / β) :=
  ⟨lnorm_add_le_of_convex (by norm_num) hf hg (rpow_convex_pointwise (by norm_num)),
    lnorm_add_ge_of_concave (by norm_num) hf hg (rpow_concave_pointwise (by norm_num) (by norm_num)),
    lnorm_smul (by norm_num) hc hf, lnorm_nonneg hf, abs_sq_rpow x hx α,
    norm_bound_sq_of_hy D.hy hα (conj_beta_ne_zero hα hβα) hβα⟩

end RenyiEUR06Consumer
