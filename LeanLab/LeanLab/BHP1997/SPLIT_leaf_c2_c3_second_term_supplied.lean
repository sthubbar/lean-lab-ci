/-
Split of the second term residual statement in the schedule module.
The ordered Buchstab decomposition of the second term minus the discarded depth
four sum is separated from the height integral estimate and the cutoff or band
saving estimate for each retained region.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c2_c3_schedule_with_integrals

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

/-- LEAF: Step 1, the ordered Buchstab decomposition. Expanding the second term and
removing the discarded depth four sum leaves, for all large x and every index k in the
reference window, a fixed finite signed sum of retained regions of depth at most six,
each with truncation level eventually at least one. This is the algebraic decomposition
step before any height integral estimate. -/
theorem leaf_c2_second_term_decomposition (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    ∃ (J : ℕ) (P : Fin J → Piece),
      (∀ i, (P i).j ≤ 6) ∧
      (∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x) ∧
      ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
          ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
  sorry

/-- LEAF: Step 2, the height integral estimate. Every retained region coming from the
second term decomposition satisfies the height integral estimate after truncation: its
signed tapered truncated coefficient has the mean value bound. -/
theorem leaf_c2_second_term_region_mean_value (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a)
    (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
        ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ (P i).j *
      Decomp528a.tapered (P i).trunc x k) := by
  sorry

/-- LEAF: Step 3, the cutoff or band saving. Every retained region coming from the
second term decomposition either satisfies the outer cutoff with last cutoff at most the
exponential power and truncation level equal to x to the power ε over twelve, or has the
band savings on the short interval and on the reference window. -/
theorem leaf_c2_second_term_region_cutoff_or_band (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a)
    (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
        ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i,
      (((∀ᶠ x : ℝ in atTop, ∀ n, (P i).R x n →
          (P i).z x n (Fin.last (P i).j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ᶠ x : ℝ in atTop, (P i).γ x = x ^ (ε / 12))) ∨
      ((∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, (P i).band x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (P i).band x k) ≤
            C * referenceWidth x * Real.log x ^ (-A)))) := by
  sorry

/-- Assembly of the split target: the decomposition leaf gives a fixed finite signed sum
of retained regions with the truncation bound, and the two region leaves give the two
good region properties, hence the supplied certificate for the second term minus the
discarded depth four sum. -/
theorem leaf_c2_c3_second_term_supplied_split (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    Supplied ε (fun x k => lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) := by
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ := leaf_c2_second_term_decomposition h4 hε hD4
  refine ⟨J, P, ?_, hexact⟩
  intro i
  exact ⟨hdepth i, hgamma i,
    leaf_c2_second_term_region_mean_value h4 hε hD4 J P hdepth hgamma hexact i,
    leaf_c2_second_term_region_cutoff_or_band h4 hε hD4 J P hdepth hgamma hexact i⟩

end LeanLab.BHP1997.P02Buchstab.Task915
