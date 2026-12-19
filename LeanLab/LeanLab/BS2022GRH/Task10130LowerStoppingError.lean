/- AI wrote this Lean code for the repair of task10130. Goldbach is open. -/
import LeanLab.BS2022GRH.Decomp327a

namespace LeanLab.BS2022GRH.Task10130LowerStoppingError

open Real Finset Classical
open LeanLab.BS2022GRH LeanLab.BS2022GRH.ChenThresholdGRH LeanLab.BS2022GRH.Decomp148f
  LeanLab.BS2022GRH.DecompC169d LeanLab.BS2022GRH.Decomp327a
noncomputable section

/-- LEAF: The lower parity stopping error after subtracting each main term.
BJS p. 11 display 33, p. 14 Proposition 13, p. 15 Lemma 14, with journal p. 1218
Table 1 row 6100 supplying constant 114 at epsilon one over 8349. This is the
paper's stopping-error input, not a proof of the leading scalar normalization,
model expansion, sequence aggregation, or exceptional Euler factors. -/
theorem lower_stopping_error_leaf (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hz : 2 ≤ z)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ^ 2 ≤ D) (hs : log D / log z ≤ 4) :
    (∑ n ∈ range ((siftingPrimes P z \ Q).card + 3),
      if 0 < n ∧ n % 2 = 0 then
        stoppingTerm (siftingPrimes P z \ Q) D g n -
          (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) * delayTerm n (log D / log z)
      else 0) ≤
      (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) *
        ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
  sorry

end
end LeanLab.BS2022GRH.Task10130LowerStoppingError
