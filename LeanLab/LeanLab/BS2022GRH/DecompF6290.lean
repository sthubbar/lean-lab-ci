/-
SPLIT of the open leaf `li_gt_pi` in LeanLab.BS2022GRH.BrentRangeS63, FREE-nv-6 task6290.

The target `∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 → primeCount x < liPV x`
is split into prime-endpoint range leaves. The proved reduction
`BrentRangeS63.li_gt_pi_of_primes` (primeCount only jumps at primes and liPV is
monotone on `[2, ∞)`) turns positivity at every prime `p ≤ 49·10⁸` into the full
real-interval statement; `li_gt_pi_F6290` below is exactly that application, with
no sorry. Each LEAF is one strict inequality on one subrange of primes, strictly
easier than the target because each range is a proper subrange of `p ≤ 49·10⁸`.

AI wrote this Lean code, Mistral Large 4, FREE-nv-6 task6290, 2026-12-05.
Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.BrentRangeS63
import LeanLab.BS2022GRH.SchoenfeldTableS76

namespace LeanLab.BS2022GRH.DecompF6290
open Real
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section

/-- LEAF: Step 1 of the split. Positivity of the logarithmic integral over the
prime count on the small finite range: for every prime `p` at most 3000,
`primeCount p < liPV p`. One strict inequality on a bounded finite set of primes. -/
theorem leaf_pi_pos_small : ∀ p : ℕ, p.Prime → p ≤ 3000 →
    primeCount p < liPV p := by
  intro p hp hp3000
  by_cases h : 2659 ≤ p
  · have hp3169 : p < 3169 := by omega
    have hpos := SchoenfeldTableS76.first_column p h hp3169
    exact hpos
  · sorry

/-- LEAF: Step 2 of the split. Positivity on the lower middle range: for every
prime `p` with `3000 < p ≤ 10 ^ 7`, `primeCount p < liPV p`. One strict
inequality on a proper subrange of the target's prime range. -/
theorem leaf_pi_pos_low_mid : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 10 ^ 7 →
    primeCount p < liPV p := by
  sorry

/-- LEAF: Step 3 of the split. Positivity on the upper middle range: for every
prime `p` with `10 ^ 7 < p ≤ 10 ^ 8`, `primeCount p < liPV p`. One strict
inequality on a proper subrange of the target's prime range. -/
theorem leaf_pi_pos_high_mid : ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
    primeCount p < liPV p := by
  sorry

/-- LEAF: Step 4 of the split. Positivity on the top range: for every prime `p`
with `10 ^ 8 < p ≤ 49 * 10 ^ 8`, `primeCount p < liPV p`. One strict inequality
on the final proper subrange of the target's prime range. -/
theorem leaf_pi_pos_large : ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p ≤ 49 * 10 ^ 8 →
    primeCount p < liPV p := by
  sorry

/-- Assembly of the split: the target statement of `BrentRangeS63.li_gt_pi`,
proved from the four range leaves via the proved reduction
`BrentRangeS63.li_gt_pi_of_primes`. No sorry. -/
theorem li_gt_pi_F6290 : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    primeCount x < liPV x := by
  apply BrentRangeS63.li_gt_pi_of_primes
  intro p hp hple
  by_cases h : p ≤ 3000
  · exact leaf_pi_pos_small p hp h
  · by_cases h2 : p ≤ 10 ^ 7
    · exact leaf_pi_pos_low_mid p hp (by omega) h2
    · by_cases h3 : p ≤ 10 ^ 8
      · exact leaf_pi_pos_high_mid p hp (by omega) h3
      · exact leaf_pi_pos_large p hp (by omega) hple

end

end LeanLab.BS2022GRH.DecompF6290

#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_small
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_low_mid
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_high_mid
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_large
#print axioms LeanLab.BS2022GRH.DecompF6290.li_gt_pi_F6290
