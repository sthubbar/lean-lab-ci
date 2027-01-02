/-
FALSE witness for `leaf_upper_short_majorant_exists` of
`LeanLab.BHP1997.SPLIT_upper_short_coefficient`.

The leaf asks for a coefficient family `b1` that obeys the divisor bound at exponent `B`,
obeys the short-interval character distribution clause at the exact left endpoint density
`omega (1 / c4) / c4 + upperDeletedIntegral omega eps`, and from some point on majorises
`upperG + upperJ` on every short interval.

The raw weight `upperRawWeight = g - h + j - kept` is at most `g + j` pointwise by
`leaf_upper_raw_weight_le_two_positive`, so any majorant of `g + j` also majorises the raw
weight.  The fixed center obstruction `upper_raw_fixed_center_impossible` proves that no
coefficient family can both majorise `upperRawWeight` on the short interval and satisfy the
distribution clause at that exact density: the raw weight exceeds the exact density main
term by `d * Y / (log x)^2` infinitely often.  Hence no such `b1` exists.

The negation is stated at the exact sealed type.  The cited inputs are supplied by
`DecompC165b.section3_mean_values` for `Thm4.Theorem4Paper` and `DecompC165a.lemma9` for
`MeanValue132.Lemma9`; the Buchstab model is `Task308.buchstab_model_exists`.  No `sorry`,
`axiom` or new definition is introduced.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_short_coefficient
import LeanLab.BHP1997.RefuteUpperExactPrefixTask895
import LeanLab.BHP1997.DecompC165b
import LeanLab.BHP1997.DecompC165a
import LeanLab.BHP1997.Decomp308a

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- Kernel-checked negation of the sealed leaf `leaf_upper_short_majorant_exists`. -/
theorem not_leaf_upper_short_majorant_exists :
    ¬ (type_of% @leaf_upper_short_majorant_exists) := by
  intro h
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have hε8 : (1 / 10 ^ 8 : ℝ) ≤ 1 / 10 ^ 8 := le_rfl
  have hB : (0 : ℝ) ≤ 0 := le_rfl
  exact leaf_upper_short_majorant_exists_false_task895 h4 h9 hω hz hB hε hε8
    (h h4 h9 hω hz hB hε hε8)

end LeanLab.BHP1997.DecompC165d
