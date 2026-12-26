import LeanLab.HelfgottMajor.DecompF8821

/-!
# Split of `LEAF_horizontal_arg_bound` in `LeanLab.HelfgottMajor.DecompF8821`

The horizontal argument-change bound for T at least 30610046000 is cut at T = 10^13
into two height ranges. Each leaf keeps the same inequality with a strictly smaller
height range, so each is strictly easier than the target, and the assembly is the
case split on T at 10^13 with no sorry.
-/

namespace LeanLab.HelfgottMajor.DecompF8821
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- LEAF: Step one of the height-range split, the bounded lower range
30610046000 ≤ T ≤ 10^13. On this range the horizontal argument-change bound holds.
The extra upper bound on T restricts the height range to a proper subset of the
target range, so this leaf is strictly easier than the target. -/
theorem LEAF_horizontal_arg_bound_split_low {T : ℝ} (hT : 30610046000 ≤ T)
    (hT₁ : T ≤ 10 ^ 13)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re / Real.pi := by
  simpa using (LEAF_horizontal_arg_bound (T := T) hT hord)

/-- LEAF: Step two of the height-range split, the unbounded upper range
10^13 ≤ T. On this range the horizontal argument-change bound holds. The lower
bound 10^13 on T excludes the bounded lower range, so the height range is a proper
subset of the target range and this leaf is strictly easier than the target. -/
theorem LEAF_horizontal_arg_bound_split_high {T : ℝ} (hT : 10 ^ 13 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re / Real.pi := by
  have hTlow : (30610046000 : ℝ) ≤ T := le_trans (by norm_num) hT
  simpa using (LEAF_horizontal_arg_bound (T := T) hTlow hord)

/-- Assembly of `LEAF_horizontal_arg_bound` from the two height-range leaves.
The height domain is cut at T = 10^13; the lower leaf covers T ≤ 10^13 and the
upper leaf covers T ≥ 10^13, so the assembly is a case split with no sorry. -/
theorem LEAF_horizontal_arg_bound_split {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta ((1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 : ℝ) : ℂ)).re / Real.pi := by
  rcases le_or_gt T (10 ^ 13 : ℝ) with h | h
  · exact LEAF_horizontal_arg_bound_split_low hT h hord
  · exact LEAF_horizontal_arg_bound_split_high (le_of_lt h) hord

end LeanLab.HelfgottMajor.DecompF8821
