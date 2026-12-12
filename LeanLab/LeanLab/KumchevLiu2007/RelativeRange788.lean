/-
P0088 pages 15 and 16, the two length conditions for the rough square sums.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteC

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Task556a

/-- P0088 pages 15 and 16. The relative lower length condition has a
nonempty slice below the written X based lower condition. In this instance
a fixed positive power gap dominates every logarithmic upper cutoff. -/
theorem relative_length_below_written (A : ℝ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X (1 / 10)
      let H := Y ^ (2 / 3 + 1 / 100 : ℝ)
      H ≤ Y / Real.log X ^ A ∧
        H < X ^ (7 / 18 + 1 / 10 : ℝ) := by
  let yExponent : ℝ := 7 / 12 + (1 / 10) / 2
  let hExponent : ℝ := yExponent * (2 / 3 + 1 / 100)
  have hGap : 0 < yExponent - hExponent := by norm_num [hExponent, yExponent]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually A (yExponent - hExponent) 1 hGap one_pos)
  refine ⟨max T 2, le_max_right _ _, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_right T _).trans hX
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL := Real.log_pos hX1
  have hLog : Real.log X ^ A ≤ X ^ (yExponent - hExponent) := by
    simpa only [one_mul] using hT X ((le_max_left T _).trans hX)
  change (X ^ yExponent) ^ (2 / 3 + 1 / 100 : ℝ) ≤
      X ^ yExponent / Real.log X ^ A ∧
    (X ^ yExponent) ^ (2 / 3 + 1 / 100 : ℝ) < X ^ (7 / 18 + 1 / 10 : ℝ)
  rw [← Real.rpow_mul hX0.le]
  change X ^ hExponent ≤ X ^ yExponent / Real.log X ^ A ∧
    X ^ hExponent < X ^ (7 / 18 + 1 / 10 : ℝ)
  constructor
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).2
    calc
      _ ≤ X ^ hExponent * X ^ (yExponent - hExponent) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hX0]
        congr 1
        ring
  · exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num [hExponent, yExponent])

end LeanLab.KumchevLiu2007.BlockSplit628
