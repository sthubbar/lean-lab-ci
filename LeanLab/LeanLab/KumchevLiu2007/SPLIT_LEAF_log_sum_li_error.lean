/-
Split of the sealed elementary comparison between a reciprocal-logarithm
sum and its integral.  One leaf gives a uniform discrepancy bound and the
other shows that the window envelope eventually dominates that bound.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, compare the sum and integral at one real endpoint.
The absolute discrepancy is at most four for every real w.  For w at most
two both sides are zero; for w above two, monotonicity of 1 / log controls
both the integer-endpoint discrepancy and the partial last interval. -/
theorem LEAF_log_sum_li_uniform (w : ℝ) :
    |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4 := by
  sorry

/-- LEAF: Step 2, show that the window envelope eventually dominates the
fixed discrepancy.  For positive A and ε there is a threshold above which
four is at most windowY X ε times (log X)^(-A). -/
theorem LEAF_log_sum_li_envelope (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X →
      (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
  have hc : 0 < (7 / 12 + ε / 2 : ℝ) := by linarith
  set c : ℝ := 7 / 12 + ε / 2 with hcdef
  have hδdef' : 0 < c / (2 * A) := by positivity
  set δ : ℝ := c / (2 * A) with hδdef
  have hδ : 0 < δ := hδdef'
  have hAδ : δ * A = c / 2 := by rw [hδdef]; field_simp
  refine ⟨max 2 ((4 * δ ^ (-A)) ^ (2 / c)), ?_⟩
  intro X hX
  have hx2 : (2 : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hxpos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_two hx2
  have hx1 : (1 : ℝ) < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos hx1
  have hlognn : 0 ≤ Real.log X := hlogpos.le
  have hwy : windowY X ε = X ^ c := rfl
  have hc2 : 0 < c / 2 := div_pos hc two_pos
  have h2c : 0 < 2 / c := div_pos two_pos hc
  have hbase : 0 ≤ 4 * δ ^ (-A) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.le _)
  -- The threshold makes X^(c/2) at least 4 * δ^(-A).
  have hkey : (4 : ℝ) * δ ^ (-A) ≤ X ^ (c / 2) := by
    have h5 : ((4 * δ ^ (-A)) ^ (2 / c) : ℝ) ≤ X :=
      le_trans (le_max_right _ _) hX
    have h6 : ((4 * δ ^ (-A)) ^ (2 / c) : ℝ) ^ (c / 2) ≤ X ^ (c / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase (2 / c)) h5 hc2.le
    have h7 : ((4 * δ ^ (-A)) ^ (2 / c) : ℝ) ^ (c / 2) = 4 * δ ^ (-A) := by
      rw [← Real.rpow_mul hbase (2 / c) (c / 2)]
      have e1 : (2 / c) * (c / 2) = 1 := by field_simp
      rw [e1, Real.rpow_one]
    rw [← h7]
    exact h6
  -- The logarithm power is at most X^(c/2) * δ^(-A).
  have hlogA : (Real.log X) ^ A ≤ X ^ (c / 2) * δ ^ (-A) := by
    have h1 : Real.log X ≤ X ^ δ / δ := Real.log_le_rpow_div hxpos.le hδ
    have h2 : (Real.log X) ^ A ≤ (X ^ δ / δ) ^ A :=
      Real.rpow_le_rpow hlognn h1 hA.le
    have h3 : (X ^ δ / δ) ^ A = X ^ (c / 2) * δ ^ (-A) := by
      rw [div_eq_mul_inv,
        Real.mul_rpow (Real.rpow_nonneg hxpos.le δ)
          (inv_nonneg.mpr hδ.le),
        ← Real.rpow_mul hxpos.le δ A, Real.inv_rpow hδ.le A,
        ← Real.rpow_neg hδ.le A, hAδ]
    calc (Real.log X) ^ A ≤ (X ^ δ / δ) ^ A := h2
      _ = X ^ (c / 2) * δ ^ (-A) := h3
  -- Assemble.
  have h4 : (4 : ℝ) * (Real.log X) ^ A ≤ X ^ c := by
    calc (4 : ℝ) * (Real.log X) ^ A
        ≤ 4 * (X ^ (c / 2) * δ ^ (-A)) :=
          mul_le_mul_of_nonneg_left hlogA (by norm_num)
      _ = (4 * δ ^ (-A)) * X ^ (c / 2) := by ring
      _ ≤ X ^ (c / 2) * X ^ (c / 2) := by
          nlinarith [hkey, Real.rpow_nonneg hxpos.le (c / 2)]
      _ = X ^ c := by
          rw [← Real.rpow_add hxpos (c / 2) (c / 2)]
          congr 1
          ring
  rw [hwy, Real.rpow_neg hlognn, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hlogpos A)]
  exact h4

/-- Exact sealed statement, assembled from the two leaves above. -/
theorem LEAF_log_sum_li_error_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) : ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X → |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)) - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨X₂, hX₂⟩ := LEAF_log_sum_li_envelope A hA ε hε
  refine ⟨1, X₂, zero_lt_one, ?_⟩
  intro X hX w _ _
  simpa only [one_mul, mul_assoc] using
    (LEAF_log_sum_li_uniform w).trans (hX₂ X hX)

end LeanLab.KumchevLiu2007.Task768e
