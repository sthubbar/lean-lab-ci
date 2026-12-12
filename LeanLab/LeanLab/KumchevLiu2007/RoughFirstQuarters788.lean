/-
P0088 page 11 Lemma 3.4 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.RoughSecondWritten788
import LeanLab.KumchevLiu2007.SPLIT_lemma34_second_sum_dyadic_interior_Leaves
import LeanLab.KumchevLiu2007.SPLIT_sixth_root_quarters_by_H
import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_large_cutoff_quarters

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators

/-- P0088 page 11 Lemma 3.4. Both quarters inherit the left half
bound, for cutoffs on either side of the sixth root. -/
theorem rough_first_written_quarters (A : ℝ) (hA : 0 < A) :
    (type_of% (SixthTwin1122.leaf_lower_quarter_small_cutoff_real A hA)) ∧
    (type_of% (SixthTwin1122.leaf_upper_quarter_small_cutoff_real A hA)) ∧
    (type_of% (SixthTwin1122.leaf_lower_quarter_large_cutoff_real A hA)) ∧
    (type_of% (SixthTwin1122.leaf_upper_quarter_large_cutoff_real A hA)) := by
  obtain ⟨B0, hB0, hb⟩ := (rough_first_written_halves A hA).1
  have hsmall {X X0 ε z : ℝ} (hX0 : 2 ≤ X0) (hX : X0 ≤ X) (hε : 0 < ε)
      (hz : z ≤ windowY X ε ^ ((1 : ℝ) / 6)) : z ≤ windowY X ε ^ (1 / 6 + ε / 2) :=
    hz.trans (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow (by linarith) (by linarith))
      (by linarith))
  have hY0 {X X0 ε : ℝ} (hX0 : 2 ≤ X0) (hX : X0 ≤ X) : 0 ≤ windowY X ε :=
    Real.rpow_nonneg (by linarith) _
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 hz
    have hY := hY0 (ε := ε) hX0 hX
    exact (SixthQuartersByH1122.sub_le_half _ H z α _ _ le_rfl
      (by linarith) (by linarith)).trans
        (h X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 (hsmall hX0 hX hε hz))
  · intro B hB ε hε
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 hz
    have hY := hY0 (ε := ε) hX0 hX
    exact (SixthQuartersByH1122.sub_le_half _ H z α _ _ (by linarith)
      (by linarith) le_rfl).trans
        (h X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 (hsmall hX0 hX hε hz))
  · intro B hB ε hε
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 _ hz
    have hY := hY0 (ε := ε) hX0 hX
    exact (SixthQuartersByH1122.sub_le_half _ H z α _ _ le_rfl
      (by linarith) (by linarith)).trans (h X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 hz)
  · intro B hB ε hε
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 _ hz
    have hY := hY0 (ε := ε) hX0 hX
    exact (SixthQuartersByH1122.sub_le_half _ H z α _ _ (by linarith)
      (by linarith) le_rfl).trans (h X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 hz)

/-- P0088 page 11 Lemma 3.4. The written left half estimate includes
the intermediate length subrange. -/
theorem rough_first_left_middle_clean (A : ℝ) (hA : 0 < A) :
    type_of% (SixthQuartersByH1122.leaf_left_half_middle_H A hA) := by
  obtain ⟨B0, hB0, hb⟩ := (rough_first_written_halves A hA).1
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi _ _ α q a hcop hqlo hqhi hclose z hz2 hz
  exact h X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz2 hz

/-- P0088 page 15 display 52. The full dyadic prime block estimate restricts
to either half, including both intermediate length bands. -/
theorem rough_second_written_bands (A : ℝ) (hA : 0 < A) :
    (type_of% (Eq33RouteD.leaf_left_half_band A hA)) ∧
    (type_of% (Eq33RouteD.leaf_right_half_band A hA)) := by
  obtain ⟨B0, hB0, hb⟩ := lemma34_second_sum_dyadic_written_clean A hA
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε _
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi _ _ α q a hcop hqlo hqhi hclose M hM _ _
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (short_sum_sq_intervalIntegrable _ _ _ _ _)).trans
        (h X H hX hlo hhi α q a hcop hqlo hqhi hclose M hM)
  · intro B hB ε hε _
    obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo hhi _ _ α q a hcop hqlo hqhi hclose M hM _ _
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (short_sum_sq_intervalIntegrable _ _ _ _ _)).trans
        (h X H hX hlo hhi α q a hcop hqlo hqhi hclose M hM)

end LeanLab.KumchevLiu2007.BlockSplit628
