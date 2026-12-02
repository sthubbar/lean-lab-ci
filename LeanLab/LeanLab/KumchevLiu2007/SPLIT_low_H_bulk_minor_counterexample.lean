/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.LowH628
import LeanLab.KumchevLiu2007.SPLIT_eventually_rough_mass_lower
import LeanLab.KumchevLiu2007.SPLIT_low_H_mass_exceeds_bulk_threshold
import LeanLab.KumchevLiu2007.SPLIT_low_H_dyadic_parameters
import LeanLab.KumchevLiu2007.SPLIT_half_reciprocal_minor

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter MeasureTheory Task556a
open scoped BigOperators Topology

/-- LEAF. Class MEDIUM. P0088 page 7 hypothesis A2.3 and page 16
display 53. In the sealed low H range at epsilon five sixths, the bulk
estimate with two log powers fails on a minor arc for every fixed B
and every positive constant. The witness uses H equal to N and X equal
to the square of twice N. This is a failure of the proposed extension
of A2.3 only. -/
theorem low_H_bulk_minor_counterexample {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      let X := (2 * (N : ℝ)) ^ 2
      let Y := windowY X (5 / 6)
      let P := Real.log X ^ B
      let α := 1 / (2 * P)
      X ^ (1 - (5 / 6 : ℝ)) < N ∧ (N : ℝ) ≤ X ∧ (N : ℝ) ≤ Y ∧
        (N : ℝ) < X ^ (7 / 18 + 5 / 6 : ℝ) ∧ α ∉ majorArcs N P ∧
        C * (N : ℝ) ^ 2 / Real.log X ^ (2 : ℝ) <
          ∫ t in Y / 4..Y, ‖roughShortSum Y P N α t‖ ^ 2 := by
  have hpar := tendsto_natCast_atTop_atTop.eventually (low_H_dyadic_parameters hB)
  have hscale := tendsto_natCast_atTop_atTop.eventually (low_H_mass_exceeds_bulk_threshold C hC.le)
  filter_upwards [hpar, hscale, eventually_rough_mass_lower, eventually_ge_atTop (2 : ℕ)]
    with N hp hs hm hn
  let X := (2 * (N : ℝ)) ^ 2
  let P := Real.log X ^ B
  let α := 1 / (2 * P)
  obtain ⟨hY, hlo, hHX, hhi, hP, hminor, hz⟩ := hp
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX0 : 0 ≤ X := sq_nonneg _
  have hroot : (N : ℝ) ≤ Real.sqrt X := by
    change (N : ℝ) ≤ Real.sqrt ((2 * (N : ℝ)) ^ 2)
    rw [Real.sqrt_sq (by positivity)]
    linarith
  dsimp only
  rw [hY]
  refine ⟨hlo, hHX, hHX, hhi, half_reciprocal_minor hP hminor, ?_⟩
  apply lt_of_not_ge
  intro he
  have hmass := Task628.small_H_bulk_bound_forces_mass X P N α (Real.log X) 2 C hX0 hn0 hroot he
  have hbound := hm _ hz
  rw [Real.rpow_two] at hmass
  exact (hs.trans_le hbound).not_ge hmass

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_bulk_minor_counterexample
