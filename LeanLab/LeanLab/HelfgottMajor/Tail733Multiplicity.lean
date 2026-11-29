import LeanLab.HelfgottMajor.S2G4BoxFalseOfCount

namespace LeanLab.HelfgottMajor.Decomp269c

open Real Decomp269a

/-- The zero-shift transform on P0014 page 29, before display 3.76, is bounded away from zero
on a fixed high strip box. Applying the pointwise form of display 4.34 to a weighted term
on that box would force a uniform bound on the weight. -/
theorem multiplicity_le_uniform_of_zero_shift_envelope (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (m : ℝ), 0 < s.re → s.re < 1 →
      100 < |s.im| → |s.im| ≤ B → 0 ≤ m →
      m * ‖gaussianMellin 0 s‖ ≤ 4.226 * exp (-0.1598 * |s.im|) → m ≤ C := by
  obtain ⟨c, hc, hbox⟩ := DecompJ1153.gaussianMellin_zero_sq_lower_box 100 B (by norm_num)
  have hr : 0 < sqrt c := sqrt_pos.2 hc
  refine ⟨4.226 / sqrt c, by positivity, ?_⟩
  intro s m hs0 hs1 hmin hmax hm hweight
  have hnorm : sqrt c ≤ ‖gaussianMellin 0 s‖ :=
    (sqrt_le_left (norm_nonneg _)).mpr (hbox s hs0 hs1 hmin hmax)
  have he : exp (-0.1598 * |s.im|) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
  apply (le_div_iff₀ hr).mpr
  calc
    m * sqrt c ≤ m * ‖gaussianMellin 0 s‖ := mul_le_mul_of_nonneg_left hnorm hm
    _ ≤ 4.226 * exp (-0.1598 * |s.im|) := hweight
    _ ≤ 4.226 := by simpa using mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4.226)

end LeanLab.HelfgottMajor.Decomp269c
