import LeanLab.KumchevLiu2007.Recut968_SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- LEAF: low-height branch. Bounds the major-arc square energy for heights H
between the lower endpoint and the geometric midpoint threshold. -/
theorem reference_square_energy_low_H (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) (hη : 0 < η) (hη13 : η ≤ 1 / 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε ^ (5 / 6 + η / 2) * (Real.log X ^ B) ^ (-4 : ℤ) →
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α -
          S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
        D * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- LEAF: high-height branch. Bounds the major-arc square energy for heights H
between the geometric midpoint threshold and the upper endpoint. -/
theorem reference_square_energy_high_H (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) (hη : 0 < η) (hη13 : η ≤ 1 / 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (5 / 6 + η / 2) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α -
          S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
        D * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- LEAF: degenerate exponent step. Shows that the upper endpoint lies
strictly below the lower endpoint once eta exceeds one third. -/
theorem reference_square_energy_high_eta_empty (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) (hη : 0 < η)
    (hη13 : 1 / 3 < η) :
    ∀ᶠ X : ℝ in atTop,
      windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) <
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have ha : 0 < (7 : ℝ) / 12 + ε / 2 := by positivity
  have hY : windowY X ε = X ^ ((7 : ℝ) / 12 + ε / 2) := rfl
  have hY1 : 1 < windowY X ε := by
    rw [hY]
    exact Real.one_lt_rpow hX ha
  have hExp : (1 : ℝ) < 2 / 3 + η := by linarith
  have hYlt : windowY X ε < windowY X ε ^ (2 / 3 + η) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hY1 hExp
  have hP0 : 0 < Real.log X ^ B :=
    Real.rpow_pos_of_pos (Real.log_pos hX) B
  have hP : 0 < (Real.log X ^ B) ^ (-4 : ℤ) := zpow_pos hP0 (-4)
  exact mul_lt_mul_of_pos_right hYlt hP

theorem reference_square_energy_split (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) (hη : 0 < η) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B), ‖roughSum (windowY X ε) (Real.log X ^ B) α - S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤ D * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  by_cases hη13 : η ≤ 1 / 3
  · obtain ⟨D₁, hD₁, h₁⟩ := reference_square_energy_low_H B ε η hB hε hε56 hη hη13
    obtain ⟨D₂, hD₂, h₂⟩ := reference_square_energy_high_H B ε η hB hε hε56 hη hη13
    refine ⟨max D₁ D₂, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_⟩
    filter_upwards [h₁, h₂, eventually_ge_atTop (3 : ℝ)] with X h₁ h₂ hX
    intro H hlo hhi
    let P := Real.log X ^ B
    have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
    have hPow : 0 ≤ P ^ (-(1 / 2 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hP _)
    by_cases hmid : H ≤ windowY X ε ^ (5 / 6 + η / 2) * P ^ (-4 : ℤ)
    · have h := h₁ H hlo hmid
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hPow)
    · have hmid' : windowY X ε ^ (5 / 6 + η / 2) * P ^ (-4 : ℤ) ≤ H :=
        le_of_not_ge hmid
      have h := h₂ H hmid' hhi
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPow)
  · have hgt : 1 / 3 < η := lt_of_not_ge hη13
    have h₃ := reference_square_energy_high_eta_empty B ε η hB hε hε56 hη hgt
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [h₃] with X h₃
    intro H hlo hhi
    have hle : windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤
        windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := le_trans hlo hhi
    exact absurd hle (not_le_of_gt h₃)

end LeanLab.KumchevLiu2007.Task968
