/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.SPLIT_low_H_cutoff_witness

open Filter Real
namespace LeanLab.KumchevLiu2007.Task768

/-- LEAF. Class MEDIUM. P0088 page 15 after display 52 and page 16
display 53. Across all lengths in the sealed low H range, some fixed
positive auxiliary margin satisfies the Lemma 3.4 cutoff for all large X
exactly when the window parameter is below eleven twenty fourths. -/
theorem low_H_cutoff_feasible_iff {ε B : ℝ} (hε : 11 / 36 < ε) (hε' : ε ≤ 5 / 6)
    (hB : 0 < B) :
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (7 / 12 + ε / 2)
      ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y → H < X ^ (7 / 18 + ε) →
        Y ^ (1 / 6 + η / 2) ≤ H * Y ^ (-(1 / 2 : ℝ)) * Real.log X ^ (-(2 * B))) ↔
      ε < 11 / 24 := by
  constructor
  · rintro ⟨η, hη, hall⟩
    by_contra! hlarge
    obtain ⟨X, hw, hh⟩ := ((low_H_cutoff_witness ε B hlarge hε' hB).and hall).exists
    obtain ⟨hlo, hHX, hHY, hhi, hfail⟩ := hw
    exact (hfail η hη.le).not_ge (hh _ hlo hHX hHY hhi)
  · intro hsmall
    let θ := 7 / 12 + ε / 2
    let d := 1 - ε - θ * (2 / 3)
    have hθ : 0 < θ := by dsimp [θ]; linarith
    have hd : 0 < d := by dsimp [d, θ]; linarith
    have he : θ * (2 / 3 + d / θ / 2) + d / 2 = 1 - ε := by
      field_simp [ne_of_gt hθ]
      dsimp [d]
      ring
    refine ⟨d / θ, div_pos hd hθ, ?_⟩
    have hlog := (isLittleO_log_rpow_rpow_atTop (2 * B) (half_pos hd)).bound one_pos
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlog] with X hX hl
    have hX0 : 0 < X := zero_lt_one.trans hX
    have hL := Real.log_pos hX
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hl
    dsimp only
    intro H hlo _ _ _
    apply (low_H_cutoff_iff (Real.rpow_pos_of_pos hX0 θ) hL H B _).mpr
    calc
      _ ≤ (X ^ θ) ^ (2 / 3 + d / θ / 2) * X ^ (d / 2) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = X ^ (1 - ε) := by rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, he]
      _ ≤ H := hlo.le

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_cutoff_feasible_iff
