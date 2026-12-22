import LeanLab.BHP1997.UpperDeletedSlope
import LeanLab.BHP1997.SPLIT_upper_normalized_raw_conditions

/-!
P0069 pages 3 and 53. The exact-density refutations classify the full types of
three sealed lab leaves. The Buchstab witness rules out vacuity from the sieve
data. The equivalences make no claim about the truth of the cited inputs.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

/-- Page 3 display 1.8 and page 53. The full exact normalization claim holds
exactly when the conjunction of its two cited premises is false. -/
theorem upper_normalized_raw_conditions_iff_not_cited_inputs :
    (type_of% @upper_normalized_raw_conditions) ↔
      ¬ (Thm4.Theorem4Paper ∧ MeanValue132.Lemma9) := by
  constructor
  · rintro H ⟨h4, h9⟩
    obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
    have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
    exact upper_normalized_raw_conditions_refutation h4 h9 hω hz hε le_rfl
      (H h4 h9 hω hz hε le_rfl)
  · intro H h4 h9
    exact (H ⟨h4, h9⟩).elim

/-- Page 3 display 1.8 and page 53. The full exact upper majorant claim
has the same dependence on its two cited premises. -/
theorem upper_short_coefficient_iff_not_cited_inputs :
    (type_of% @upper_short_coefficient) ↔
      ¬ (Thm4.Theorem4Paper ∧ MeanValue132.Lemma9) := by
  constructor
  · rintro H ⟨h4, h9⟩
    obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
    have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
    have hB : (0 : ℝ) ≤ 0 := le_rfl
    exact upper_short_coefficient_refutation h4 h9 hω hz hB hε le_rfl
      (H h4 h9 hω hz hB hε le_rfl)
  · intro H h4 h9
    exact (H ⟨h4, h9⟩).elim

/-- Page 3 display 1.8 and page 53. The distribution-only leaf already forces
the conjunction of the two cited premises to be false. -/
theorem upper_split_rescaled_short_distribution_iff_not_cited_inputs :
    (type_of% @upper_split_rescaled_short_distribution) ↔
      ¬ (Thm4.Theorem4Paper ∧ MeanValue132.Lemma9) := by
  constructor
  · rintro H ⟨h4, h9⟩
    obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
    have hε : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
    obtain ⟨lam, _, _, ⟨X, hX⟩, hdist⟩ := H h4 h9 hω hz hε le_rfl
    apply upper_raw_fixed_center_impossible hω hz hε le_rfl
    refine ⟨upperNormCoeff _ lam, hdist, max X 4, fun x hx m hm => ?_⟩
    have hY := upper_Y_ge_two hε ((le_max_right _ _).trans hx)
    have hY' : (1 : ℝ) ≤ x ^ ((11 : ℝ) / 20 + 1 / 10 ^ 8) := by linarith
    have hraw := upper_raw_nonneg (1 / 10 ^ 8) hY' m
    have hlam := hX x ((le_max_left _ _).trans hx) m hm
    simp only [upperNormCoeff, hY, hm, and_self, ↓reduceIte]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam hraw
  · intro H h4 h9
    exact (H ⟨h4, h9⟩).elim

end LeanLab.BHP1997.DecompC165d
