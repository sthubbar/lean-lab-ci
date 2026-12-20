import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_off_diagonal_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Measurability step: the moving-window predicate for one natural index
is a measurable set, with no sign or size restriction on the window parameter. -/
theorem LEAF_g_piece_window_diagonal_measurable (m : ℕ) (z : ℝ) :
    MeasurableSet {u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z} := by
  have h₁ : MeasurableSet {u : ℝ | u ≤ (m : ℝ)} := by
    apply measurableSet_le
    · exact measurable_id
    · exact measurable_const

  have h₂ : MeasurableSet {u : ℝ | (m : ℝ) ≤ u + u * z} := by
    apply measurableSet_le
    · exact measurable_const
    · exact Continuous.measurable2 continuous_add measurable_id (measurable_id.mul measurable_const)

  have h₃ : {u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z} = {u : ℝ | u ≤ (m : ℝ)} ∩ {u : ℝ | (m : ℝ) ≤ u + u * z} := by
    apply Set.ext
    intro u
    <;> rfl

  rw [h₃]
  exact MeasurableSet.inter h₁ h₂

/-- LEAF Single-term integrability step: measurability of one moving-window
predicate makes its constant diagonal square-norm term interval integrable. -/
theorem LEAF_g_piece_window_diagonal_term_intervalIntegrable
    (c : ℕ → ℂ) (m : ℕ) (z A B : ℝ)
    (hP : MeasurableSet {u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z}) :
    IntervalIntegrable
      (fun u => if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0)
      volume A B := by
  have hmeas : Measurable
      (fun u : ℝ => if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) :=
    Measurable.ite hP measurable_const measurable_const
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable ‖‖c m‖ ^ 2‖
    (Filter.Eventually.of_forall fun u => ?_)
  split_ifs <;> simp

/-- The diagonal interchange is assembled by applying finite-sum integration to
the single-term interval integrability leaves. -/
theorem LEAF_g_piece_window_diagonal_integral_interchange_split
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ∑ m ∈ S,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) =
      ∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0 := by
  classical
  exact intervalIntegral.integral_finsetSum (fun m _ =>
    LEAF_g_piece_window_diagonal_term_intervalIntegrable c m z A B
      (LEAF_g_piece_window_diagonal_measurable m z))

end LeanLab.BHP1997.DecompC165d
