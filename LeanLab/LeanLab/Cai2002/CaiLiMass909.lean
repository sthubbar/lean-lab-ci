import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Split118SieveTwoMertens

/-!
Shared logarithmic integral facts for the Cai sieve at page 603.
AI wrote the Lean code. Binary Goldbach is open.
-/

open Filter Finset Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- Li is nondecreasing on [2, ∞): the integrand 1/log t is positive there. -/
theorem li118_mono_split118TwoL (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    li118 a ≤ li118 b := by
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha) (hc a b ha hab)
  have hid : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    linarith
  have hnn : 0 ≤ ∫ t in a..b, f t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (one_div_pos.mpr this).le
  linarith

/-- Page 602 to 603: X ≥ 0 for large N, since each e in E has e < N/2 ≤ N - N^θ and Li increases
beyond 1. -/
theorem caiX_nonneg_split118TwoL : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 ≤ caiX118Two N 0.95 := by
  obtain ⟨N0, hN0⟩ := leaf118TwoH_endpoint
  refine ⟨N0, fun N hN => ?_⟩
  unfold caiX118Two
  apply Finset.sum_nonneg
  intro e he
  obtain ⟨hepos, h2⟩ := hN0 N hN e he
  have hle : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e := by
    have : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have he : (0 : ℝ) < e := by exact_mod_cast hepos
    exact div_le_div_of_nonneg_right (by linarith) he.le
  exact sub_nonneg.mpr (li118_mono_split118TwoL _ _ h2 hle)

end LeanLab.Cai2002
