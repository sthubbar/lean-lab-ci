/-
P0069 pages 43 and 45. The tail of the weighted second moment.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04WeightedMeanValue

namespace LeanLab.BHP1997.DecompC165d
open MeasureTheory Set

/-- Auxiliary to P0069 pages 43 and 45. Control the high-frequency part of display 5.1.
CONDITIONAL on the linear bound for the cumulative energy on centered intervals. -/
theorem p04_weighted_tail_of_cumulative (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t)
    {H Y T a b : ℝ} (hH : 0 < H) (hHY : H ≤ Y) (hT : 0 < T) (ha : 0 ≤ a)
    (hbound : ∀ u ∈ Icc H Y, (∫ s in (-u)..u, f s) ≤ a * u + b) :
    (∫ t in (-Y)..(-H), f t / (T ^ 2 + t ^ 2)) +
        (∫ t in H..Y, f t / (T ^ 2 + t ^ 2)) ≤
      (Real.pi / 2 + 1) * a / H + b / H ^ 2 := by
  let fSym (t : ℝ) := f t + f (-t)
  let g (t : ℝ) := fSym (t + H)
  have hfc : Continuous fSym := hf.add (hf.comp continuous_neg)
  have hg : Continuous g := hfc.comp (continuous_id.add continuous_const)
  have reflect (v : ℝ → ℝ) (hv : Continuous v) (u z : ℝ) :
      (∫ t in u..z, v t + v (-t)) = (∫ t in u..z, v t) + (∫ t in (-z)..(-u), v t) := by
    rw [intervalIntegral.integral_add (f := v) (g := fun t => v (-t)) (hv.intervalIntegrable _ _)
      ((hv.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg]
  have hprefix (u : ℝ) (hu : u ∈ Icc 0 (Y - H)) :
      (∫ t in 0..u, g t) ≤ a * u + (a * H + b) := by
    have hs : u + H ∈ Icc H Y := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hp : 0 ≤ u + H := hH.le.trans hs.1
    calc
      _ = ∫ t in H..(u + H), fSym t := by
        exact (intervalIntegral.integral_comp_add_right fSym H).trans (by rw [zero_add])
      _ ≤ ∫ t in 0..(u + H), fSym t :=
        intervalIntegral.integral_mono_interval hH.le hs.1 le_rfl
          (Filter.Eventually.of_forall (fun t => add_nonneg (hf₀ t) (hf₀ (-t))))
          (hfc.intervalIntegrable _ _)
      _ = ∫ t in (-(u + H))..(u + H), f t := by
        rw [show (∫ t in 0..(u + H), fSym t) = (∫ t in 0..(u + H), f t + f (-t)) from rfl,
          reflect f hf, neg_zero, add_comm, intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      _ ≤ _ := (hbound (u + H) hs).trans_eq (by ring)
  have hw := p04_weighted_integral_of_cumulative g hg (sub_nonneg.mpr hHY) hH ha hprefix
  let v (t : ℝ) := f t / (T ^ 2 + t ^ 2)
  let vSym (t : ℝ) := v t + v (-t)
  have hv : Continuous v := hf.div (continuous_const.add (continuous_id.pow 2))
    (fun t => (show 0 < T ^ 2 + t ^ 2 by positivity).ne')
  let w (t : ℝ) := g t / (H ^ 2 + t ^ 2)
  have hwc : Continuous w := hg.div (continuous_const.add (continuous_id.pow 2))
    (fun t => (show 0 < H ^ 2 + t ^ 2 by positivity).ne')
  calc
    _ = ∫ t in H..Y, vSym t := by
      change (∫ t in (-Y)..(-H), v t) + (∫ t in H..Y, v t) = _
      rw [show (∫ t in H..Y, vSym t) = (∫ t in H..Y, v t + v (-t)) from rfl, reflect v hv, add_comm]
    _ = ∫ t in 0..(Y - H), vSym (t + H) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
    _ ≤ ∫ t in 0..(Y - H), w t := by
      apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hHY)
        (((hv.add (hv.comp continuous_neg)).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
        (hwc.intervalIntegrable _ _)
      intro t ht
      have ht₀ : 0 ≤ t := ht.1
      have hden : H ^ 2 + t ^ 2 ≤ T ^ 2 + (t + H) ^ 2 := by nlinarith [mul_nonneg hH.le ht₀, sq_nonneg T]
      dsimp [vSym, v, w, g, fSym]
      rw [neg_sq, ← add_div]
      exact div_le_div_of_nonneg_left (add_nonneg (hf₀ _) (hf₀ _)) (by positivity) hden
    _ ≤ a * (Real.pi / (2 * H)) + (a * H + b) / H ^ 2 := hw
    _ = _ := by field_simp; ring

/-- Auxiliary to P0069 page 43, display 5.1, and the weighted estimate on page 45.
CONDITIONAL on the centered cumulative estimate outside the core interval. -/
theorem p04_weighted_moment_core_tail (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t)
    {H Y T a b : ℝ} (hH : 0 < H) (hHY : H ≤ Y) (hT : 0 < T) (ha : 0 ≤ a)
    (hbound : ∀ u ∈ Icc H Y, (∫ s in (-u)..u, f s) ≤ a * u + b) :
    (∫ t in (-Y)..Y, f t / (T ^ 2 + t ^ 2)) ≤
      (∫ t in (-H)..H, f t) / T ^ 2 + ((Real.pi / 2 + 1) * a / H + b / H ^ 2) := by
  let v (t : ℝ) := f t / (T ^ 2 + t ^ 2)
  have hv : Continuous v := hf.div (continuous_const.add (continuous_id.pow 2))
    (fun t => (show 0 < T ^ 2 + t ^ 2 by positivity).ne')
  have hcore : (∫ t in (-H)..H, v t) ≤ (∫ t in (-H)..H, f t) / T ^ 2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on (by linarith)
      (hv.intervalIntegrable _ _) ((hf.div_const _).intervalIntegrable _ _)
    intro t _
    exact div_le_div_of_nonneg_left (hf₀ t) (sq_pos_of_pos hT) (le_add_of_nonneg_right (sq_nonneg t))
  have hleft : (∫ t in (-Y)..(-H), v t) + (∫ t in (-H)..H, v t) = ∫ t in (-Y)..H, v t :=
    intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  have hright : (∫ t in (-Y)..H, v t) + (∫ t in H..Y, v t) = ∫ t in (-Y)..Y, v t :=
    intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  have htail := p04_weighted_tail_of_cumulative f hf hf₀ hH hHY hT ha hbound
  change (∫ t in (-Y)..(-H), v t) + (∫ t in H..Y, v t) ≤ _ at htail
  change (∫ t in (-Y)..Y, v t) ≤ _
  linarith only [hcore, hleft, hright, htail]

end LeanLab.BHP1997.DecompC165d
