import LeanLab.ExceptionalSet.SquareWaveSeries722
import LeanLab.ExceptionalSet.SPLIT_leaf_parity_trapezoid_fourier
import LeanLab.ExceptionalSet.SPLIT_leaf_square_wave_trig_approx

/-!
P0082 page 370 display 40. Exact supplies for the existing Fourier leaves.
Reuse the existing weight sums and finite truncation arguments with the
proved series. The quoted types inspect existing statements without using
their proof terms.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.Feed1122ParityCore

/-- The exact period two trapezoid series input of display 40. -/
theorem parity_trapezoid_series_supply :
    type_of% @Feed1122ParityCore.leaf_trapezoid_fourier_series := by
  simpa only [trapW] using parity_trapezoid_series

/-- The exact smoothed square wave series input of display 40. -/
theorem square_wave_series_supply :
    type_of% @U1539.leaf_smoothed_square_wave_series := by
  simpa only [sqW] using square_wave_series

/-- The exact finite trapezoid approximation input of display 40. -/
theorem parity_trapezoid_fourier :
    type_of% @Feed1122ParityCore.leaf_parity_trapezoid_fourier := by
  obtain ⟨C1, hC1, hser⟩ := parity_trapezoid_series_supply
  obtain ⟨C2, hC2, hsum⟩ := leaf_trapezoid_weight_sums
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun A hA hA4 H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser A hA hA4
  obtain ⟨hs1, hs2⟩ := hsum A hA hA4 H hH
  refine ⟨c, ?_, fun x => ?_⟩
  · calc (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖)
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, C1 * trapW A h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, trapW A h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 * A ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hs1 hC1.le
      _ = C1 * C2 * A ^ (-(1 / 2 : ℝ)) := by ring
  obtain ⟨T, hT0, hT1, hTeq, hTs⟩ := hx x
  have htail : ‖(T : ℂ) - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖ ≤
      C1 * C2 / (A * H) := by
    refine norm_sub_partial_le_of_hasSum hTs _ _ (fun S hS => ?_)
    calc (∑ h ∈ S, ‖c h * eC ((h : ℝ) / 2 * x)‖)
        = ∑ h ∈ S, ‖c h‖ := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [norm_mul, U1539.norm_eC, mul_one]
      _ ≤ ∑ h ∈ S, C1 * trapW A h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ S, trapW A h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 / (A * H)) := mul_le_mul_of_nonneg_left (hs2 S hS) hC1.le
      _ = C1 * C2 / (A * H) := by ring
  have hsplit : (if Even ⌊x⌋ then (1 : ℂ) else 0) -
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x) =
      ((if Even ⌊x⌋ then (1 : ℂ) else 0) - (T : ℂ)) +
      ((T : ℂ) - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)) := by ring
  by_cases hoff : A ≤ Int.fract x ∧ Int.fract x ≤ 1 - A
  · rw [if_pos hoff, hsplit, ← hTeq hoff.1 hoff.2, sub_self, zero_add]
    exact htail
  · rw [if_neg hoff, hsplit]
    refine (norm_add_le _ _).trans ?_
    have hind : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) - (T : ℂ)‖ ≤ 2 := by
      split_ifs
      · rw [show (1 : ℂ) - (T : ℂ) = ((1 - T : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    linarith

/-- The exact finite square wave approximation input of display 40. -/
theorem square_wave_trig_approx :
    type_of% @U1539.leaf_square_wave_trig_approx := by
  obtain ⟨C1, hC1, hser⟩ := square_wave_series_supply
  obtain ⟨C2, hC2, hsum⟩ := leaf_square_wave_weight_sums
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun Δ hΔ hΔ4 H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser Δ hΔ hΔ4
  obtain ⟨hs1, hs2⟩ := hsum Δ hΔ hΔ4 H hH
  refine ⟨c, ?_, fun x hx1 hx2 => ?_⟩
  · calc (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖)
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hs1 hC1.le
      _ = C1 * C2 * (1 + Real.log (1 / Δ)) := by ring
  obtain ⟨T, hTeq, hTs⟩ := hx x
  rw [← hTeq hx1 hx2]
  refine norm_sub_partial_le_of_hasSum hTs _ _ (fun S hS => ?_)
  calc (∑ h ∈ S, ‖c h * eC ((h : ℝ) / 2 * x)‖)
      = ∑ h ∈ S, ‖c h‖ := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [norm_mul, U1539.norm_eC, mul_one]
    _ ≤ ∑ h ∈ S, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
    _ = C1 * ∑ h ∈ S, sqW Δ h := by rw [Finset.mul_sum]
    _ ≤ C1 * (C2 / (Δ * H)) := mul_le_mul_of_nonneg_left (hs2 S hS) hC1.le
    _ = C1 * C2 / (Δ * H) := by ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.parity_trapezoid_series_supply

#print axioms LeanLab.ExceptionalSet.Task722.square_wave_series_supply

#print axioms LeanLab.ExceptionalSet.Task722.parity_trapezoid_fourier

#print axioms LeanLab.ExceptionalSet.Task722.square_wave_trig_approx
