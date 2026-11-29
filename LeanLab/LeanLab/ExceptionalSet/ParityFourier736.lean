import LeanLab.ExceptionalSet.SPLIT_s5_S5_17c_smoothed_series
import LeanLab.ExceptionalSet.SPLIT_s5_S5_17d_trapezoid_series

/-!
Finite parity approximations in the setting of Brudern and Perelli 1998,
page 370, display 40. These proofs use the verified full Fourier series
and the finite weight estimates of the lab.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.Feed1122ParityCore

/-- Truncation of a Fourier series with a coefficient majorant. -/
private theorem fourier_tail {c : ℤ → ℂ} {w : ℤ → ℝ} {T : ℂ} {K R x : ℝ}
    (s : Finset ℤ) (hK : 0 ≤ K) (hc : ∀ h, ‖c h‖ ≤ K * w h)
    (htail : ∀ t : Finset ℤ, Disjoint t s → ∑ h ∈ t, w h ≤ R)
    (hseries : HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T) :
    ‖T - ∑ h ∈ s, c h * eC ((h : ℝ) / 2 * x)‖ ≤ K * R := by
  refine norm_sub_partial_le_of_hasSum hseries _ _ (fun t ht => ?_)
  calc
    _ = ∑ h ∈ t, ‖c h‖ := by simp only [norm_mul, norm_eC, mul_one]
    _ ≤ ∑ h ∈ t, K * w h := Finset.sum_le_sum (fun h _ => hc h)
    _ = K * ∑ h ∈ t, w h := by rw [Finset.mul_sum]
    _ ≤ K * R := mul_le_mul_of_nonneg_left (htail t ht) hK

/-- The sealed finite approximation to the even floor indicator. -/
theorem parity_trapezoid_fourier_exact : type_of% @leaf_parity_trapezoid_fourier := by
  obtain ⟨C₁, hC₁, hser⟩ := leaf_trapezoid_fourier_series_of_leaves
  obtain ⟨C₂, hC₂, hsum⟩ := leaf_trapezoid_weight_sums
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun A hA hA₄ H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser A hA hA₄
  obtain ⟨hs, ht⟩ := hsum A hA hA₄ H hH
  let s := Icc (-(H : ℤ)) H
  have hsbound : (∑ h ∈ s, ‖c h‖) ≤ C₁ * C₂ * A ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ ∑ h ∈ s, C₁ * trapW A h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C₁ * ∑ h ∈ s, trapW A h := by rw [Finset.mul_sum]
      _ ≤ C₁ * (C₂ * A ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hs hC₁.le
      _ = _ := by ring
  refine ⟨c, hsbound, fun x => ?_⟩
  obtain ⟨T, hT₀, hT₁, hTeq, hTs⟩ := hx x
  have htail := fourier_tail s hC₁.le hc ht hTs
  have htail' : ‖(T : ℂ) - ∑ h ∈ s, c h * eC ((h : ℝ) / 2 * x)‖ ≤ C₁ * C₂ / (A * H) := by
    simpa only [mul_div_assoc] using htail
  by_cases hoff : A ≤ Int.fract x ∧ Int.fract x ≤ 1 - A
  · rw [ite_eq_left hoff, ← hTeq hoff.1 hoff.2]
    exact htail'
  · rw [ite_eq_right hoff]
    have hind : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) - (T : ℂ)‖ ≤ 2 := by
      split_ifs
      · rw [show (1 : ℂ) - (T : ℂ) = ((1 - T : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    change ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
      ∑ h ∈ s, c h * eC ((h : ℝ) / 2 * x)‖ ≤ _
    have htri := (norm_add_le
      ((if Even ⌊x⌋ then (1 : ℂ) else 0) - (T : ℂ))
      ((T : ℂ) - ∑ h ∈ s, c h * eC ((h : ℝ) / 2 * x))).trans (add_le_add hind htail')
    simpa only [sub_add_sub_cancel] using htri

/-- The sealed finite approximation to the signed floor parity. -/
theorem square_wave_trig_approx_exact : type_of% @leaf_square_wave_trig_approx := by
  obtain ⟨C₁, hC₁, hser⟩ := leaf_smoothed_square_wave_series_of_leaves
  obtain ⟨C₂, hC₂, hsum⟩ := leaf_square_wave_weight_sums
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun Δ hΔ hΔ₄ H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser Δ hΔ hΔ₄
  obtain ⟨hs, ht⟩ := hsum Δ hΔ hΔ₄ H hH
  let s := Icc (-(H : ℤ)) H
  have hsbound : (∑ h ∈ s, ‖c h‖) ≤ C₁ * C₂ * (1 + Real.log (1 / Δ)) := by
    calc
      _ ≤ ∑ h ∈ s, C₁ * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C₁ * ∑ h ∈ s, sqW Δ h := by rw [Finset.mul_sum]
      _ ≤ C₁ * (C₂ * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hs hC₁.le
      _ = _ := by ring
  refine ⟨c, hsbound, fun x hx₁ hx₂ => ?_⟩
  obtain ⟨T, hTeq, hTs⟩ := hx x
  rw [← hTeq hx₁ hx₂]
  simpa only [mul_div_assoc] using (fourier_tail s hC₁.le hc ht hTs)

#print axioms fourier_tail

end LeanLab.ExceptionalSet.Task736
