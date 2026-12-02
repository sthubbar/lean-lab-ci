import LeanLab.HelfgottMajor.ZetaFiveBandApplication748
import LeanLab.HelfgottMajor.ZetaFirstStrip748

/-! The first zeta zero in the open strip. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Real Set

/-- The first positive zero in the open strip is simple, lies on the critical
line, and has ordinate strictly between 14.134 and 14.135. -/
theorem zeta_first_strip_zero_global :
    ∃ t : ℝ, 14.134 < t ∧ t < 14.135 ∧ riemannZeta (1/2+(t:ℂ)*I)=0 ∧
      analyticOrderNatAt riemannZeta (1/2+(t:ℂ)*I)=1 ∧
      ∀ z : ℂ, riemannZeta z=0 → 0<z.re → z.re<1 → 0<z.im → z.im≤14.2 →
        z=1/2+(t:ℂ)*I := by
  obtain ⟨t,tl,tu,hz,ho,hunique⟩ := zeta_first_strip_unique_simple
  refine ⟨t,tl,tu,hz,ho,?_⟩
  intro z h0 hr hr' hi hi'
  by_cases h14 : 14 ≤ z.im
  · exact hunique z h0 hr hr' h14 hi'
  have h10 := zeta_zero_height_above_ten h0 hr hr'
  rw [abs_of_pos hi] at h10
  by_cases hhalf : 1/2 ≤ z.re
  · exact (zeta_right_ten_fourteen_nonzero z hhalf hr'.le h10.le (le_of_not_ge h14) h0).elim
  · let u := 1-starRingEnd ℂ z
    have hu : riemannZeta u = 0 := ZetaFirstZero1123.zeta_zero_one_sub
      (ZetaFirstZero1123.zeta_zero_conj h0) (by simpa using hr) (by simpa using hr')
    exact (zeta_right_ten_fourteen_nonzero u (by simp [u,sub_re];linarith) (by simp [u,sub_re];linarith)
      (by simpa [u,sub_im] using h10.le) (by simpa [u,sub_im] using (le_of_not_ge h14)) hu).elim

/-- Every nontrivial zeta zero has absolute ordinate greater than 14.134. -/
theorem zeta_all_ordinates_first_bound {z : ℂ} (hz : riemannZeta z = 0)
    (hr : 0 < z.re) (hr' : z.re < 1) : 14.134 < |z.im| := by
  obtain ⟨t,tl,_,_,_,hu⟩ := zeta_first_strip_zero_global
  have pos (w : ℂ) (hw : riemannZeta w = 0) (h0 : 0 < w.re) (h1 : w.re < 1)
      (hp : 0 ≤ w.im) : 14.134 < w.im := by
    have h10 := zeta_zero_height_above_ten hw h0 h1
    rw [abs_of_nonneg hp] at h10
    by_cases h : w.im ≤ 14.2
    · have e := congrArg Complex.im (hu w hw h0 h1 (by linarith) h)
      rw [e]
      simpa using tl
    · linarith
  by_cases h : 0 ≤ z.im
  · rw [abs_of_nonneg h]
    exact pos z hz hr hr' h
  · have hc := pos (starRingEnd ℂ z) (ZetaFirstZero1123.zeta_zero_conj hz)
      (by simpa using hr) (by simpa using hr') (by simpa using (le_of_not_ge h))
    simpa [abs_of_neg (lt_of_not_ge h)] using hc

/-- The upper rectangle enclosure gives the full multiplicity bound through height twenty. -/
theorem zeta_height_twenty_of_upper_band
    (high : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 14.2 ≤ s.im → s.im ≤ 20 → riemannZeta s ≠ 0) :
    type_of% @ZeroCount1623.zeta_zero_mult_sum_height_twenty_le_one := by
  intro S hS
  apply zeta_first_box_multiplicity_proved S
  intro z hz
  obtain ⟨h0,hr,hr',hi,hu⟩ := hS z hz
  have h10 := zeta_zero_height_above_ten h0 hr hr'
  rw [abs_of_nonneg hi] at h10
  obtain ⟨t,tl,tu,_,_,hun⟩ := zeta_first_strip_zero_global
  have h14 : z.im ≤ 14.2 := by
    by_contra! hh
    by_cases half : 1/2 ≤ z.re
    · exact high z half hr'.le hh.le hu h0
    · let u := 1-starRingEnd ℂ z
      have hzero : riemannZeta u = 0 := ZetaFirstZero1123.zeta_zero_one_sub
        (ZetaFirstZero1123.zeta_zero_conj h0) (by simpa using hr) (by simpa using hr')
      exact high u (by simp [u,sub_re];linarith) (by simp [u,sub_re];linarith)
        (by simpa [u,sub_im] using hh.le) (by simpa [u,sub_im] using hu) hzero
  have e := congrArg Complex.im (hun z h0 hr hr' (by linarith) h14)
  refine ⟨h0,hr,hr',?_,?_⟩ <;> rw [e] <;> norm_num <;> linarith

end LeanLab.HelfgottMajor
