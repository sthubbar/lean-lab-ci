import LeanLab.Pintz2018.Certificates117Core
import LeanLab.Pintz2018.MiddleFrequencyGrid853

/-!
# Pintz 2018, the complete certificate for Condition 2

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018

/-- SEALED TARGET certificate of Condition 2 for `G`, Lemma 5, arXiv 1804.09084v2 p.29
display 6.25; numerically tested min margin 0 at the corner a = b = 0 only, slopes at least
0.0075 in b and 0.024 in a on the box pi/2 < |t| < 8 -/
theorem G_condition2 (a b t : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 13) (hb0 : 0 ≤ b) (hb : b ≤ 5 / 4) :
    (Gc ((-b : ℂ) + (t : ℂ) * Complex.I)).re / (Gc (-b : ℂ)).re
      ≤ (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re / (Gc (a : ℂ)).re := by
  by_cases htail : 8 ≤ |t|
  · exact G_condition2_eight a b t ha0 ha hb0 hb htail
  by_cases hsmall : |t| ≤ Real.pi / 2
  · simpa only [← Complex.ofReal_neg, Gc_ofReal_re] using
      Gc_ratio_mono_small_frequency t (-b) a (by linarith) hsmall
  simp only [← Complex.ofReal_neg, Gc_ofReal_re]
  exact MiddleFrequency853.middle_frequency_compare (-b) a t
    ⟨neg_le_neg hb, neg_nonpos.mpr hb0⟩ ⟨ha0, ha⟩
    (lt_of_not_ge hsmall) (lt_of_not_ge htail)

end LeanLab.Pintz2018
