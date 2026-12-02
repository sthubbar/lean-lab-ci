import LeanLab.HelfgottMajor.ZetaFiveBandApplication748
import LeanLab.HelfgottMajor.ZetaRectangle748

/-!
The zero exclusion through height fourteen used in the first zeta zero check.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Complex
open scoped ComplexConjugate

/-- Helfgott Part I page 86, after display 3.95. Every zero in the open
critical strip has absolute ordinate greater than fourteen. This part of
the first zero bound follows from the two verified rectangles. -/
theorem zeta_zero_height_above_fourteen_765 {s : ℂ} (hz : riemannZeta s = 0)
    (h0 : 0 < s.re) (h1 : s.re < 1) : 14 < |s.im| := by
  have hpos (z : ℂ) (hzero : riemannZeta z = 0) (ha : 0 < z.re) (hb : z.re < 1)
      (hc : 0 ≤ z.im) : 14 < z.im := by
    have ht := zeta_zero_height_above_ten hzero ha hb
    rw [abs_of_nonneg hc] at ht
    by_contra! h14
    by_cases hre : 1 / 2 ≤ z.re
    · exact zeta_right_ten_fourteen_nonzero z hre hb.le ht.le h14 hzero
    · let u := 1 - conj z
      have hu : riemannZeta u = 0 :=
        ZetaFirstZero1123.zeta_zero_one_sub (ZetaFirstZero1123.zeta_zero_conj hzero)
          (by simpa using ha) (by simpa using hb)
      have hure : u.re = 1 - z.re := by simp [u, sub_re]
      have huim : u.im = z.im := by simp [u, sub_im]
      exact zeta_right_ten_fourteen_nonzero u (by rw [hure]; linarith)
        (by rw [hure]; linarith) (by rw [huim]; exact ht.le) (by rwa [huim]) hu
  by_cases him : 0 ≤ s.im
  · rw [abs_of_nonneg him]
    exact hpos s hz h0 h1 him
  · have h := hpos (conj s) (ZetaFirstZero1123.zeta_zero_conj hz)
      (by simpa using h0) (by simpa using h1) (by simpa using le_of_not_ge him)
    simpa [abs_of_neg (lt_of_not_ge him)] using h

end LeanLab.HelfgottMajor
