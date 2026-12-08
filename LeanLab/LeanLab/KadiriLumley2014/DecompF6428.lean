/-
Decomposition of the finite-height critical-line verification used by Kadiri and Lumley.
The source is page 11 Theorem 3.2 part a. Its height is 30610000000. The argument is split
into the two real-part inequalities. The assembly has no proof hole.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.ZeroInputs259

namespace LeanLab.KadiriLumley2014.Task259

open Real Set

/-- LEAF: Page 11 Theorem 3.2 part a, upper half. Platt 2011 finite-height verification to
H = 30610000000: every zero in the closed critical strip with positive imaginary part at most
30610000000 has real part at most one half. -/
theorem verified_height_re_le_half_F6428
    (z : ℂ) (hz : riemannZeta z = 0) (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1)
    (him0 : 0 ≤ z.im) (himH : z.im ≤ 30610000000) : z.re ≤ 1 / 2 := by
  sorry

/-- LEAF: Page 11 Theorem 3.2 part a, lower half. Platt 2011 finite-height verification to
H = 30610000000: every zero in the closed critical strip with positive imaginary part at most
30610000000 has real part at least one half. -/
theorem verified_height_re_ge_half_F6428
    (z : ℂ) (hz : riemannZeta z = 0) (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1)
    (him0 : 0 ≤ z.im) (himH : z.im ≤ 30610000000) : 1 / 2 ≤ z.re := by
  sorry

/-- Assembly of the finite-height critical-line verification from its two real-part
inequalities. -/
theorem published_verified_height_F6428 : VerifiedHeight 30610000000 := by
  intro z hz hre0 hre1 him0 himH
  have hle := verified_height_re_le_half_F6428 z hz hre0 hre1 him0 himH
  have hge := verified_height_re_ge_half_F6428 z hz hre0 hre1 him0 himH
  linarith

end LeanLab.KadiriLumley2014.Task259
