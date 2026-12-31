import LeanLab.RamareSaouter2003.Decomp290a

/-!
Split of the verified height input in `Decomp290a`. The full range is cut into
three height bands, each verified separately and then assembled by case split.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- LEAF. Low height band: every zero of zeta in the open strip with
imaginary part of absolute value at most 1.1e9 lies on the critical line. -/
theorem verified_height_low : RHUpTo 1100000000 := by
  sorry

/-- LEAF. Middle height band: a zero of zeta in the open strip whose
imaginary part has absolute value strictly above 1.1e9 and at most 2.2e9
has real part 1/2. -/
theorem verified_height_mid (rho : ℂ) (hz : riemannZeta rho = 0)
    (h0 : 0 < rho.re) (h1 : rho.re < 1)
    (hlo : 1100000000 < |rho.im|) (hhi : |rho.im| ≤ 2200000000) :
    rho.re = 1 / 2 := by
  sorry

/-- LEAF. High height band: a zero of zeta in the open strip whose
imaginary part has absolute value strictly above 2.2e9 and at most 3.3e9
has real part 1/2. -/
theorem verified_height_high (rho : ℂ) (hz : riemannZeta rho = 0)
    (h0 : 0 < rho.re) (h1 : rho.re < 1)
    (hlo : 2200000000 < |rho.im|) (hhi : |rho.im| ≤ 3300000000) :
    rho.re = 1 / 2 := by
  sorry

/-- Verified height 3.3e9 assembled from the three height-band leaves. -/
theorem verified_height_split : RHUpTo 3300000000 := by
  intro rho hz h0 h1 him
  by_cases hlow : |rho.im| ≤ 1100000000
  · exact verified_height_low rho hz h0 h1 hlow
  · have hlo : (1100000000 : ℝ) < |rho.im| := not_le.mp hlow
    by_cases hmid : |rho.im| ≤ 2200000000
    · exact verified_height_mid rho hz h0 h1 hlo hmid
    · exact verified_height_high rho hz h0 h1 (not_le.mp hmid) him

end LeanLab.RamareSaouter2003.Decomp290a
