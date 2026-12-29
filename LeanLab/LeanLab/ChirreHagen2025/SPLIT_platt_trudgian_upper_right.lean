import LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight

namespace LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight

open scoped ComplexConjugate

/-- LEAF: the lower height band step: nonvanishing of zeta in the right half
of the critical strip for ordinates up to 2440000000000. -/
theorem leaf_height_upto_2440e9 (z : ℂ)
    (hhalf : 1 / 2 < z.re) (hhi : z.re < 1)
    (him : 0 < z.im) (hheight : z.im ≤ 2440000000000) :
    riemannZeta z ≠ 0 := by
  sorry

/-- LEAF: the middle height band step: nonvanishing of zeta in the right half
of the critical strip for ordinates above 2440000000000 and up to 3000000000000. -/
theorem leaf_height_2440e9_to_3000e9 (z : ℂ)
    (hhalf : 1 / 2 < z.re) (hhi : z.re < 1)
    (him : 2440000000000 < z.im) (hheight : z.im ≤ 3000000000000) :
    riemannZeta z ≠ 0 := by
  sorry

/-- LEAF: the top height band step: nonvanishing of zeta in the right half
of the critical strip for ordinates above 3000000000000 and up to 3000175332800. -/
theorem leaf_height_3000e9_to_top (z : ℂ)
    (hhalf : 1 / 2 < z.re) (hhi : z.re < 1)
    (him : 3000000000000 < z.im) (hheight : z.im ≤ 3000175332800) :
    riemannZeta z ≠ 0 := by
  sorry

/-- Assembly by splitting the verified ordinate range into three adjacent bands. -/
theorem platt_trudgian_upper_right_split (z : ℂ)
    (hhalf : 1 / 2 < z.re) (hhi : z.re < 1)
    (him : 0 < z.im) (hheight : z.im ≤ 3000175332800) :
    riemannZeta z ≠ 0 := by
  by_cases h1 : z.im ≤ 2440000000000
  · exact leaf_height_upto_2440e9 z hhalf hhi him h1
  · have h1' : 2440000000000 < z.im := lt_of_not_ge h1
    by_cases h2 : z.im ≤ 3000000000000
    · exact leaf_height_2440e9_to_3000e9 z hhalf hhi h1' h2
    · have h2' : 3000000000000 < z.im := lt_of_not_ge h2
      exact leaf_height_3000e9_to_top z hhalf hhi h2' hheight

end LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight
