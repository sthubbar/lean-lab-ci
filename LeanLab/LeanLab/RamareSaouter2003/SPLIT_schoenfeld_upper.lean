import LeanLab.RamareSaouter2003.Decomp290a

/-!
Split of `schoenfeld_upper`.

The upper bound for `psi Z - theta Z` is obtained in two stages. First the
prime-power decomposition bounds `psi Z - theta Z` by the three sums
`psi (sqrt Z)`, `psi (Z ^ (1/3))` and `psi (Z ^ (1/5))`. Then the range of `Z`
is divided into three intervals and on each interval a leaf bounds the sum of
those three terms by the target right hand side. The sealed statement in
`Decomp290a` is neither used nor assumed. No new definition, structure,
instance or notation is introduced.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- LEAF. Step one for the small interval: for `1 <= Z` with `Z <= 10^4`,
the sum of the three prime-power root sums is bounded by the target right hand
side. This is a bounded-range sum estimate and contains no `psi Z - theta Z`
difference. -/
theorem psi_roots_sum_le_small (Z : ℝ) (hZ : 1 ≤ Z) (hZb : Z ≤ 10 ^ 4) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF. Step two for the middle interval: for `10^4 <= Z` with
`Z <= 10^8`, the sum of the three prime-power root sums is bounded by the
target right hand side. This is a bounded-range sum estimate and contains no
`psi Z - theta Z` difference. -/
theorem psi_roots_sum_le_mid (Z : ℝ) (hZ : 10 ^ 4 ≤ Z) (hZb : Z ≤ 10 ^ 8) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF. Step three for the large interval: for `10^8 <= Z`, the sum of the
three prime-power root sums is bounded by the target right hand side. This is
the large-argument sum estimate and contains no `psi Z - theta Z`
difference. -/
theorem psi_roots_sum_le_large (Z : ℝ) (hZ : 10 ^ 8 ≤ Z) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  sorry

/-- The sealed upper bound assembled from the three range leaves and the
prime-power decomposition. -/
theorem schoenfeld_upper_split (Z : ℝ) (hZ : 0 < Z) :
    ψ Z - θ Z ≤ 1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  by_cases h1 : Z ≤ 1
  · rw [psi_eq_zero_of_le_one h1, theta_eq_zero_of_le_one h1, sub_self]
    have hsqrt : 0 ≤ √Z := Real.sqrt_nonneg Z
    have hrpow : 0 ≤ Z ^ (1 / 3 : ℝ) := Real.rpow_nonneg hZ.le _
    have hA : 0 ≤ 1.001093 * √Z := mul_nonneg (by norm_num) hsqrt
    have hB : 0 ≤ 3 * Z ^ (1 / 3 : ℝ) := mul_nonneg (by norm_num) hrpow
    linarith
  · have h1' : 1 ≤ Z := le_of_not_ge h1
    have hdecomp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi Z
    have e2 : Z ^ (2 : ℝ)⁻¹ = √Z := by rw [Real.sqrt_eq_rpow]; norm_num
    have e3 : Z ^ (3 : ℝ)⁻¹ = Z ^ (1 / 3 : ℝ) := by norm_num
    have e5 : Z ^ (5 : ℝ)⁻¹ = Z ^ (1 / 5 : ℝ) := by norm_num
    rw [e2, e3, e5] at hdecomp
    by_cases h2 : Z ≤ 10 ^ 4
    · exact le_trans hdecomp (psi_roots_sum_le_small Z h1' h2)
    · have h2' : 10 ^ 4 ≤ Z := le_of_not_ge h2
      by_cases h3 : Z ≤ 10 ^ 8
      · exact le_trans hdecomp (psi_roots_sum_le_mid Z h2' h3)
      · exact le_trans hdecomp (psi_roots_sum_le_large Z (le_of_not_ge h3))

end LeanLab.RamareSaouter2003.Decomp290a
