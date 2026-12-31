import LeanLab.RamareSaouter2003.Decomp290a

/-!
Split of `schoenfeld_lower`.

The lower bound for `psi Z - theta Z` is obtained by writing `psi Z - theta Z`
as the sum of the theta terms at the prime-power roots of `Z`, keeping the
first five terms for exponents two to six, and then controlling the resulting
sum of theta terms. No new definition, structure, instance or notation is
introduced. The sealed statement in `Decomp290a` is neither used nor assumed.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- LEAF. Step one, the prime-power decomposition: the theta terms at the
square, cube, fourth, fifth and sixth roots of `Z` are all contained in
`psi Z - theta Z`. This only isolates the prime power contributions and
does not contain the numerical coefficient. -/
theorem psi_sub_theta_terms_le (Z : ℝ) (hZ : 1 ≤ Z) :
    θ (√Z) + θ (Z ^ ((1 : ℝ) / 3)) + θ (Z ^ ((1 : ℝ) / 4)) +
        θ (Z ^ ((1 : ℝ) / 5)) + θ (Z ^ ((1 : ℝ) / 6)) ≤ ψ Z - θ Z := by
  sorry

/-- LEAF. Step two, the bounded range theta-sum estimate: for `121 <= Z`
and `Z <= 10^16` the theta terms at the roots of `Z` already dominate
`0.998697 * sqrt Z`. This is a theta-sum estimate on a bounded range and
does not mention `psi Z - theta Z`. -/
theorem theta_terms_ge_target_bounded (Z : ℝ) (hZ : 121 ≤ Z) (hZb : Z ≤ 10 ^ 16) :
    0.998697 * √Z ≤ θ (√Z) + θ (Z ^ ((1 : ℝ) / 3)) + θ (Z ^ ((1 : ℝ) / 4)) +
        θ (Z ^ ((1 : ℝ) / 5)) + θ (Z ^ ((1 : ℝ) / 6)) := by
  sorry

/-- LEAF. Step three, the large argument theta lower bound: for every real
`x >= 10^8`, `theta x` is at least `0.998697 * x`. This removes the prime
power terms for the large range. -/
theorem theta_ge_target_large (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    0.998697 * x ≤ θ x := by
  sorry

/-- The sealed lower bound assembled from the three leaves. -/
theorem schoenfeld_lower_split (Z : ℝ) (hZ : 121 ≤ Z) :
    0.998697 * √Z ≤ ψ Z - θ Z := by
  by_cases hbig : (10 : ℝ) ^ 16 ≤ Z
  · have hsqrt : (10 : ℝ) ^ 8 ≤ √Z := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num at hbig ⊢
      exact hbig
    have hL := theta_ge_target_large (√Z) hsqrt
    have hD := psi_sub_theta_terms_le Z (by linarith)
    have h1 := theta_nonneg (Z ^ ((1 : ℝ) / 3))
    have h2 := theta_nonneg (Z ^ ((1 : ℝ) / 4))
    have h3 := theta_nonneg (Z ^ ((1 : ℝ) / 5))
    have h4 := theta_nonneg (Z ^ ((1 : ℝ) / 6))
    linarith
  · have hZb : Z ≤ (10 : ℝ) ^ 16 := le_of_not_ge hbig
    have hT := theta_terms_ge_target_bounded Z hZ hZb
    have hD := psi_sub_theta_terms_le Z (by linarith)
    linarith

end LeanLab.RamareSaouter2003.Decomp290a
