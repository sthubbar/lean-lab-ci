/-
Split of `s219f_change_of_variables` into the three analytic steps used on page 53.
The first step removes inert lower limits. The second is the logarithmic product
substitution and its Jacobian. The third separates the resulting iterated integral.
No existing Lean file is edited. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF The lower-limit truncation step. On the admissible set, the smallest
factor is at least the product to the power `upperC1 ε`, and every other factor
is larger. For large `x`, the common lower limit therefore exceeds `2`, so the
three outer integrals and the indicator supported inner integral lose nothing
when their lower limits are raised. This step involves no substitution and no
integration over exponent coordinates. A concrete parameter instance is
`ε = 1 / 10 ^ 8`, `x = Real.exp 2`, and `t = x ^ (11 / 20 + ε)`. -/
theorem s219f_lower_limits_F9557
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ u1 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
          ∫ u2 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
            ∫ u3 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
              s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) := by
  sorry

/-- LEAF The logarithmic product substitution and Jacobian step. Put
`m = u1 * u2 * u3 * v`, `u1 = m ^ a`, `u2 = m ^ b`, `u3 = m ^ c`, and
`v = m ^ (1 - a - b - c)`. The four logarithmic weights and the four differentials
combine to `dm * da * db * dc / (a * b * c * (1 - a - b - c) * log m)`.
The admissible product lies between the two displayed endpoints, while the
exponent conditions become the deleted region and the cofactor comparison.
Boundary differences between strict and nonstrict inequalities have measure zero.
This is the only change-of-variables step, with the final Fubini separation removed.
The same parameter instance as in the truncation leaf gives nonvacuous ranges. -/
theorem s219f_logarithmic_jacobian_F9557
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
      q.2.1 ≤ q.1 ∧ q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u1 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
          ∫ u2 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
            ∫ u3 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
              s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ m in x ^ (11 / 20 + ε)..t,
          ∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0
                  else 1 / (a * b * c * (1 - a - b - c) * Real.log m)
                else 0) := by
  sorry

/-- LEAF The Fubini separation step. The transformed integrand is the product of
`1 / Real.log m` and an exponent integrand independent of `m`. Measurability of
the deleted set and boundedness of its reciprocal-polynomial weight permit the
four iterated integrals to be rearranged. Factoring the exponent integral then
gives exactly the requested product. No change of variables remains in this step.
For a concrete instance take the same parameters as above; the measurability
hypothesis is retained explicitly. -/
theorem s219f_fubini_factor_F9557
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
      q.2.1 ≤ q.1 ∧ q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ m in x ^ (11 / 20 + ε)..t,
          ∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0
                  else 1 / (a * b * c * (1 - a - b - c) * Real.log m)
                else 0) =
        (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) *
          ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
  sorry

/-- Assembly of the exact change-of-variables statement. The three equalities are
lower-limit truncation, the logarithmic product substitution, and Fubini separation.
The common threshold is the maximum of the three leaf thresholds. -/
theorem s219f_change_of_variables_F9557
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) *
          ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
  obtain ⟨C1, h1⟩ := s219f_lower_limits_F9557 hε hε8
  obtain ⟨C2, h2⟩ := s219f_logarithmic_jacobian_F9557 hε hε8 hmeas
  obtain ⟨C3, h3⟩ := s219f_fubini_factor_F9557 hε hε8 hmeas
  refine ⟨max C1 (max C2 C3), fun x hx t ht1 ht2 => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  calc
    (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ u1 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
          ∫ u2 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
            ∫ u3 in (x ^ (11 / 20 + ε)) ^ upperC1 ε..t,
              s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) :=
      h1 x hx1 t ht1 ht2
    _ = (∫ m in x ^ (11 / 20 + ε)..t,
          ∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0
                  else 1 / (a * b * c * (1 - a - b - c) * Real.log m)
                else 0) := h2 x hx2 t ht1 ht2
    _ = _ := h3 x hx3 t ht1 ht2

/-- Statement check against the sealed target. -/
example : type_of% @s219f_change_of_variables := @s219f_change_of_variables_F9557

end LeanLab.BHP1997.Upper312Route
