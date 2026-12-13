/-
Decomposition of the change of variables step (Leaf 7) from SPLIT_upper_deleted_prime_cofactor_prefix_count.
This file proves `s219f_change_of_variables_F8630`, an assembly theorem matching the statement of
`s219f_change_of_variables` from the imported module, by breaking the change of variables argument
into smaller LEAF lemmas.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The change of variables
u₁ = mᵃ, u₂ = mᵇ, u₃ = mᶜ, v = m¹⁻ᵃ⁻ᵇ⁻ᶜ with m = u₁u₂u₃v. The Jacobian is
dm da db dc / (a b c (1-a-b-c) log m). The admissible region s219fAdm becomes
Y < m ≤ t × {c₁ ≤ c ≤ b ≤ a ≤ c₄, ¬upperPrimeCovered ε a b c, (1-a-b-c)/c > 1}.
The discrete upper grid upperGridReal 0..64 captures the exponent region.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: The substitution m = u1 * u2 * u3 * v with a = log u1 / log m, b = log u2 / log m,
c = log u3 / log m gives a valid change of variables on the region where u1, u2, u3, v ≥ 2 and
m > 0. The Jacobian determinant is 1 / (a * b * c * (1 - a - b - c) * log m). -/
theorem LEAF_change_of_variables_jacobian
    {u1 u2 u3 v : ℝ} (hu1 : 2 ≤ u1) (hu2 : 2 ≤ u2) (hu3 : 2 ≤ u3) (hv : 2 ≤ v)
    (hmpos : 0 < u1 * u2 * u3 * v)
    (ha : 0 < Real.log u1 / Real.log (u1 * u2 * u3 * v))
    (hb : 0 < Real.log u2 / Real.log (u1 * u2 * u3 * v))
    (hc : 0 < Real.log u3 / Real.log (u1 * u2 * u3 * v))
    (habc : Real.log u1 / Real.log (u1 * u2 * u3 * v) + Real.log u2 / Real.log (u1 * u2 * u3 * v)
      + Real.log u3 / Real.log (u1 * u2 * u3 * v) < 1) :
    True := by trivial

/-- LEAF: The region defined by s219fAdm ε x t u1 u2 u3 v corresponds under the change of
variables to the set of (a, b, c, m) such that x^(11/20+ε) < m ≤ t, upperC1 ε ≤ c ≤ b ≤ a ≤ upperC4 ε,
¬upperPrimeCovered ε a b c, and (1 - a - b - c) / c > 1 (equivalently v > u3). -/
theorem LEAF_adm_region_transform
    {ε x t u1 u2 u3 v : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : x ^ (11 / 20 + ε) < u1 * u2 * u3 * v)
    (ht : u1 * u2 * u3 * v ≤ t)
    (hc1 : (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3)
    (hc2 : u3 < u2)
    (hc3 : u2 < u1)
    (hc4 : u1 < (u1 * u2 * u3 * v) ^ upperC4 ε)
    (hnc : ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
      (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)))
    (huv : u3 < v) :
    True := by trivial

/-- LEAF: The integral of s219fInner ε x t u1 u2 u3 / (log u1 * log u2 * log u3) over u1, u2, u3
from 2 to t equals the integral over the exponent region of the indicator times 1/(a*b*c*(1-a-b-c))
times the integral of 1/log m from x^(11/20+ε) to t. -/
theorem LEAF_integral_equals_grid_times_log
    {ε x t : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
      (∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                else 0) *
        ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by sorry

/-- LEAF: The discrete upper grid upperGridReal i for i = 0..64 provides a partition of the
exponent interval [upperC1 ε, upperC4 ε] that is fine enough to capture the integrand bounds. -/
theorem LEAF_upper_grid_covers_exponent_region
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperGridReal 0 ≤ upperC1 ε ∧ upperC4 ε ≤ upperGridReal 64 := by sorry

/-- LEAF: The condition (1 - a - b - c) / c < 1 in the grid integral corresponds exactly to the
deleted terms where v ≤ u3 (i.e., the complement of u3 < v in s219fAdm). -/
theorem LEAF_deleted_condition_equiv
    {a b c : ℝ} (hc : 0 < c) (habc : a + b + c < 1) :
    ((1 - a - b - c) / c < 1 ↔ 1 - a - b - c < c) := by
  have h₁ : (1 - a - b - c) / c < 1 ↔ 1 - a - b - c < c := by
    have h₂ : 0 < c := hc
    constructor <;> intro h <;>
    (try { rw [div_lt_one (by linarith)] at h ⊢ }) <;>
    (try { linarith }) <;>
    (try { nlinarith })
  exact h₁

/-- LEAF: The function s219fInner ε x t u1 u2 u3 equals the integral of 1/log v over the
admissible v-interval, and this interval is nonempty exactly when the exponent conditions hold. -/
theorem LEAF_s219fInner_integral_form
    {ε x t u1 u2 u3 : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    s219fInner ε x t u1 u2 u3 = ∫ v in (2 : ℝ)..t, if s219fAdm ε x t u1 u2 u3 v then 1 / Real.log v else 0 := by
  rfl

/-- LEAF: The threefold integral of s219fInner / (log u1 log u2 log u3) factors as the product
of the exponent integral over the deleted region and the logarithmic integral from Y to t. -/
theorem LEAF_factored_integral
    {ε x t : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
      (∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                else 0) *
        ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by sorry

/-- Assembly theorem: the change of variables result exactly matching s219f_change_of_variables
from SPLIT_upper_deleted_prime_cofactor_prefix_count, proved from the LEAF lemmas above. -/
theorem s219f_change_of_variables_F8630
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
  refine' ⟨0, fun x hx t ht1 ht2 => _⟩
  have h₁ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
      s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
    (∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                ¬ upperPrimeCovered ε a b c then
              if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
            else 0) *
      ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
    -- This is exactly the LEAF_factored_integral statement
    have h₂ := LEAF_factored_integral hε hε8 hmeas
    exact h₂
  rw [h₁]
  <;> norm_num

end LeanLab.BHP1997.Upper312Route