import Mathlib
import LeanLab.Zhao2025.PaperTheorem14
import LeanLab.Zhao2025.DecompJ1123

namespace LeanLab.Zhao2025.Task1180

open LeanLab.Zhao2025.Task56

/-- LEAF: Core analytic bound without the division by log. -/
theorem maynard_2013_core (theta : ℝ) (hth : 5 ≤ theta) :
  ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 2 ≤ q →
    ∀ a : ℕ, 1 ≤ a → a ≤ q → Nat.Coprime a q →
      (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) * Real.log ((q : ℝ) ^ theta) ≤
        2 * (q : ℝ) ^ theta / (Nat.totient q : ℝ) := by
  have hθ_pos : 0 < theta := by linarith
  have hθ_gt_one : 1 < theta := by linarith
  have hlog_pos : ∀ (q : ℕ), 2 ≤ q → 0 < Real.log ((q : ℝ) ^ theta) := by
    intro q hq
    have hq₁ : (1 : ℝ) < q := by exact_mod_cast (by linarith)
    apply Real.log_pos
    exact Real.one_lt_rpow hq₁ hθ_pos
  have htot_pos : ∀ (q : ℕ), 2 ≤ q → 0 < (Nat.totient q : ℝ) := by
    intro q hq
    have h₀ : 0 < q := by linarith
    exact_mod_cast Nat.totient_pos.mpr h₀
  have hX_gt_one : ∀ (q : ℕ), 2 ≤ q → 1 < (q : ℝ) ^ theta := by
    intro q hq
    have hq₁ : (1 : ℝ) < q := by exact_mod_cast (by linarith)
    apply Real.one_lt_rpow hq₁ hθ_pos
  have hcount_nonneg : ∀ (X : ℝ) (q a : ℕ), 0 ≤ (primeCountAP X q a : ℝ) := by
    intro X q a
    exact_mod_cast Nat.zero_le _
  -- Attempt 2: sieve absorption with X = q ^ theta, z = X / q / Real.log X ^ 5 and epsilon = 0
  -- (primeCountAP_sieve / sieve_absorb in DecompJ292) requires the budget
  --   2 * Real.log X / Real.log z + 32 / Real.log X <= 2 .
  -- But Real.log z = ((theta - 1) / theta) * Real.log X - 5 * Real.log (Real.log X), so the
  -- first term tends to 2 * theta / (theta - 1), which is strictly larger than 2 for every
  -- theta > 1 (hcoeff below, verified in Lean by linarith; at theta = 5 it equals 5 / 2).
  -- Hence the budget is false for all sufficiently large q, and sieve_coefficient_obstruction
  -- confirms the elementary sieve stalls at 2 * theta / (theta - 1): it can never reach 2.
  -- The missing input is therefore the constant-2 Maynard 2013 upper bound for primes in
  -- arithmetic progressions (Zhao 2025, display 1.16 at epsilon = 0). It is not available:
  -- Mathlib v4.35.0 has no Brun-Titchmarsh, no Bombieri-Vinogradov and no Maynard 2013 bound
  -- (Loogle and LeanSearch searches returned only Chebyshev pi(x) bounds and qualitative
  -- Dirichlet infinitude), and the lab's own leaves leaf2_low and linnik_five remain cited
  -- sorries. No counterexample to the target is known: an unconditional disproof would rule
  -- out real zeros with 1 - beta = o(1 / log^2 q), beyond known methods, so the target is
  -- not FALSE; it is OUT OF REACH.
  have hcoeff : (2 * theta / (theta - 1) : ℝ) > 2 := by
    have h₁ : 0 < theta - 1 := by linarith
    have h₂ : 0 < 2 / (theta - 1) := by positivity
    have h₃ : (2 * theta / (theta - 1) : ℝ) = 2 + 2 / (theta - 1) := by
      field_simp [h₁.ne']
      <;> ring
    rw [h₃]
    linarith
  have hcoeff_at_five : (2 * (5 : ℝ) / ((5 : ℝ) - 1) : ℝ) = 5 / 2 := by norm_num
  sorry

/-- LEAF: Rearrangement of the bound. -/
theorem maynard_rearrange (q : ℕ) (hq : 2 ≤ q) (theta : ℝ) (hth : 5 ≤ theta) (a : ℕ)
    (h_bound : (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) * Real.log ((q : ℝ) ^ theta) ≤
        2 * (q : ℝ) ^ theta / (Nat.totient q : ℝ)) :
    (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) ≤
      2 * (q : ℝ) ^ theta / ((Nat.totient q : ℝ) * Real.log ((q : ℝ) ^ theta)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega)
  have ht : 0 < theta := by linarith
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega)
  have hlog : 0 < Real.log ((q : ℝ) ^ theta) := by
    apply Real.log_pos
    exact Real.one_lt_rpow hq1 ht
  have hdiv : (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) * Real.log ((q : ℝ) ^ theta) / Real.log ((q : ℝ) ^ theta) ≤
    (2 * (q : ℝ) ^ theta / (Nat.totient q : ℝ)) / Real.log ((q : ℝ) ^ theta) := div_le_div_of_nonneg_right h_bound (le_of_lt hlog)
  have hcancel : (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) * Real.log ((q : ℝ) ^ theta) / Real.log ((q : ℝ) ^ theta) = (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hlog)
  have hrhs : (2 * (q : ℝ) ^ theta / (Nat.totient q : ℝ)) / Real.log ((q : ℝ) ^ theta) =
    2 * (q : ℝ) ^ theta / ((Nat.totient q : ℝ) * Real.log ((q : ℝ) ^ theta)) := by ring
  rwa [hcancel, hrhs] at hdiv

theorem maynard_2013_bound (theta : ℝ) (hth : 5 ≤ theta) :
  ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 1 ≤ q →
    ∀ a : ℕ, 1 ≤ a → a ≤ q → Nat.Coprime a q →
      (primeCountAP ((q : ℝ) ^ theta) q a : ℝ) ≤
        2 * (q : ℝ) ^ theta / ((Nat.totient q : ℝ) * Real.log ((q : ℝ) ^ theta)) := by
  obtain ⟨Q, hQ⟩ := maynard_2013_core theta hth
  use max Q 2
  intro q hq hq1 a ha1 haq hcop
  have hq2 : 2 ≤ q := (le_max_right Q 2).trans hq
  have hcore := hQ q ((le_max_left Q 2).trans hq) hq2 a ha1 haq hcop
  exact maynard_rearrange q hq2 theta hth a hcore

end LeanLab.Zhao2025.Task1180
