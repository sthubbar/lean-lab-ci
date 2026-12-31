/-
Split of Decomp369a.bounded_prime_interval. The sealed file is unchanged.
The bounded interval input for the greedy descent: for natural y strictly above
2 times 10^10 minus 3 and at most 4 times 10^32, a prime p at most y with
28314000 times y minus p strictly below y.
The argument splits the real interval input at the 10^20 boundary: a descending
chain of primes covers real thresholds below 10^20, and the large-height row
covers from 10^20 to 4 times 10^32. The natural number conclusion then follows
by casting. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Ramare1995.Decomp369a

namespace LeanLab.Ramare1995.SPLIT_bounded_prime_interval
open LeanLab LeanLab.SchnirelmannConstant LeanLab.Ramare1995.Section9

/-- LEAF. The descending chain of primes below 10^20: for every real threshold x strictly
above 10726905041 and strictly below 10^20, the interval (x * (1 - 1/28314000), x] contains a
prime. Consecutive primes in the chain shrink by a factor better than (1 - 1/28314000), so one
of them lands in the interval. This is the below-10^20 half of the real interval input to the
greedy descent; the threshold 10726905041 is where the chain is certified to reach. -/
theorem leaf_chain_interval (x : ℝ) (hx : 10726905041 < x) (hx2 : x < (10 : ℝ) ^ 20) :
    ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 28314000) < p ∧ (p : ℝ) ≤ x := by
  simpa using prime_in_interval x hx hx2

/-- LEAF. The large-height interval row from 10^20 to 4 times 10^32: for every real threshold x
in that range, the interval (x * (1 - 1/28314000), x] contains a prime. This is the above-10^20
half of the real interval input to the greedy descent, restricted to the range the descent can
reach. -/
theorem leaf_large_interval (x : ℝ) (hx : (10 : ℝ) ^ 20 ≤ x) (hx2 : x ≤ (4 : ℝ) * 10 ^ 32) :
    ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 28314000) < p ∧ (p : ℝ) ≤ x := by
  simpa using prime_in_interval x hx hx2

private theorem gap_of_real_interval {y p : ℕ} (hp : (p : ℝ) ≤ (y : ℝ))
    (hl : (y : ℝ) * (1 - 1 / 28314000) < (p : ℝ)) :
    28314000 * (y - p) < y := by
  have hpy : p ≤ y := by exact_mod_cast hp
  have hc : (↑(y - p) : ℝ) = (y : ℝ) - p := Nat.cast_sub hpy
  have e : (y : ℝ) * (1 - 1 / 28314000) = y - y / 28314000 := by ring
  rw [e] at hl
  have h1 : (y : ℝ) - p < y / 28314000 := by linarith
  rw [lt_div_iff₀ (by norm_num)] at h1
  have h2 : (28314000 : ℝ) * (↑y - ↑p) < (y : ℝ) := by linarith
  rw [← hc] at h2
  exact_mod_cast h2

private theorem threshold_cast (y : ℕ) (hy : 2 * 10 ^ 10 - 3 < y) :
    (10726905041 : ℝ) < (y : ℝ) := by
  have h : (10726905041 : ℕ) < y := by omega
  exact_mod_cast h

/-- Bounded prime interval input for the greedy descent. Split into the chain half below 10^20
and the large-height half from 10^20 to 4 times 10^32, with the natural number cast proved here.
CONDITIONAL ON leaf_chain_interval and leaf_large_interval. -/
theorem bounded_prime_interval_split (y : ℕ) (hy : 2 * 10 ^ 10 - 3 < y) (hu : y ≤ 4 * 10 ^ 32) : ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ 28314000 * (y - p) < y := by
  have hbig : (10726905041 : ℝ) < (y : ℝ) := threshold_cast y hy
  rcases lt_or_ge (y : ℝ) ((10 : ℝ) ^ 20) with hlt | hge
  · obtain ⟨p, hpr, hl, hu'⟩ := leaf_chain_interval (y : ℝ) hbig hlt
    exact ⟨p, hpr, by exact_mod_cast hu', gap_of_real_interval hu' hl⟩
  · have hu' : (y : ℝ) ≤ (4 : ℝ) * 10 ^ 32 := by
      have hcast : (y : ℝ) ≤ ((4 * 10 ^ 32 : ℕ) : ℝ) := by exact_mod_cast hu
      have e : ((4 * 10 ^ 32 : ℕ) : ℝ) = (4 : ℝ) * 10 ^ 32 := by norm_num
      rwa [e] at hcast
    obtain ⟨p, hpr, hl, hu''⟩ := leaf_large_interval (y : ℝ) hge hu'
    exact ⟨p, hpr, by exact_mod_cast hu'', gap_of_real_interval hu'' hl⟩

end LeanLab.Ramare1995.SPLIT_bounded_prime_interval
