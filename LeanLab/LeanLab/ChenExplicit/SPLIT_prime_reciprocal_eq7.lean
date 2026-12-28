/-
AI-written Lean code for the OMOS split of prime_reciprocal_eq7.
The interval estimate for the reciprocal prime sum is split into the upper and
lower absolute halves of the explicit two-sided estimate, and assembled here.
No new definition is introduced; the target statement is kept unchanged.
-/
import LeanLab.ChenExplicit.Decomp1552a

open Finset Real MeasureTheory
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.D1552

/-- LEAF: the upper absolute half of the explicit two-sided reciprocal prime
estimate, at large arguments. For every real `x` at least `10372`, the sum of
`1/p` over primes `p < x` is at most `log log x` plus the Mertens constant
`Real.eulerMascheroniConstant + ∑' n, if n.Prime then ...` plus the two explicit
error terms `1/(10 log² x)` and `4/(15 log³ x)`. This bounds a cumulative sum
from above, not an interval difference. -/
theorem prime_reciprocal_abs_upper (x : ℝ) (hx : 10372 ≤ x) :
    ∑ p ∈ primesIco 2 x, (1 : ℝ) / p ≤
      log (log x) +
        (Real.eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
        1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) := by
  simpa using (LeanLab.ChenExplicit.prime_reciprocal_abs_upper x hx)

/-- LEAF: the lower absolute half of the explicit two-sided reciprocal prime
estimate. For every real `x` above `1`, the sum of `1/p` over primes `p < x`
is at least `log log x` plus the same Mertens constant minus the two explicit
error terms `1/(10 log² x)` and `4/(15 log³ x)`. This bounds a cumulative sum
from below and needs no lower cutoff on `x`. -/
theorem prime_reciprocal_abs_lower (x : ℝ) (hx : 1 < x) :
    log (log x) +
        (Real.eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
      1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3) ≤
    ∑ p ∈ primesIco 2 x, (1 : ℝ) / p := by
  simpa using (LeanLab.ChenExplicit.prime_reciprocal_abs_lower x hx)

/-- Membership in `primesIco a b`: primes `p` with `a ≤ p < b`. -/
private lemma mem_primesIco {a b : ℝ} {p : ℕ} :
    p ∈ primesIco a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  unfold primesIco
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hp, hprime, ha⟩
    exact ⟨hprime, ha, Nat.lt_ceil.mp hp⟩
  · rintro ⟨hprime, ha, hb⟩
    exact ⟨Nat.lt_ceil.mpr hb, hprime, ha⟩

/-- `primesIco a b` is the part of the cumulative prime set below `b` above `a`. -/
private lemma primesIco_eq_filter (a b : ℝ) :
    primesIco a b = (primesIco 2 b).filter (fun p : ℕ => a ≤ (p : ℝ)) := by
  ext p
  simp only [mem_primesIco, mem_filter]
  constructor
  · rintro ⟨hp, ha, hb⟩
    refine ⟨⟨hp, ?_, hb⟩, ha⟩
    exact_mod_cast hp.two_le
  · rintro ⟨⟨hp, _, hb⟩, ha⟩
    exact ⟨hp, ha, hb⟩

/-- The cumulative prime set below `a` is the part of the one below `b` with `p < a`. -/
private lemma primesIco_two_eq_filter (a b : ℝ) (hab : a ≤ b) :
    primesIco 2 a = (primesIco 2 b).filter (fun p : ℕ => ¬ (a ≤ (p : ℝ))) := by
  ext p
  simp only [mem_primesIco, mem_filter]
  constructor
  · rintro ⟨hp, h2, hlt⟩
    exact ⟨⟨hp, h2, lt_of_lt_of_le hlt hab⟩, not_le.mpr hlt⟩
  · rintro ⟨⟨hp, h2, _⟩, hnot⟩
    exact ⟨hp, h2, not_le.mp hnot⟩

/-- The interval prime sum is the difference of the two cumulative sums. -/
private lemma sum_primesIco_eq_sub (a b : ℝ) (hab : a ≤ b) :
    ∑ p ∈ primesIco a b, (1 : ℝ) / p =
      (∑ p ∈ primesIco 2 b, (1 : ℝ) / p) - ∑ p ∈ primesIco 2 a, (1 : ℝ) / p := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := primesIco 2 b)
    (p := fun p : ℕ => a ≤ (p : ℝ)) (f := fun p : ℕ => (1 : ℝ) / p)
  rw [← primesIco_eq_filter a b, ← primesIco_two_eq_filter a b hab] at hsplit
  linarith

/-- The explicit error `1/(10 t²) + 4/(15 t³)` is strictly decreasing in `t > 0`. -/
private lemma eps_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    1 / (10 * v ^ 2) + 4 / (15 * v ^ 3) <
      1 / (10 * u ^ 2) + 4 / (15 * u ^ 3) := by
  have h2 : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu.le (by norm_num)
  have h3 : u ^ 3 < v ^ 3 := pow_lt_pow_left₀ huv hu.le (by norm_num)
  have h1 : 1 / (10 * v ^ 2) < 1 / (10 * u ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h1' : 1 / (15 * v ^ 3) < 1 / (15 * u ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2' : 4 / (15 * v ^ 3) < 4 / (15 * u ^ 3) := by
    have h := mul_lt_mul_of_pos_left h1' (by norm_num : (0 : ℝ) < 4)
    calc 4 / (15 * v ^ 3) = 4 * (1 / (15 * v ^ 3)) := by ring
      _ < 4 * (1 / (15 * u ^ 3)) := h
      _ = 4 / (15 * u ^ 3) := by ring
  linarith

/-- The split assembly: subtract the lower cumulative bound at `a` from the
upper cumulative bound at `b`, then use strict decrease of the explicit error
when `a < b`, and the empty interval when `a = b`. -/
theorem prime_reciprocal_eq7_split (a b : ℝ) (ha : 1 < a) (hb : 10372 < b) (hab : a ≤ b) :
    ∑ p ∈ primesIco a b, (1 : ℝ) / p <
      log (log b) - log (log a) + 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) := by
  set C : ℝ := Real.eulerMascheroniConstant +
    ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) with hC
  have hup := prime_reciprocal_abs_upper b (le_of_lt hb)
  have hlow := prime_reciprocal_abs_lower a ha
  rw [← hC] at hup hlow
  have hdiff := sum_primesIco_eq_sub a b hab
  have hloga : 0 < log a := log_pos ha
  have hmain : ∑ p ∈ primesIco a b, (1 : ℝ) / p ≤
      log (log b) - log (log a) +
        (1 / (10 * log a ^ 2) + 4 / (15 * log a ^ 3)) +
        (1 / (10 * log b ^ 2) + 4 / (15 * log b ^ 3)) := by
    linarith
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hlb : log a < log b := log_lt_log (by linarith) hlt
    have hmono := eps_lt hloga hlb
    have hE : 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) =
        2 * (1 / (10 * log a ^ 2) + 4 / (15 * log a ^ 3)) := by
      field_simp [hloga.ne']
      ring
    linarith
  · subst heq
    have hempty : primesIco a a = ∅ := by
      ext p
      simp only [mem_primesIco, Finset.notMem_empty]
      constructor
      · rintro ⟨_, hle, hlt⟩
        exact absurd hle (not_le.mpr hlt)
      · intro h
        exact h.elim
    rw [hempty]
    simp only [sum_empty]
    have hpos : 0 < 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) := by positivity
    have hcancel : log (log a) - log (log a) = 0 := sub_self _
    rw [hcancel, zero_add]
    exact hpos

end LeanLab.ChenExplicit.D1552
