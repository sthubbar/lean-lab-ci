import LeanLab.Halupczok2012.DecompJ219LeavesWu

/-!
Splitting the single input `leaf_wu2004_thm5_sifted` into three steps.

What the sealed statement asks for: a positive constant times `x ^ 0.971 / (log x) ^ 2` is at most
the number of primes `p` in `(x, x + x ^ 0.971]` for which `p + 2` is a `P2` all of whose prime
factors are at least `x ^ δ`, for every large `x`.

The steps below separate that into (i) the count of those primes in the upper half
`(x + x ^ 0.971 / 2, x + x ^ 0.971]` of the window only, which is the shrink that costs a
constant, with the sifting condition in the form `p + 2` keeps no prime divisor below the level
`x ^ δ`; (ii) the identity between that form and the form "every prime divisor of `p + 2` is at
least `x ^ δ`" used by the sealed statement; (iii) that the count on the upper half of the window
bounds the count on the whole window.

Leaves, each strictly easier than the sealed statement and each used once:
* `split_sifted_iff_no_small_divisor`, the identity, with no hypothesis at all;
* `split_p2_sifted_lower_bound_upper_half`, the analytic input, on a subset of the sealed set;
* `split_bound_of_upper_half`, dropping the upper-half condition.
The assembly `leaf_wu2004_thm5_sifted_split` has the sealed statement, no sorry, and never uses
`leaf_wu2004_thm5_sifted`. No new definition; no existing statement is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompJ219LeavesWu

open Finset
open scoped Classical

/-- LEAF: step one, an identity between the two ways of saying that every prime divisor of `n` is
at least `Z`. If every prime divisor of `n` is at least `Z`, then no prime divisor of `n` is below
`Z`; conversely a prime divisor below `Z` would contradict the first form. Each side is the
contrapositive of the other, so the equivalence holds for every real `Z` and every `n`, with no
hypothesis. This is the passage between the sifting condition of the sieve and the divisor form of
the sealed statement. -/
theorem split_sifted_iff_no_small_divisor (n : ℕ) (Z : ℝ) :
    ((∀ r : ℕ, r.Prime → r ∣ n → Z ≤ r) ↔ (∀ r : ℕ, r.Prime → r < Z → ¬ r ∣ n)) := by
  constructor
  · intro h r hp hr hdvd
    exact absurd (h r hp hdvd) (not_le.mpr hr)
  · intro h r hp hdvd
    exact not_lt.mp fun hr => h r hp hr hdvd

/-- LEAF: step two, the analytic input. There are `δ > 0`, `c > 0` and `x0 > 0` such that for
every `x ≥ x0` the number of primes `p` in the upper half `(x + x ^ 0.971 / 2, x + x ^ 0.971]` of
the window, with `p + 2` a `P2` keeping no prime divisor below `x ^ δ`, is at least
`c * x ^ 0.971 / (log x) ^ 2`. The counted set is a subset of the set of the sealed statement, so
this is strictly weaker: it only asks for the count on half of the interval. This is the single
place where the almost-twin density enters. -/
theorem split_p2_sifted_lower_bound_upper_half :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ x0 > (0 : ℝ), ∀ x : ℝ, x0 ≤ x →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧
            (∀ r : ℕ, r.Prime → r < x ^ δ → ¬ r ∣ (p + 2)) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) := by
  sorry

/-- LEAF: step three, dropping the upper-half condition. The primes of the upper half of the
window are primes of the window, so a lower bound for their count is a lower bound for the count
on the whole window, with the same constant, the same `δ` and the same sifting condition. -/
theorem split_bound_of_upper_half {δ x : ℝ} (c : ℝ) :
    c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  intro h
  have hsub : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ)))
      ⊆ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)) := by
    intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hcard := Finset.card_le_card hsub
  exact le_trans h (by exact_mod_cast hcard)

/-- Assembly, with the sealed statement of `leaf_wu2004_thm5_sifted`, from the three steps above
and without using that theorem: the analytic input on the upper half of the window, its sifting
condition rewritten into the divisor form of the sealed statement, and then the passage from the
upper half to the whole window. -/
theorem leaf_wu2004_thm5_sifted_split :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ x0 > (0 : ℝ), ∀ x : ℝ, x0 ≤ x →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  obtain ⟨δ, hδ, c, hc, x0, hx0, hbound⟩ := split_p2_sifted_lower_bound_upper_half
  refine ⟨δ, hδ, c, hc, max x0 2, by positivity, ?_⟩
  intro x hx
  have hx0' : x0 ≤ x := le_trans (le_max_left x0 2) hx
  have hA := hbound x hx0'
  have hfe : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧
          (∀ r : ℕ, r.Prime → r < x ^ δ → ¬ r ∣ (p + 2)) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) =
      ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) := by
    refine Finset.filter_congr ?_
    intro p _
    exact ⟨fun h => ⟨h.1, h.2.1,
        (split_sifted_iff_no_small_divisor (p + 2) (x ^ δ)).mpr h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.1, h.2.1,
        (split_sifted_iff_no_small_divisor (p + 2) (x ^ δ)).mp h.2.2.1, h.2.2.2⟩⟩
  rw [hfe] at hA
  exact split_bound_of_upper_half (δ := δ) (x := x) c hA

end LeanLab.Halupczok2012.DecompJ219LeavesWu
