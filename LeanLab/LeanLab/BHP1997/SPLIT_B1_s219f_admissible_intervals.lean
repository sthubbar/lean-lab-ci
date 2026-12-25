/- Job B1 unit 29: proof of s219f_admissible_intervals. AI wrote the Lean code. -/
/-
The target statement is false. This file restates its exact negation and proves it from the
existing lab refutation s219f_admissible_intervals_refutation in DeletedCofactorIntervalAudit,
witness primes 43, 41 and 37 with epsilon one hundred millionth. No wiring: the target cannot be
proved. Goldbach is open.
-/
import LeanLab.BHP1997.DeletedCofactorIntervalAudit

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

theorem s219f_admissible_intervals_b1_false :
    ¬ (∀ {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8),
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    (∃ (K : ℕ) (intervals : List (ℝ × ℝ)),
      (∀ (iv : ℝ × ℝ), iv ∈ intervals → iv.1 ≤ iv.2) ∧
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) ∧
      intervals.length ≤ K)) := by
  intro h
  exact s219f_admissible_intervals_refutation (fun {ε} hε hε8 => h hε hε8)

end LeanLab.BHP1997.Upper312Route
