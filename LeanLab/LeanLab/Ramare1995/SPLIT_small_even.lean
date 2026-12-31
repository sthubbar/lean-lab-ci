/-
Split of the sealed small_even statement in Statements.lean into an assembly and open leaves.
The assembly reproduces the ascent argument: subtract 3, walk down prime by prime with the
effective short interval input, and finish inside the even Goldbach range. Each open leaf is
one of the two inputs that argument needs. Leaves are not proved here.
AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Ramare1995.Statements

open Finset
open scoped Classical

namespace LeanLab.Ramare1995
open LeanLab.SchnirelmannConstant

/-- LEAF: the effective short prime interval input feeding the ascent argument. For every
natural `y` above the explicit constant `10726905041` there is a prime `p` with `p ≤ y` and
`28314000 * (y - p) < y`. This is the step that produces each of the three primes subtracted
on the way down to the even Goldbach range, applied once at `n - 3`, once at the first
remainder, and once at the second remainder. -/
theorem leaf_short_prime_interval :
    ∀ y : ℕ, 10726905041 < y → ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ 28314000 * (y - p) < y := by
  sorry

/-- LEAF: the finite even Goldbach input closing the descent. Every even `n` with
`4 ≤ n ≤ 2 * 10 ^ 10` is a sum of two primes. This is the terminal step once the remainder
drops below the explicit bound after the prime subtractions. -/
theorem leaf_even_goldbach_two_e10 : EvenGoldbachUpTo (2 * 10 ^ 10) := by
  sorry

/-- Private helper: a prime above the short interval constant is odd. -/
private lemma odd_of_big {p y : ℕ} (hp : p.Prime) (hy : 10726905041 < y)
    (h : 28314000 * (y - p) < y) (hpy : p ≤ y) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; omega
  · exact h2

/-- The assembly, stated exactly as the target statement, proved from the leaves above
with no sorry of its own. Every even `n ≤ 10 ^ 30` is reduced to at most three prime
subtractions plus a terminal even Goldbach pair, giving at most six primes. -/
theorem small_even_split : ∀ n : ℕ, Even n → n ≤ 10 ^ 30 → AtMostPrimes 6 n := by
  intro n hn hle
  have hN2 : n % 2 = 0 := Nat.even_iff.mp hn
  rcases le_or_gt n (2 * 10 ^ 10) with hs | hb
  · exact (atMost2_of_even leaf_even_goldbach_two_e10 hn hs).mono (by norm_num)
  have P3 := AtMostPrimes.prime Nat.prime_three
  -- first short interval step at `n - 3`
  obtain ⟨p1, hp1, hp1le, h1⟩ := leaf_short_prime_interval (n - 3) (by omega)
  have o1 := odd_of_big hp1 (by omega) h1 hp1le
  set x1 := n - 3 - p1 with hx1
  rcases le_or_gt x1 (2 * 10 ^ 10) with s1 | b1
  · have hx := atMost2_of_even leaf_even_goldbach_two_e10
      (Nat.even_iff.mpr (show x1 % 2 = 0 by omega)) s1
    have this := (P3.add (AtMostPrimes.prime hp1)).add hx
    rw [show 3 + p1 + x1 = n by omega] at this
    exact this.mono (by norm_num)
  -- second short interval step at `x1`
  obtain ⟨p2, hp2, hp2le, h2⟩ := leaf_short_prime_interval x1 (by omega)
  have o2 := odd_of_big hp2 (by omega) h2 hp2le
  set x2 := x1 - p2 with hx2
  rcases le_or_gt x2 (2 * 10 ^ 10 - 3) with s2 | b2
  · have hx := atMost2_of_even leaf_even_goldbach_two_e10
      (Nat.even_iff.mpr (show (x2 + 3) % 2 = 0 by omega)) (by omega)
    have this := ((AtMostPrimes.prime hp1).add (AtMostPrimes.prime hp2)).add hx
    rw [show p1 + p2 + (x2 + 3) = n by omega] at this
    exact this.mono (by norm_num)
  -- third short interval step at `x2`
  obtain ⟨p3, hp3, hp3le, h3⟩ := leaf_short_prime_interval x2 (by omega)
  have o3 := odd_of_big hp3 (by omega) h3 hp3le
  set x3 := x2 - p3 with hx3
  have s3 : x3 ≤ 2 * 10 ^ 10 := by omega
  have hx := atMost2_of_even leaf_even_goldbach_two_e10
    (Nat.even_iff.mpr (show x3 % 2 = 0 by omega)) s3
  have this := ((((P3.add (AtMostPrimes.prime hp1)).add (AtMostPrimes.prime hp2)).add
    (AtMostPrimes.prime hp3)).add hx)
  rw [show 3 + p1 + p2 + p3 + x3 = n by omega] at this
  exact this

end LeanLab.Ramare1995
