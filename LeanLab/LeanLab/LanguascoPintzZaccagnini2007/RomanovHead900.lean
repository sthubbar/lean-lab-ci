import LeanLab.LanguascoPintzZaccagnini2007.Lemma61
import LeanLab.LanguascoPintzZaccagnini2007.Links

/-!
P0045 journal page 778, display 26. Khalfalah and Pintz pages 140 and 141,
displays 75 to 78. Exact mass of the first seven periods and the remaining budget.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical

/-- The complete Romanov contribution of orders through seven is rational.
The composite moduli 15 and 21 contribute at orders four and six. -/
theorem romanov_seven_periods900 :
    (∑' d : ℕ, if xi d ≤ 7 then seriesTerm d else 0) = 270199 / 152250 := by
  let S : Finset ℕ := {1, 3, 5, 7, 15, 21, 31, 127}
  have hset {d : ℕ} (hd : OddSqf d) (hm : xi d ≤ 7) : d ∈ S := by
    let k := xi d
    have hk : 1 ≤ k := (xi_spec hd.2.1).1
    have hkle : k ≤ 7 := hm
    have hdiv : d ∣ 2 ^ k - 1 := (xi_spec_sqf hd).2.2
    have h9 : ¬ 9 ∣ d := by
      intro h
      exact (Nat.squarefree_iff_prime_squarefree.mp hd.2.2) 3 Nat.prime_three h
    interval_cases k
    all_goals
      have hdmem := Nat.mem_divisors.mpr ⟨hdiv, by norm_num⟩
      first
        | change d ∈ (1 : ℕ).divisors at hdmem
          rw [show (1 : ℕ).divisors = {1} by decide] at hdmem
        | change d ∈ (3 : ℕ).divisors at hdmem
          rw [show (3 : ℕ).divisors = {1, 3} by decide] at hdmem
        | change d ∈ (7 : ℕ).divisors at hdmem
          rw [show (7 : ℕ).divisors = {1, 7} by decide] at hdmem
        | change d ∈ (15 : ℕ).divisors at hdmem
          rw [show (15 : ℕ).divisors = {1, 3, 5, 15} by decide] at hdmem
        | change d ∈ (31 : ℕ).divisors at hdmem
          rw [show (31 : ℕ).divisors = {1, 31} by decide] at hdmem
        | change d ∈ (63 : ℕ).divisors at hdmem
          rw [show (63 : ℕ).divisors = {1, 3, 7, 9, 21, 63} by decide] at hdmem
        | change d ∈ (127 : ℕ).divisors at hdmem
          rw [show (127 : ℕ).divisors = {1, 127} by decide] at hdmem
      simp only [mem_insert, mem_singleton] at hdmem
      simp only [S, mem_insert, mem_singleton]
      rcases hdmem with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        tauto
  have hxi {d k : ℕ} (hd : Odd d) (hk : 1 ≤ k) (hle : 2 ^ k ≡ 1 [MOD d])
      (hmin : ∀ j, 1 ≤ j → j < k → ¬ 2 ^ j ≡ 1 [MOD d]) : xi d = k :=
    le_antisymm (xi_le hk hle) (le_of_not_gt fun h => hmin _ (xi_spec hd).1 h (xi_spec hd).2)
  have h1 : xi 1 = 1 := hxi (by decide) (by decide) (by decide) (by omega)
  have h3 : xi 3 = 2 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j; decide)
  have h5 : xi 5 = 4 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have h7 : xi 7 = 3 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have h15 : xi 15 = 4 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have h21 : xi 21 = 6 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have h31 : xi 31 = 5 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have h127 : xi 127 = 7 := hxi (by decide) (by decide) (by decide) (by
    intro j hj hjk
    interval_cases j <;> decide)
  have hsPrime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : OddSqf p :=
    ⟨hp.pos, hp.odd_of_ne_two (by omega), hp.squarefree⟩
  have hsq15 : OddSqf 15 := ⟨by decide, by decide,
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨Nat.prime_three.squarefree,
      Nat.prime_five.squarefree⟩⟩
  have hsq21 : OddSqf 21 := ⟨by decide, by decide,
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr ⟨Nat.prime_three.squarefree,
      Nat.prime_seven.squarefree⟩⟩
  have hfPrime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : fd p = 1 / ((p : ℝ) - 2) := by
    simp [fd, hp.primeFactors, filter_singleton, hp2]
  have hf15 : fd 15 = 1 / 3 := by
    have h : (15 : ℕ).primeFactors = {3, 5} := by
      rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
      decide
    norm_num [fd, h, filter_insert, filter_singleton]
  have hf21 : fd 21 = 1 / 5 := by
    have h : (21 : ℕ).primeFactors = {3, 7} := by
      rw [show (21 : ℕ) = 3 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_three.primeFactors, Nat.prime_seven.primeFactors]
      decide
    norm_num [fd, h, filter_insert, filter_singleton]
  rw [tsum_eq_sum (s := S) (fun d hd => by
    by_cases hle : xi d ≤ 7
    · have hsq : ¬ OddSqf d := fun hs => hd (hset hs hle)
      simp [hle, seriesTerm, hsq]
    · simp [hle])]
  have hsq1 : OddSqf 1 := ⟨by decide, odd_one, squarefree_one⟩
  have hf1 : fd 1 = 1 := by simp [fd]
  change (∑ d ∈ ({1, 3, 5, 7, 15, 21, 31, 127} : Finset ℕ),
    if xi d ≤ 7 then seriesTerm d else 0) = _
  norm_num [Finset.sum_insert, h1, h3, h5, h7, h15, h21, h31, h127,
    seriesTerm, hsq1, hsq15, hsq21, hsPrime Nat.prime_three (by decide),
    hsPrime Nat.prime_five (by decide), hsPrime Nat.prime_seven (by decide),
    hsPrime (by decide : Nat.Prime 31) (by decide), hsPrime (by decide : Nat.Prime 127) (by decide),
    hf1, hfPrime Nat.prime_three (by decide), hfPrime Nat.prime_five (by decide),
    hfPrime Nat.prime_seven (by decide), hfPrime (by decide : Nat.Prime 31) (by decide),
    hfPrime (by decide : Nat.Prime 127) (by decide), hf15, hf21]

/-- The numerical bound of P0045 is equivalent to a bound just on orders
above seven. Both the finite contribution and the remaining budget are exact. -/
theorem lpz_lemma61_bound_iff_tail900 :
    Lemma61Bound ↔ (∑' d : ℕ, if 7 < xi d then seriesTerm d else 0) ≤ 496621 / 3045000 := by
  have h := (lemma61_proved : Summable seriesTerm)
  have hhead : Summable (fun d : ℕ => if xi d ≤ 7 then seriesTerm d else 0) :=
    (h.indicator {d | xi d ≤ 7}).congr (fun d => by simp [Set.indicator])
  have htail : Summable (fun d : ℕ => if 7 < xi d then seriesTerm d else 0) :=
    (h.indicator {d | 7 < xi d}).congr (fun d => by simp [Set.indicator])
  have hsum : (∑' d, seriesTerm d) =
      (∑' d : ℕ, if xi d ≤ 7 then seriesTerm d else 0) +
      ∑' d : ℕ, if 7 < xi d then seriesTerm d else 0 := by
    rw [← hhead.tsum_add htail]
    apply tsum_congr
    intro d
    by_cases hd : xi d ≤ 7 <;> simp [hd, not_lt_of_ge, lt_of_not_ge]
  unfold Lemma61Bound
  rw [hsum, romanov_seven_periods900]
  constructor <;> intro hb <;> linarith

#print axioms romanov_seven_periods900
#print axioms lpz_lemma61_bound_iff_tail900

end LeanLab.LPZ2007
