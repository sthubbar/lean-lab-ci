/-
Split of `rs_pi_gt_div_log` in this folder: for every natural n at least 17, n / log n is
less than the prime counting function of n.

Three estimates carry the argument. The finite base covers 17 to 999 directly. Above that
height the index m = floor(n / log n) + 2 is chosen, the real inequality
m (log m + log log m) <= n holds at that index, and the m-th prime stays below
m (log m + log log m); so the m-th prime is at most n while m itself is already larger than
n / log n, which forces the prime count above n / log n. Each step is one LEAF below and
`rs_pi_gt_div_log_split` assembles them without the parent.
-/
import LeanLab.ChebyshevExplicit.Feed1122_Novelty1615_chebyshev_pi_bounds_from_96098

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: the finite base. Every natural n from 17 to 999 already satisfies the target inequality, checked over a finite range. -/
theorem leaf_finite_base (n : ℕ) (hn : 17 ≤ n) (hsmall : n < 1000) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the real index estimate. For n at least 1000 the index m = floor(n / log n) + 2 satisfies m (log m + log log m) <= n. -/
theorem leaf_index_log_product (n : ℕ) (hn : 1000 ≤ n) :
    let m : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 2
    (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤ (n : ℝ) := by
  sorry

/-- LEAF: the prime sequence upper bound. For every m at least 6 the m-th prime is below m (log m + log log m). -/
theorem leaf_nth_prime_upper (m : ℕ) (hm : 6 ≤ m) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) <
      (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  sorry

/-- For n at least 1000 the logarithm stays below n / 4, so n / log n is above 4. -/
private theorem log_le_quarter (n : ℕ) (hn : 1000 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : (0 : ℝ) < (n : ℝ) / 16 := by positivity
  have hsplit : Real.log (n : ℝ) = Real.log 16 + Real.log ((n : ℝ) / 16) := by
    have h := Real.log_mul (show (16 : ℝ) ≠ 0 by norm_num) hx.ne'
    rw [show (16 : ℝ) * ((n : ℝ) / 16) = n by ring] at h
    exact h
  have h16 : Real.log (16 : ℝ) ≤ 2.8 := by
    have h2 := Real.log_two_lt_d9
    have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hpow]
    linarith
  have htail : Real.log ((n : ℝ) / 16) ≤ (n : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos hx
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hsplit]
  nlinarith

/-- Assembly of the split: the target statement of `rs_pi_gt_div_log` from the three LEAF estimates above, without the parent. -/
theorem rs_pi_gt_div_log_split (n : ℕ) (hn : 17 ≤ n) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases hsmall : n < 1000
  · exact leaf_finite_base n hn hsmall
  · have hn1000 : 1000 ≤ n := by omega
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := log_le_quarter n hn1000
    have hfour : (4 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogpos]
      nlinarith [hlog16, show (0 : ℝ) ≤ n by positivity]
    have hfloor4 : 4 ≤ Nat.floor ((n : ℝ) / Real.log (n : ℝ)) := Nat.le_floor hfour
    set m : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 2 with hmdef
    have hm_ge : 6 ≤ m := by
      rw [hmdef]
      omega
    have hm_gt : (n : ℝ) / Real.log (n : ℝ) < (m : ℝ) := by
      have hlt1 : (n : ℝ) / Real.log (n : ℝ) <
          ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := by
        have h := Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))
        have hc : ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) =
            (Nat.floor ((n : ℝ) / Real.log (n : ℝ)) : ℝ) + 1 := by push_cast; ring
        rw [hc]
        exact h
      have hnat : Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 ≤ m := by
        rw [hmdef]
        omega
      have hle1 : ((Nat.floor ((n : ℝ) / Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hprod : (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) ≤ (n : ℝ) := by
      have h := leaf_index_log_product n hn1000
      dsimp only at h
      rwa [hmdef]
    have hp_lt : (Nat.nth Nat.Prime (m - 1) : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (leaf_nth_prime_upper m hm_ge) hprod
    have hp_le : Nat.nth Nat.Prime (m - 1) ≤ n := by
      exact_mod_cast (le_of_lt hp_lt)
    have hcount : Nat.primeCounting (Nat.nth Nat.Prime (m - 1)) = m := by
      have hb : Nat.count Nat.Prime (Nat.nth Nat.Prime (m - 1)) = m - 1 :=
        Nat.primeCounting'_nth_eq (m - 1)
      show Nat.count Nat.Prime (Nat.nth Nat.Prime (m - 1) + 1) = m
      rw [Nat.count_succ, hb]
      have hif : (if Nat.Prime (Nat.nth Nat.Prime (m - 1)) then (1 : ℕ) else 0) = 1 := by
        simp [Nat.prime_nth_prime]
      rw [hif]
      omega
    have hm_le_pi : m ≤ Nat.primeCounting n := by
      rw [← hcount]
      exact Nat.monotone_primeCounting hp_le
    have hm_le_pi_real : (m : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hm_le_pi
    linarith

end LeanLab.ChebyshevExplicit.Novelty1615
