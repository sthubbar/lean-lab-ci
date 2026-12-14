/-
SPLIT of cover_chunk87 for FREE-nv-12 task8190.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk87 in LeanLab.DtRS1998.Table2Band200Leaves asks for
a prime small complement for every even x in [870000000, 879999998] from the
banded list offsets. This file splits the range into five consecutive blocks:

  block one   870000000 ≤ x ≤ 871999998  (2 000 000 range)
  block two   872000000 ≤ x ≤ 873999998  (2 000 000 range)
  block three 874000000 ≤ x ≤ 875999998  (2 000 000 range)
  block four  876000000 ≤ x ≤ 877999998  (2 000 000 range)
  block five  878000000 ≤ x ≤ 879999998  (2 000 000 range)

The five blocks cover the whole range, and each is strictly easier than the full
target because it covers a smaller interval. The intended proof of each block is
a union of four consecutive half-million shifted-bitmap window checks.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8190

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem winB1W0 :
    ∀ x : ℕ, 870000000 ≤ x → x ≤ 870499998 → 2 ∣ x - 870000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 870000000) (x1 := 870499998) (lo := 870000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB1W1 :
    ∀ x : ℕ, 870500000 ≤ x → x ≤ 870999998 → 2 ∣ x - 870500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 870500000) (x1 := 870999998) (lo := 870500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB1W2 :
    ∀ x : ℕ, 871000000 ≤ x → x ≤ 871499998 → 2 ∣ x - 871000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 871000000) (x1 := 871499998) (lo := 871000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB1W3 :
    ∀ x : ℕ, 871500000 ≤ x → x ≤ 871999998 → 2 ∣ x - 871500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 871500000) (x1 := 871999998) (lo := 871500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

/-- LEAF block one of five: every even offset from 870000000 through 871999998
has a prime small complement in the banded list. This is the union of the first
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_one :
    ∀ x : ℕ, 870000000 ≤ x → x ≤ 871999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hA0 : x < 870500000
  · exact winB1W0 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA1 : x < 871000000
  · exact winB1W1 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA2 : x < 871500000
  · exact winB1W2 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact winB1W3 x (by omega) h1 (Nat.dvd_sub he (by decide))

private theorem winB2W0 :
    ∀ x : ℕ, 872000000 ≤ x → x ≤ 872499998 → 2 ∣ x - 872000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 872000000) (x1 := 872499998) (lo := 872000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB2W1 :
    ∀ x : ℕ, 872500000 ≤ x → x ≤ 872999998 → 2 ∣ x - 872500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 872500000) (x1 := 872999998) (lo := 872500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB2W2 :
    ∀ x : ℕ, 873000000 ≤ x → x ≤ 873499998 → 2 ∣ x - 873000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 873000000) (x1 := 873499998) (lo := 873000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB2W3 :
    ∀ x : ℕ, 873500000 ≤ x → x ≤ 873999998 → 2 ∣ x - 873500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 873500000) (x1 := 873999998) (lo := 873500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

/-- LEAF block two of five: every even offset from 872000000 through 873999998
has a prime small complement in the banded list. This is the union of the second
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_two :
    ∀ x : ℕ, 872000000 ≤ x → x ≤ 873999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hA0 : x < 872500000
  · exact winB2W0 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA1 : x < 873000000
  · exact winB2W1 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA2 : x < 873500000
  · exact winB2W2 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact winB2W3 x (by omega) h1 (Nat.dvd_sub he (by decide))

private theorem winB3W0 :
    ∀ x : ℕ, 874000000 ≤ x → x ≤ 874499998 → 2 ∣ x - 874000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 874000000) (x1 := 874499998) (lo := 874000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB3W1 :
    ∀ x : ℕ, 874500000 ≤ x → x ≤ 874999998 → 2 ∣ x - 874500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 874500000) (x1 := 874999998) (lo := 874500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB3W2 :
    ∀ x : ℕ, 875000000 ≤ x → x ≤ 875499998 → 2 ∣ x - 875000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 875000000) (x1 := 875499998) (lo := 875000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB3W3 :
    ∀ x : ℕ, 875500000 ≤ x → x ≤ 875999998 → 2 ∣ x - 875500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 875500000) (x1 := 875999998) (lo := 875500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

/-- LEAF block three of five: every even offset from 874000000 through 875999998
has a prime small complement in the banded list. This is the union of the third
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_three :
    ∀ x : ℕ, 874000000 ≤ x → x ≤ 875999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hA0 : x < 874500000
  · exact winB3W0 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA1 : x < 875000000
  · exact winB3W1 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA2 : x < 875500000
  · exact winB3W2 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact winB3W3 x (by omega) h1 (Nat.dvd_sub he (by decide))

private theorem winB4W0 :
    ∀ x : ℕ, 876000000 ≤ x → x ≤ 876499998 → 2 ∣ x - 876000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 876000000) (x1 := 876499998) (lo := 876000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB4W1 :
    ∀ x : ℕ, 876500000 ≤ x → x ≤ 876999998 → 2 ∣ x - 876500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 876500000) (x1 := 876999998) (lo := 876500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB4W2 :
    ∀ x : ℕ, 877000000 ≤ x → x ≤ 877499998 → 2 ∣ x - 877000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 877000000) (x1 := 877499998) (lo := 877000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB4W3 :
    ∀ x : ℕ, 877500000 ≤ x → x ≤ 877999998 → 2 ∣ x - 877500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 877500000) (x1 := 877999998) (lo := 877500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

/-- LEAF block four of five: every even offset from 876000000 through 877999998
has a prime small complement in the banded list. This is the union of the fourth
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_four :
    ∀ x : ℕ, 876000000 ≤ x → x ≤ 877999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hA0 : x < 876500000
  · exact winB4W0 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA1 : x < 877000000
  · exact winB4W1 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA2 : x < 877500000
  · exact winB4W2 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact winB4W3 x (by omega) h1 (Nat.dvd_sub he (by decide))

private theorem winB5W0 :
    ∀ x : ℕ, 878000000 ≤ x → x ≤ 878499998 → 2 ∣ x - 878000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 878000000) (x1 := 878499998) (lo := 878000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB5W1 :
    ∀ x : ℕ, 878500000 ≤ x → x ≤ 878999998 → 2 ∣ x - 878500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 878500000) (x1 := 878999998) (lo := 878500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB5W2 :
    ∀ x : ℕ, 879000000 ≤ x → x ≤ 879499998 → 2 ∣ x - 879000000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 879000000) (x1 := 879499998) (lo := 879000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

private theorem winB5W3 :
    ∀ x : ℕ, 879500000 ≤ x → x ≤ 879999998 → 2 ∣ x - 879500000 →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 879500000) (x1 := 879999998) (lo := 879500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 he

/-- LEAF block five of five: every even offset from 878000000 through 879999998
has a prime small complement in the banded list. This is the union of the last
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_five :
    ∀ x : ℕ, 878000000 ≤ x → x ≤ 879999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hA0 : x < 878500000
  · exact winB5W0 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA1 : x < 879000000
  · exact winB5W1 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  by_cases hA2 : x < 879500000
  · exact winB5W2 x (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact winB5W3 x (by omega) h1 (Nat.dvd_sub he (by decide))

/-- The full chunk 87 coverage, assembled from the five consecutive block leaves.
Each block supplies the same existential witness required by the full target. -/
theorem cover_chunk87_F8190 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 879999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x < 872000000
  · exact leaf_chunk87_block_one x hx0 (by omega) he
  by_cases h2 : x < 874000000
  · exact leaf_chunk87_block_two x (by omega) (by omega) he
  by_cases h3 : x < 876000000
  · exact leaf_chunk87_block_three x (by omega) (by omega) he
  by_cases h4 : x < 878000000
  · exact leaf_chunk87_block_four x (by omega) (by omega) he
  exact leaf_chunk87_block_five x (by omega) hx1 he

#print axioms leaf_chunk87_block_one
#print axioms leaf_chunk87_block_two
#print axioms leaf_chunk87_block_three
#print axioms leaf_chunk87_block_four
#print axioms leaf_chunk87_block_five
#print axioms cover_chunk87_F8190

end LeanLab.DtRS1998.DecompF8190
