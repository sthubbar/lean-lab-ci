/-
Decomposition for Table 2 row 200, chunk 30, the even offsets 300000000 through
309999998, FREE-nv-12 task6728, SPLIT of cover_chunk30.
The argument: split the 10 million wide range into four 2.5 million wide leaves,
each leaf into five 500000 wide sieve windows, each window one kernel checked
shifted bitmap equality. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF window: coverage of the even offsets 300000000 through 300499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window600 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 300499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 300000000) (x1 := 300499998) (lo := 300000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 300500000 through 300999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window601 : ∀ x : ℕ, 300500000 ≤ x → x ≤ 300999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 300500000) (x1 := 300999998) (lo := 300500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 301000000 through 301499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window602 : ∀ x : ℕ, 301000000 ≤ x → x ≤ 301499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 301000000) (x1 := 301499998) (lo := 301000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 301500000 through 301999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window603 : ∀ x : ℕ, 301500000 ≤ x → x ≤ 301999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 301500000) (x1 := 301999998) (lo := 301500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 302000000 through 302499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window604 : ∀ x : ℕ, 302000000 ≤ x → x ≤ 302499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 302000000) (x1 := 302499998) (lo := 302000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: coverage of the even offsets 300000000 through 302499998, one quarter of the
chunk: every even offset in this 2.5 million wide subinterval has a prime
complement x + d with d in the offset list. Union of five 500000 wide kernel
checked sieve windows. -/
theorem leaf_chunk30_0 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 302499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 600 ≤ k := by omega
  have h2 : k ≤ 604 := by omega
  interval_cases k
  · exact window600 x (by omega) (by omega) he
  · exact window601 x (by omega) (by omega) he
  · exact window602 x (by omega) (by omega) he
  · exact window603 x (by omega) (by omega) he
  · exact window604 x (by omega) (by omega) he


/-- LEAF window: coverage of the even offsets 302500000 through 302999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window605 : ∀ x : ℕ, 302500000 ≤ x → x ≤ 302999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 302500000) (x1 := 302999998) (lo := 302500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 303000000 through 303499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window606 : ∀ x : ℕ, 303000000 ≤ x → x ≤ 303499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 303000000) (x1 := 303499998) (lo := 303000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 303500000 through 303999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window607 : ∀ x : ℕ, 303500000 ≤ x → x ≤ 303999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 303500000) (x1 := 303999998) (lo := 303500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 304000000 through 304499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window608 : ∀ x : ℕ, 304000000 ≤ x → x ≤ 304499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 304000000) (x1 := 304499998) (lo := 304000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 304500000 through 304999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window609 : ∀ x : ℕ, 304500000 ≤ x → x ≤ 304999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 304500000) (x1 := 304999998) (lo := 304500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: coverage of the even offsets 302500000 through 304999998, one quarter of the
chunk: every even offset in this 2.5 million wide subinterval has a prime
complement x + d with d in the offset list. Union of five 500000 wide kernel
checked sieve windows. -/
theorem leaf_chunk30_1 : ∀ x : ℕ, 302500000 ≤ x → x ≤ 304999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 605 ≤ k := by omega
  have h2 : k ≤ 609 := by omega
  interval_cases k
  · exact window605 x (by omega) (by omega) he
  · exact window606 x (by omega) (by omega) he
  · exact window607 x (by omega) (by omega) he
  · exact window608 x (by omega) (by omega) he
  · exact window609 x (by omega) (by omega) he


/-- LEAF window: coverage of the even offsets 305000000 through 305499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window610 : ∀ x : ℕ, 305000000 ≤ x → x ≤ 305499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 305000000) (x1 := 305499998) (lo := 305000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 305500000 through 305999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window611 : ∀ x : ℕ, 305500000 ≤ x → x ≤ 305999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 305500000) (x1 := 305999998) (lo := 305500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 306000000 through 306499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window612 : ∀ x : ℕ, 306000000 ≤ x → x ≤ 306499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 306000000) (x1 := 306499998) (lo := 306000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 306500000 through 306999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window613 : ∀ x : ℕ, 306500000 ≤ x → x ≤ 306999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 306500000) (x1 := 306999998) (lo := 306500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 307000000 through 307499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window614 : ∀ x : ℕ, 307000000 ≤ x → x ≤ 307499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 307000000) (x1 := 307499998) (lo := 307000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: coverage of the even offsets 305000000 through 307499998, one quarter of the
chunk: every even offset in this 2.5 million wide subinterval has a prime
complement x + d with d in the offset list. Union of five 500000 wide kernel
checked sieve windows. -/
theorem leaf_chunk30_2 : ∀ x : ℕ, 305000000 ≤ x → x ≤ 307499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 610 ≤ k := by omega
  have h2 : k ≤ 614 := by omega
  interval_cases k
  · exact window610 x (by omega) (by omega) he
  · exact window611 x (by omega) (by omega) he
  · exact window612 x (by omega) (by omega) he
  · exact window613 x (by omega) (by omega) he
  · exact window614 x (by omega) (by omega) he


/-- LEAF window: coverage of the even offsets 307500000 through 307999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window615 : ∀ x : ℕ, 307500000 ≤ x → x ≤ 307999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 307500000) (x1 := 307999998) (lo := 307500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 308000000 through 308499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window616 : ∀ x : ℕ, 308000000 ≤ x → x ≤ 308499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 308000000) (x1 := 308499998) (lo := 308000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 308500000 through 308999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window617 : ∀ x : ℕ, 308500000 ≤ x → x ≤ 308999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 308500000) (x1 := 308999998) (lo := 308500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 309000000 through 309499998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window618 : ∀ x : ℕ, 309000000 ≤ x → x ≤ 309499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 309000000) (x1 := 309499998) (lo := 309000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF window: coverage of the even offsets 309500000 through 309999998, one 500000 wide
sieve window of the shifted bitmap, kernel checked. -/
theorem window619 : ∀ x : ℕ, 309500000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 309500000) (x1 := 309999998) (lo := 309500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: coverage of the even offsets 307500000 through 309999998, one quarter of the
chunk: every even offset in this 2.5 million wide subinterval has a prime
complement x + d with d in the offset list. Union of five 500000 wide kernel
checked sieve windows. -/
theorem leaf_chunk30_3 : ∀ x : ℕ, 307500000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 615 ≤ k := by omega
  have h2 : k ≤ 619 := by omega
  interval_cases k
  · exact window615 x (by omega) (by omega) he
  · exact window616 x (by omega) (by omega) he
  · exact window617 x (by omega) (by omega) he
  · exact window618 x (by omega) (by omega) he
  · exact window619 x (by omega) (by omega) he


/-- Assembly of the four leaves above, no sorry: the four 2.5 million wide
leaves tile the chunk 300000000 through 309999998, so every even offset in the
chunk has a prime complement x + d with d in the offset list. -/
theorem cover_chunk30_F6728 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 302500000 with h | h
  · exact leaf_chunk30_0 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 305000000 with h' | h'
    · exact leaf_chunk30_1 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 307500000 with h'' | h''
      · exact leaf_chunk30_2 x (by omega) (by omega) he
      · exact leaf_chunk30_3 x (by omega) hx1 he

#print axioms window600
#print axioms leaf_chunk30_0
#print axioms leaf_chunk30_1
#print axioms leaf_chunk30_2
#print axioms leaf_chunk30_3
#print axioms cover_chunk30_F6728

end LeanLab.DtRS1998.Table2Band200
