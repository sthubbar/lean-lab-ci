/-
Table 2 row 200, banded list, coverage chunk 64, repair of unit free-gq-1 task6881.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 1280 to 1299 of the banded
list and their union, the even offsets 640000000 through 649999998, split into
the four quarters that DecompF6798.lean states as leaves. No sorry.

The window scheme is that of Table2Band200Windows0.lean and the chunk modules
Table2Band200Chunk0.lean to Table2Band200Chunk21.lean, applied to chunk 64:
one shifted bitmap of the banded list per half million, each one a kernel check,
and no number above B2 = 31700 ^ 2 is ever claimed prime.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 640000000 through 640499998. It proves primality
of small complements only. -/
theorem chunk64_w0 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 640499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 640000000) (x1 := 640499998) (lo := 640000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 640500000 through 640999998. It proves primality
of small complements only. -/
theorem chunk64_w1 : ∀ x : ℕ, 640500000 ≤ x → x ≤ 640999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 640500000) (x1 := 640999998) (lo := 640500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 641000000 through 641499998. It proves primality
of small complements only. -/
theorem chunk64_w2 : ∀ x : ℕ, 641000000 ≤ x → x ≤ 641499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 641000000) (x1 := 641499998) (lo := 641000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 641500000 through 641999998. It proves primality
of small complements only. -/
theorem chunk64_w3 : ∀ x : ℕ, 641500000 ≤ x → x ≤ 641999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 641500000) (x1 := 641999998) (lo := 641500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 642000000 through 642499998. It proves primality
of small complements only. -/
theorem chunk64_w4 : ∀ x : ℕ, 642000000 ≤ x → x ≤ 642499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 642000000) (x1 := 642499998) (lo := 642000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 642500000 through 642999998. It proves primality
of small complements only. -/
theorem chunk64_w5 : ∀ x : ℕ, 642500000 ≤ x → x ≤ 642999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 642500000) (x1 := 642999998) (lo := 642500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 643000000 through 643499998. It proves primality
of small complements only. -/
theorem chunk64_w6 : ∀ x : ℕ, 643000000 ≤ x → x ≤ 643499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 643000000) (x1 := 643499998) (lo := 643000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 643500000 through 643999998. It proves primality
of small complements only. -/
theorem chunk64_w7 : ∀ x : ℕ, 643500000 ≤ x → x ≤ 643999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 643500000) (x1 := 643999998) (lo := 643500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 644000000 through 644499998. It proves primality
of small complements only. -/
theorem chunk64_w8 : ∀ x : ℕ, 644000000 ≤ x → x ≤ 644499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 644000000) (x1 := 644499998) (lo := 644000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 644500000 through 644999998. It proves primality
of small complements only. -/
theorem chunk64_w9 : ∀ x : ℕ, 644500000 ≤ x → x ≤ 644999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 644500000) (x1 := 644999998) (lo := 644500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 645000000 through 645499998. It proves primality
of small complements only. -/
theorem chunk64_w10 : ∀ x : ℕ, 645000000 ≤ x → x ≤ 645499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 645000000) (x1 := 645499998) (lo := 645000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 645500000 through 645999998. It proves primality
of small complements only. -/
theorem chunk64_w11 : ∀ x : ℕ, 645500000 ≤ x → x ≤ 645999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 645500000) (x1 := 645999998) (lo := 645500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 646000000 through 646499998. It proves primality
of small complements only. -/
theorem chunk64_w12 : ∀ x : ℕ, 646000000 ≤ x → x ≤ 646499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 646000000) (x1 := 646499998) (lo := 646000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 646500000 through 646999998. It proves primality
of small complements only. -/
theorem chunk64_w13 : ∀ x : ℕ, 646500000 ≤ x → x ≤ 646999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 646500000) (x1 := 646999998) (lo := 646500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 647000000 through 647499998. It proves primality
of small complements only. -/
theorem chunk64_w14 : ∀ x : ℕ, 647000000 ≤ x → x ≤ 647499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 647000000) (x1 := 647499998) (lo := 647000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 647500000 through 647999998. It proves primality
of small complements only. -/
theorem chunk64_w15 : ∀ x : ℕ, 647500000 ≤ x → x ≤ 647999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 647500000) (x1 := 647999998) (lo := 647500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 648000000 through 648499998. It proves primality
of small complements only. -/
theorem chunk64_w16 : ∀ x : ℕ, 648000000 ≤ x → x ≤ 648499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 648000000) (x1 := 648499998) (lo := 648000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 648500000 through 648999998. It proves primality
of small complements only. -/
theorem chunk64_w17 : ∀ x : ℕ, 648500000 ≤ x → x ≤ 648999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 648500000) (x1 := 648999998) (lo := 648500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 649000000 through 649499998. It proves primality
of small complements only. -/
theorem chunk64_w18 : ∀ x : ℕ, 649000000 ≤ x → x ≤ 649499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 649000000) (x1 := 649499998) (lo := 649000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 649500000 through 649999998. It proves primality
of small complements only. -/
theorem chunk64_w19 : ∀ x : ℕ, 649500000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 649500000) (x1 := 649999998) (lo := 649500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the union of
windows 0 to 4, the even offsets 640000000 through 642499998. It proves primality
of small complements only. -/
theorem chunk64_q1_windows : ∀ x : ℕ, 640000000 ≤ x → x ≤ 642499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1280 ≤ k := by omega
  have h2 : k ≤ 1284 := by omega
  interval_cases k
  · exact chunk64_w0 x (by omega) (by omega) he
  · exact chunk64_w1 x (by omega) (by omega) he
  · exact chunk64_w2 x (by omega) (by omega) he
  · exact chunk64_w3 x (by omega) (by omega) he
  · exact chunk64_w4 x (by omega) (by omega) he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the union of
windows 5 to 9, the even offsets 642500000 through 644999998. It proves primality
of small complements only. -/
theorem chunk64_q2_windows : ∀ x : ℕ, 642500000 ≤ x → x ≤ 644999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1285 ≤ k := by omega
  have h2 : k ≤ 1289 := by omega
  interval_cases k
  · exact chunk64_w5 x (by omega) (by omega) he
  · exact chunk64_w6 x (by omega) (by omega) he
  · exact chunk64_w7 x (by omega) (by omega) he
  · exact chunk64_w8 x (by omega) (by omega) he
  · exact chunk64_w9 x (by omega) (by omega) he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the union of
windows 10 to 14, the even offsets 645000000 through 647499998. It proves primality
of small complements only. -/
theorem chunk64_q3_windows : ∀ x : ℕ, 645000000 ≤ x → x ≤ 647499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1290 ≤ k := by omega
  have h2 : k ≤ 1294 := by omega
  interval_cases k
  · exact chunk64_w10 x (by omega) (by omega) he
  · exact chunk64_w11 x (by omega) (by omega) he
  · exact chunk64_w12 x (by omega) (by omega) he
  · exact chunk64_w13 x (by omega) (by omega) he
  · exact chunk64_w14 x (by omega) (by omega) he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the union of
windows 15 to 19, the even offsets 647500000 through 649999998. It proves primality
of small complements only. -/
theorem chunk64_q4_windows : ∀ x : ℕ, 647500000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1295 ≤ k := by omega
  have h2 : k ≤ 1299 := by omega
  interval_cases k
  · exact chunk64_w15 x (by omega) (by omega) he
  · exact chunk64_w16 x (by omega) (by omega) he
  · exact chunk64_w17 x (by omega) (by omega) he
  · exact chunk64_w18 x (by omega) (by omega) he
  · exact chunk64_w19 x (by omega) (by omega) he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the union of
windows 0 to 19, the even offsets 640000000 through 649999998, that is the whole
of chunk 64. It proves primality of small complements only. -/
theorem chunk64_windows : ∀ x : ℕ, 640000000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1280 ≤ k := by omega
  have h2 : k ≤ 1299 := by omega
  interval_cases k
  · exact chunk64_w0 x (by omega) (by omega) he
  · exact chunk64_w1 x (by omega) (by omega) he
  · exact chunk64_w2 x (by omega) (by omega) he
  · exact chunk64_w3 x (by omega) (by omega) he
  · exact chunk64_w4 x (by omega) (by omega) he
  · exact chunk64_w5 x (by omega) (by omega) he
  · exact chunk64_w6 x (by omega) (by omega) he
  · exact chunk64_w7 x (by omega) (by omega) he
  · exact chunk64_w8 x (by omega) (by omega) he
  · exact chunk64_w9 x (by omega) (by omega) he
  · exact chunk64_w10 x (by omega) (by omega) he
  · exact chunk64_w11 x (by omega) (by omega) he
  · exact chunk64_w12 x (by omega) (by omega) he
  · exact chunk64_w13 x (by omega) (by omega) he
  · exact chunk64_w14 x (by omega) (by omega) he
  · exact chunk64_w15 x (by omega) (by omega) he
  · exact chunk64_w16 x (by omega) (by omega) he
  · exact chunk64_w17 x (by omega) (by omega) he
  · exact chunk64_w18 x (by omega) (by omega) he
  · exact chunk64_w19 x (by omega) (by omega) he

#print axioms chunk64_q1_windows
#print axioms chunk64_q2_windows
#print axioms chunk64_q3_windows
#print axioms chunk64_q4_windows
#print axioms chunk64_windows

end LeanLab.DtRS1998.Table2Band200
