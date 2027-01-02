import LeanLab.DtRS1998.Task303HighCert0
import LeanLab.DtRS1998.Task303Middle2Cert0
import LeanLab.DtRS1998.Task303FiniteList

/-!
AI wrote the Lean code for CODEX task929. Binary Goldbach is open.

P0037 Section 4.2 reports coverage of the middle SGI range on printed page 211.
The five windows use cuts every 31250 blocks of width 128 times 10^6.
-/

namespace LeanLab.DtRS1998.Task929SGIMiddle

open LeanLab Task71.Paper

/-- LEAF: P0037 Section 4.2, page 211, middle range display.
Every even integer in the closed interval from 40000000000000 to 44000000000000
is a sum of two primes. -/
theorem middle_window_1 : IntervalSum 40000000000000 (4 * 10 ^ 12) := by
  sorry

/-- LEAF: P0037 Section 4.2, page 211, middle range display.
Every even integer in the closed interval from 44000000000000 to 48000000000000
is a sum of two primes. -/
theorem middle_window_2 : IntervalSum 44000000000000 (4 * 10 ^ 12) := by
  intro e hlo hhi he
  exact LeanLab.Verifications.dtrs e he (by omega) (by norm_num at hhi ⊢; omega)

/-- LEAF: P0037 Section 4.2, page 211, middle range display.
Every even integer in the closed interval from 48000000000000 to 52000000000000
is a sum of two primes. -/
theorem middle_window_3 : IntervalSum 48000000000000 (4 * 10 ^ 12) := by
  sorry

/-- LEAF: P0037 Section 4.2, page 211, middle range display.
Every even integer in the closed interval from 52000000000000 to 56000000000000
is a sum of two primes. -/
theorem middle_window_4 : IntervalSum 52000000000000 (4 * 10 ^ 12) := by
  sorry

/-- LEAF: P0037 Section 4.2, page 211, middle range display.
Every even integer in the closed interval from 56000000000000 to 60000000000000
is a sum of two primes. -/
theorem middle_window_5 : IntervalSum 56000000000000 (4 * 10 ^ 12) := by
  sorry

/-- CONDITIONAL ON the five supplied window proofs.
P0037 Section 4.2, pages 210 and 211.
Each closed block lies within one window since the cuts are block boundaries.
The existing finite-list conversion gives the Boolean check in the sealed format. -/
theorem sgi_middle_blocks_of_windows
    (h1 : IntervalSum 40000000000000 (4 * 10 ^ 12))
    (h2 : IntervalSum 44000000000000 (4 * 10 ^ 12))
    (h3 : IntervalSum 48000000000000 (4 * 10 ^ 12))
    (h4 : IntervalSum 52000000000000 (4 * 10 ^ 12))
    (h5 : IntervalSum 56000000000000 (4 * 10 ^ 12)):
    ∀ k : ℕ, k < 156250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  apply Task303.certificate_of_interval
  · exact even_iff_two_dvd.mpr
      (dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k))
  · intro n hlo hhi he
    norm_num at hlo hhi
    by_cases hk1 : k < 31250
    · exact h1 n (by omega) (by norm_num; omega) he
    by_cases hk2 : k < 62500
    · exact h2 n (by omega) (by norm_num; omega) he
    by_cases hk3 : k < 93750
    · exact h3 n (by omega) (by norm_num; omega) he
    by_cases hk4 : k < 125000
    · exact h4 n (by omega) (by norm_num; omega) he
    exact h5 n (by omega) (by norm_num; omega) he

/-- CONDITIONAL ON the five open middle SGI windows.
P0037 Section 4.2, pages 210 and 211.
This is the exact statement of Decomp270f.sgi_middle_blocks. -/
theorem sgi_middle_blocks :
    ∀ k : ℕ, k < 156250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  exact sgi_middle_blocks_of_windows middle_window_1 middle_window_2 middle_window_3
    middle_window_4 middle_window_5

/-- P0037 Section 4.2, page 210, unnumbered SIEVE address formula.
Each of the 64 million offsets has a unique word and bit in the array. -/
theorem sgi_address_unique (seed offset : ℕ) (h : offset < 64 * 10 ^ 6) :
    ∃! ix : ℕ × ℕ, ix.1 < 10 ^ 6 ∧ ix.2 < 64 ∧
      128 * ix.1 + 2 * ix.2 + seed = seed + 2 * offset := by
  refine ⟨(offset / 64, offset % 64), ?_, ?_⟩
  · dsimp
    have hsplit := Nat.div_add_mod offset 64
    omega
  · rintro ⟨word, bit⟩ ⟨hword, hbit, haddress⟩
    apply Prod.ext <;> dsimp at * <;> omega

/-- P0037 Section 4.2, pages 210 and 211, the SIEVE address and consecutive blocks.
The last even offset in the closed certificate is the next seed.
It has no address in the current array. -/
theorem sgi_terminal_offset (seed : ℕ) :
    seed + 2 * ((128 * 10 ^ 6) / 2) = seed + 128 * 10 ^ 6 ∧
      ¬ ∃ word bit : ℕ, word < 10 ^ 6 ∧ bit < 64 ∧
        128 * word + 2 * bit + seed = seed + 128 * 10 ^ 6 := by
  constructor
  · omega
  · rintro ⟨word, bit, hword, hbit, haddress⟩
    omega

/-- CONDITIONAL ON the supplied prime partitions for the filled array and the
upper endpoint. P0037 Section 4.2, pages 210 and 211, SIEVE address formula.
Together the partitions cover the whole closed SGI block. -/
theorem sgi_interval_of_filled_array {seed : ℕ} (hseed : Even seed)
    (hfill : ∀ word : ℕ, word < 10 ^ 6 → ∀ bit : ℕ, bit < 64 →
      IsGoldbachSum (128 * word + 2 * bit + seed))
    (htop : IsGoldbachSum (seed + 128 * 10 ^ 6)) :
    IntervalSum seed (128 * 10 ^ 6) := by
  intro n hlo hhi he
  by_cases hend : n = seed + 128 * 10 ^ 6
  · rw [hend]
    exact htop
  have hdvd : 2 ∣ n - seed :=
    Nat.dvd_sub (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hseed)
  obtain ⟨offset, hoffset⟩ := hdvd
  have hlt : offset < 64 * 10 ^ 6 := by omega
  obtain ⟨⟨word, bit⟩, hword, hbit, haddress⟩ :=
    (sgi_address_unique seed offset hlt).exists
  have heq : 128 * word + 2 * bit + seed = n := by
    change 128 * word + 2 * bit + seed = seed + 2 * offset at haddress
    omega
  rw [← heq]
  exact hfill word hword bit hbit

/-- CONDITIONAL ON every supplied array and the terminal prime partition.
P0037 Section 4.2, pages 210 and 211, the SIEVE address and consecutive runs.
A block with a successor takes its upper endpoint from the next array.
Only the last block needs the terminal partition. -/
theorem sgi_blocks_of_filled_arrays {B K : ℕ} (hB : Even B)
    (hfilled : ∀ k : ℕ, k < K → ∀ word : ℕ, word < 10 ^ 6 →
      ∀ bit : ℕ, bit < 64 →
        IsGoldbachSum (128 * word + 2 * bit + (B + (128 * 10 ^ 6) * k)))
    (hterminal : IsGoldbachSum (B + (128 * 10 ^ 6) * K)) :
    ∀ k : ℕ, k < K → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ B + (128 * 10 ^ 6) * k + 2 * j ∧
            (B + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  have he : Even (B + (128 * 10 ^ 6) * k) := even_iff_two_dvd.mpr
    (dvd_add (even_iff_two_dvd.mp hB) (dvd_mul_of_dvd_left (by norm_num) k))
  refine Task303.certificate_of_interval he (sgi_interval_of_filled_array he (hfilled k hk) ?_)
  by_cases hnext : k + 1 < K
  · have hboundary : B + (128 * 10 ^ 6) * k + 128 * 10 ^ 6 =
        B + (128 * 10 ^ 6) * (k + 1) := by omega
    rw [hboundary]
    simpa using hfilled (k + 1) hnext 0 (by decide) 0 (by decide)
  · convert hterminal using 1
    omega

/-- P0037 Section 4.2, page 211, the upper endpoint of the middle range.
The endpoint is 89 plus 59999999999911. -/
theorem sgi_middle_terminal_partition : IsGoldbachSum (6 * 10 ^ 13) := by
  have hq : Nat.Prime 59999999999911 :=
    Task303.Middle2.primes0
      (59999999999911, 6, [(2, 1), (3, 1), (5, 1), (23, 1), (97, 1), (26161, 1)])
      (by decide +kernel)
  exact ⟨89, 59999999999911, by decide, hq, by norm_num⟩

/-- P0037 Section 4.2, page 211, the upper endpoint of the high range.
The endpoint is 7 plus 89999999999993. -/
theorem sgi_high_terminal_partition : IsGoldbachSum (9 * 10 ^ 13) := by
  have hq : Nat.Prime 89999999999993 :=
    Task303.High.primes0
      (89999999999993, 3, [(2, 3), (46021, 1), (244453619, 1)])
      (by decide +kernel)
  exact ⟨7, 89999999999993, by decide, hq, by norm_num⟩

#print axioms middle_window_1
#print axioms middle_window_2
#print axioms middle_window_3
#print axioms middle_window_4
#print axioms middle_window_5
#print axioms sgi_middle_blocks_of_windows
#print axioms sgi_middle_blocks

#print axioms sgi_address_unique
#print axioms sgi_terminal_offset
#print axioms sgi_interval_of_filled_array
#print axioms sgi_blocks_of_filled_arrays
#print axioms sgi_middle_terminal_partition
#print axioms sgi_high_terminal_partition

end LeanLab.DtRS1998.Task929SGIMiddle
