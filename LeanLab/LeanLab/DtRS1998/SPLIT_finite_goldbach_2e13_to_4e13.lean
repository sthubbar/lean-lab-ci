/-
Split of the finite binary Goldbach helper on the window [2*10^13, 4*10^13].

The window is cut into 20000 blocks of length 10^9, and the even offsets inside
one block are cut into four quarters. The arithmetic step that names the block
index and the offset is its own leaf; each quarter of the offset range carries
its own leaf; the assembly only names the quarter that a given offset falls in.
-/
import LeanLab.DtRS1998.SPLIT_cray_middle1_blocks

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- LEAF. The index decomposition step: every even `N` of the window is
`2 * 10 ^ 13 + 10 ^ 9 * k + 2 * j` with `k < 20000` and `j ≤ 500000000`,
so the block index and the even offset inside the block are arithmetic data
alone, with no prime in sight. -/
theorem leaf_block_index_decomposition (N : ℕ) (hlo : 2 * 10 ^ 13 ≤ N)
    (hhi : N ≤ 4 * 10 ^ 13) (he : Even N) :
    ∃ k j : ℕ, k < 20000 ∧ j ≤ 500000000 ∧ N = 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j := by
  by_cases hN : N = 4 * 10 ^ 13
  · refine ⟨19999, 500000000, by norm_num, le_refl _, ?_⟩
    rw [hN]
    norm_num
  · have h10 : (10:ℕ) ^ 13 = 10000000000000 := by norm_num
    have h9 : (10:ℕ) ^ 9 = 1000000000 := by norm_num
    have hlt : N < 4 * 10 ^ 13 := lt_of_le_of_ne hhi hN
    rw [h10] at hlo hlt
    rw [h10, h9]
    obtain ⟨m, hm⟩ := he
    obtain ⟨t, hNval⟩ : ∃ t : ℕ, N = 2 * 10000000000000 + 2 * t :=
      ⟨m - 10000000000000, by omega⟩
    have htlt : t < 10000000000000 := by omega
    refine ⟨t / 500000000, t % 500000000, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega

/-- LEAF. The first quarter of the offsets: for every block `k` below 20000 and
every even offset `2 * j` with `j ≤ 125000000`, the number
`2 * 10 ^ 13 + 10 ^ 9 * k + 2 * j` has a prime summand `p` whose complement is
prime. This is the low quarter of the offset range only, so strictly weaker
than a statement over the whole window. -/
theorem leaf_quarter_one_witness :
    ∀ k : ℕ, k < 20000 → ∀ j : ℕ, j ≤ 125000000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
        (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - p).Prime := by
  intro k hk j hj
  obtain ⟨qs, hqsp, hqsc⟩ := cover_quarter_one k hk
  have hany := hqsc j hj
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hpcond⟩ := hany
  exact ⟨p, hqsp p hp_mem, of_decide_eq_true hpcond⟩

/-- LEAF. The second quarter of the offsets: the same witness statement for
`125000001 ≤ j ≤ 250000000`. The quarter is disjoint from the first and the
two are rejoined only by the case analysis of the assembly. -/
theorem leaf_quarter_two_witness :
    ∀ k : ℕ, k < 20000 → ∀ j : ℕ, 125000001 ≤ j → j ≤ 250000000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
        (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - p).Prime := by
  intro k hk j hjlo hjhi
  obtain ⟨qs, hqsp, hqsc⟩ := cover_quarter_two k hk
  have hany := hqsc j hjlo hjhi
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hpcond⟩ := hany
  exact ⟨p, hqsp p hp_mem, of_decide_eq_true hpcond⟩

/-- LEAF. The third quarter of the offsets: the same witness statement for
`250000001 ≤ j ≤ 375000000`. -/
theorem leaf_quarter_three_witness :
    ∀ k : ℕ, k < 20000 → ∀ j : ℕ, 250000001 ≤ j → j ≤ 375000000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
        (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - p).Prime := by
  intro k hk j hlo hj
  obtain ⟨qs, hqsp, hqsc⟩ := cover_quarter_three k hk
  have hany := hqsc j hlo hj
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hpcond⟩ := hany
  exact ⟨p, hqsp p hp_mem, of_decide_eq_true hpcond⟩

/-- LEAF. The fourth quarter of the offsets: the same witness statement for
`375000001 ≤ j ≤ 500000000`, which reaches the last even offset of a block. -/
theorem leaf_quarter_four_witness :
    ∀ k : ℕ, k < 20000 → ∀ j : ℕ, 375000001 ≤ j → j ≤ 500000000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
        (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - p).Prime := by
  intro k hk j hlo hj
  obtain ⟨qs, hqsp, hqsc⟩ := cover_quarter_four k hk
  have hany := hqsc j hlo hj
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp_mem, hpcond⟩ := hany
  exact ⟨p, hqsp p hp_mem, of_decide_eq_true hpcond⟩

/-- The four quarters plus the index decomposition give the statement on the
whole window: decompose `N`, then hand `N` to the quarter holding its offset. -/
theorem finite_goldbach_2e13_to_4e13_split (N : ℕ) (hlo : 2 * 10 ^ 13 ≤ N) (hhi : N ≤ 4 * 10 ^ 13)
    (he : Even N) : ∃ p : ℕ, p.Prime ∧ p ≤ N ∧ (N - p).Prime := by
  obtain ⟨k, j, hk, hj, hN⟩ := leaf_block_index_decomposition N hlo hhi he
  rw [hN]
  by_cases h1 : j ≤ 125000000
  · exact leaf_quarter_one_witness k hk j h1
  · have h1' : 125000001 ≤ j := by omega
    by_cases h2 : j ≤ 250000000
    · exact leaf_quarter_two_witness k hk j h1' h2
    · have h2' : 250000001 ≤ j := by omega
      by_cases h3 : j ≤ 375000000
      · exact leaf_quarter_three_witness k hk j h2' h3
      · have h3' : 375000001 ≤ j := by omega
        exact leaf_quarter_four_witness k hk j h3' hj

end LeanLab.DtRS1998.Decomp270e
