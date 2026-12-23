/-
AI wrote this Lean code for FREE-nv-minimax task342.
P0037 Section 5.2 page 212, supporting fixed-list sieve certificates.
The offset list is alternative certificate data, not a list printed in the paper.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp455a
import LeanLab.DtRS1998.CoverUpper342Bitmap
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.CoverUpper342Part1

open Decomp455a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Private helper window j in [321500000, 321625000). -/
private theorem chunk_321500000_0 :
    ∀ j : ℕ, 321500000 ≤ j → j < 321625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 643000000) (x1 := 643249998) (lo := 643000069) (W := 343359)
    (Ds := offsets.take 142) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321625000, 321750000). -/
private theorem chunk_321500000_1 :
    ∀ j : ℕ, 321625000 ≤ j → j < 321750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 643250000) (x1 := 643499998) (lo := 643250069) (W := 357261)
    (Ds := offsets.take 163) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321750000, 321875000). -/
private theorem chunk_321500000_2 :
    ∀ j : ℕ, 321750000 ≤ j → j < 321875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 643500000) (x1 := 643749998) (lo := 643500069) (W := 333659)
    (Ds := offsets.take 128) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321875000, 322000000). -/
private theorem chunk_321500000_3 :
    ∀ j : ℕ, 321875000 ≤ j → j < 322000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 643750000) (x1 := 643999998) (lo := 643750069) (W := 359699)
    (Ds := offsets.take 168) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322000000, 322046337). -/
private theorem chunk_321500000_4 :
    ∀ j : ℕ, 322000000 ≤ j → j < 322046337 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 644000000) (x1 := 644092672) (lo := 644000069) (W := 191261)
    (Ds := offsets.take 151) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper for the single exceptional index j = 322046337. -/
private theorem chunk_321500000_5 :
    ∀ j : ℕ, 322046337 ≤ j → j < 322046338 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  have hjA : j = 322046337 := by omega
  rw [hjA]
  exact ⟨1334189, by decide, by norm_num⟩

/-- Private helper window j in [322046338, 322131927). -/
private theorem chunk_321500000_6 :
    ∀ j : ℕ, 322046338 ≤ j → j < 322131927 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 644092676) (x1 := 644263852) (lo := 644092745) (W := 281535)
    (Ds := offsets.take 169) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper for the single exceptional index j = 322131927. -/
private theorem chunk_321500000_7 :
    ∀ j : ℕ, 322131927 ≤ j → j < 322131928 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  have hjA : j = 322131927 := by omega
  rw [hjA]
  exact ⟨1334189, by decide, by norm_num⟩

/-- Private helper window j in [322131928, 322256928). -/
private theorem chunk_321500000_8 :
    ∀ j : ℕ, 322131928 ≤ j → j < 322256928 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 644263856) (x1 := 644513854) (lo := 644263925) (W := 345113)
    (Ds := offsets.take 144) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322256928, 322381928). -/
private theorem chunk_321500000_9 :
    ∀ j : ℕ, 322256928 ≤ j → j < 322381928 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 644513856) (x1 := 644763854) (lo := 644513925) (W := 340673)
    (Ds := offsets.take 139) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322381928, 322500000). -/
private theorem chunk_321500000_10 :
    ∀ j : ℕ, 322381928 ≤ j → j < 322500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 644763856) (x1 := 644999998) (lo := 644763925) (W := 336507)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window321500000 :
    ∀ j : ℕ, 321500000 ≤ j → j < 322500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 321625000
  · exact chunk_321500000_0 j (by omega) h0
  by_cases h1 : j < 321750000
  · exact chunk_321500000_1 j (by omega) h1
  by_cases h2 : j < 321875000
  · exact chunk_321500000_2 j (by omega) h2
  by_cases h3 : j < 322000000
  · exact chunk_321500000_3 j (by omega) h3
  by_cases h4 : j < 322046337
  · exact chunk_321500000_4 j (by omega) h4
  by_cases h5 : j < 322046338
  · exact chunk_321500000_5 j (by omega) h5
  by_cases h6 : j < 322131927
  · exact chunk_321500000_6 j (by omega) h6
  by_cases h7 : j < 322131928
  · exact chunk_321500000_7 j (by omega) h7
  by_cases h8 : j < 322256928
  · exact chunk_321500000_8 j (by omega) h8
  by_cases h9 : j < 322381928
  · exact chunk_321500000_9 j (by omega) h9
  · exact chunk_321500000_10 j (by omega) hj

#print axioms window321500000

end LeanLab.DtRS1998.CoverUpper342Part1
