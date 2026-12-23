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

/-- Private helper window j in [312500000, 312625000). -/
private theorem chunk_312500000_0 :
    ∀ j : ℕ, 312500000 ≤ j → j < 312625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 625000000) (x1 := 625249998) (lo := 625000069) (W := 366953)
    (Ds := offsets.take 179) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [312625000, 312750000). -/
private theorem chunk_312500000_1 :
    ∀ j : ℕ, 312625000 ≤ j → j < 312750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 625250000) (x1 := 625499998) (lo := 625250069) (W := 368037)
    (Ds := offsets.take 181) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [312750000, 312875000). -/
private theorem chunk_312500000_2 :
    ∀ j : ℕ, 312750000 ≤ j → j < 312875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 625500000) (x1 := 625749998) (lo := 625500069) (W := 338507)
    (Ds := offsets.take 136) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [312875000, 313000000). -/
private theorem chunk_312500000_3 :
    ∀ j : ℕ, 312875000 ≤ j → j < 313000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 625750000) (x1 := 625999998) (lo := 625750069) (W := 340673)
    (Ds := offsets.take 139) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313000000, 313125000). -/
private theorem chunk_312500000_4 :
    ∀ j : ℕ, 313000000 ≤ j → j < 313125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 626000000) (x1 := 626249998) (lo := 626000069) (W := 350363)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313125000, 313250000). -/
private theorem chunk_312500000_5 :
    ∀ j : ℕ, 313125000 ≤ j → j < 313250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 626250000) (x1 := 626499998) (lo := 626250069) (W := 341801)
    (Ds := offsets.take 141) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313250000, 313375000). -/
private theorem chunk_312500000_6 :
    ∀ j : ℕ, 313250000 ≤ j → j < 313375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 626500000) (x1 := 626749998) (lo := 626500069) (W := 343359)
    (Ds := offsets.take 142) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313375000, 313500000). -/
private theorem chunk_312500000_7 :
    ∀ j : ℕ, 313375000 ≤ j → j < 313500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 626750000) (x1 := 626999998) (lo := 626750069) (W := 345113)
    (Ds := offsets.take 144) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window312500000 :
    ∀ j : ℕ, 312500000 ≤ j → j < 313500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 312625000
  · exact chunk_312500000_0 j (by omega) h0
  by_cases h1 : j < 312750000
  · exact chunk_312500000_1 j (by omega) h1
  by_cases h2 : j < 312875000
  · exact chunk_312500000_2 j (by omega) h2
  by_cases h3 : j < 313000000
  · exact chunk_312500000_3 j (by omega) h3
  by_cases h4 : j < 313125000
  · exact chunk_312500000_4 j (by omega) h4
  by_cases h5 : j < 313250000
  · exact chunk_312500000_5 j (by omega) h5
  by_cases h6 : j < 313375000
  · exact chunk_312500000_6 j (by omega) h6
  · exact chunk_312500000_7 j (by omega) hj

#print axioms window312500000

end LeanLab.DtRS1998.CoverUpper342Part1
