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

/-- Private helper window j in [319500000, 319625000). -/
private theorem chunk_319500000_0 :
    ∀ j : ℕ, 319500000 ≤ j → j < 319625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 639000000) (x1 := 639249998) (lo := 639000069) (W := 363713)
    (Ds := offsets.take 173) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319625000, 319750000). -/
private theorem chunk_319500000_1 :
    ∀ j : ℕ, 319625000 ≤ j → j < 319750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 639250000) (x1 := 639499998) (lo := 639250069) (W := 366953)
    (Ds := offsets.take 179) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319750000, 319875000). -/
private theorem chunk_319500000_2 :
    ∀ j : ℕ, 319750000 ≤ j → j < 319875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 639500000) (x1 := 639749998) (lo := 639500069) (W := 359639)
    (Ds := offsets.take 167) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319875000, 320000000). -/
private theorem chunk_319500000_3 :
    ∀ j : ℕ, 319875000 ≤ j → j < 320000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 639750000) (x1 := 639999998) (lo := 639750069) (W := 349409)
    (Ds := offsets.take 154) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320000000, 320125000). -/
private theorem chunk_319500000_4 :
    ∀ j : ℕ, 320000000 ≤ j → j < 320125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 640000000) (x1 := 640249998) (lo := 640000069) (W := 360357)
    (Ds := offsets.take 169) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320125000, 320250000). -/
private theorem chunk_319500000_5 :
    ∀ j : ℕ, 320125000 ≤ j → j < 320250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 640250000) (x1 := 640499998) (lo := 640250069) (W := 335409)
    (Ds := offsets.take 133) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320250000, 320375000). -/
private theorem chunk_319500000_6 :
    ∀ j : ℕ, 320250000 ≤ j → j < 320375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 640500000) (x1 := 640749998) (lo := 640500069) (W := 360357)
    (Ds := offsets.take 169) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320375000, 320500000). -/
private theorem chunk_319500000_7 :
    ∀ j : ℕ, 320375000 ≤ j → j < 320500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 640750000) (x1 := 640999998) (lo := 640750069) (W := 354747)
    (Ds := offsets.take 161) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window319500000 :
    ∀ j : ℕ, 319500000 ≤ j → j < 320500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 319625000
  · exact chunk_319500000_0 j (by omega) h0
  by_cases h1 : j < 319750000
  · exact chunk_319500000_1 j (by omega) h1
  by_cases h2 : j < 319875000
  · exact chunk_319500000_2 j (by omega) h2
  by_cases h3 : j < 320000000
  · exact chunk_319500000_3 j (by omega) h3
  by_cases h4 : j < 320125000
  · exact chunk_319500000_4 j (by omega) h4
  by_cases h5 : j < 320250000
  · exact chunk_319500000_5 j (by omega) h5
  by_cases h6 : j < 320375000
  · exact chunk_319500000_6 j (by omega) h6
  · exact chunk_319500000_7 j (by omega) hj

#print axioms window319500000

end LeanLab.DtRS1998.CoverUpper342Part1
