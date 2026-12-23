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

/-- Private helper window j in [320500000, 320625000). -/
private theorem chunk_320500000_0 :
    ∀ j : ℕ, 320500000 ≤ j → j < 320625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 641000000) (x1 := 641249998) (lo := 641000069) (W := 365147)
    (Ds := offsets.take 174) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320625000, 320750000). -/
private theorem chunk_320500000_1 :
    ∀ j : ℕ, 320625000 ≤ j → j < 320750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 641250000) (x1 := 641499998) (lo := 641250069) (W := 368037)
    (Ds := offsets.take 181) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320750000, 320875000). -/
private theorem chunk_320500000_2 :
    ∀ j : ℕ, 320750000 ≤ j → j < 320875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 641500000) (x1 := 641749998) (lo := 641500069) (W := 373463)
    (Ds := offsets.take 185) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [320875000, 321000000). -/
private theorem chunk_320500000_3 :
    ∀ j : ℕ, 320875000 ≤ j → j < 321000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 641750000) (x1 := 641999998) (lo := 641750069) (W := 365147)
    (Ds := offsets.take 174) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321000000, 321125000). -/
private theorem chunk_320500000_4 :
    ∀ j : ℕ, 321000000 ≤ j → j < 321125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 642000000) (x1 := 642249998) (lo := 642000069) (W := 352227)
    (Ds := offsets.take 160) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321125000, 321250000). -/
private theorem chunk_320500000_5 :
    ∀ j : ℕ, 321125000 ≤ j → j < 321250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 642250000) (x1 := 642499998) (lo := 642250069) (W := 381119)
    (Ds := offsets.take 193) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321250000, 321375000). -/
private theorem chunk_320500000_6 :
    ∀ j : ℕ, 321250000 ≤ j → j < 321375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 642500000) (x1 := 642749998) (lo := 642500069) (W := 360357)
    (Ds := offsets.take 169) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [321375000, 321500000). -/
private theorem chunk_320500000_7 :
    ∀ j : ℕ, 321375000 ≤ j → j < 321500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 642750000) (x1 := 642999998) (lo := 642750069) (W := 348591)
    (Ds := offsets.take 152) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window320500000 :
    ∀ j : ℕ, 320500000 ≤ j → j < 321500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 320625000
  · exact chunk_320500000_0 j (by omega) h0
  by_cases h1 : j < 320750000
  · exact chunk_320500000_1 j (by omega) h1
  by_cases h2 : j < 320875000
  · exact chunk_320500000_2 j (by omega) h2
  by_cases h3 : j < 321000000
  · exact chunk_320500000_3 j (by omega) h3
  by_cases h4 : j < 321125000
  · exact chunk_320500000_4 j (by omega) h4
  by_cases h5 : j < 321250000
  · exact chunk_320500000_5 j (by omega) h5
  by_cases h6 : j < 321375000
  · exact chunk_320500000_6 j (by omega) h6
  · exact chunk_320500000_7 j (by omega) hj

#print axioms window320500000

end LeanLab.DtRS1998.CoverUpper342Part1
