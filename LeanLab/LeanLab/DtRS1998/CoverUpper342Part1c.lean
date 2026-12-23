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

/-- Private helper window j in [314500000, 314625000). -/
private theorem chunk_314500000_0 :
    ∀ j : ℕ, 314500000 ≤ j → j < 314625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 629000000) (x1 := 629249998) (lo := 629000069) (W := 354771)
    (Ds := offsets.take 162) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314625000, 314750000). -/
private theorem chunk_314500000_1 :
    ∀ j : ℕ, 314625000 ≤ j → j < 314750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 629250000) (x1 := 629499998) (lo := 629250069) (W := 381267)
    (Ds := offsets.take 195) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314750000, 314875000). -/
private theorem chunk_314500000_2 :
    ∀ j : ℕ, 314750000 ≤ j → j < 314875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 629500000) (x1 := 629749998) (lo := 629500069) (W := 359699)
    (Ds := offsets.take 168) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314875000, 315000000). -/
private theorem chunk_314500000_3 :
    ∀ j : ℕ, 314875000 ≤ j → j < 315000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 629750000) (x1 := 629999998) (lo := 629750069) (W := 349409)
    (Ds := offsets.take 154) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315000000, 315125000). -/
private theorem chunk_314500000_4 :
    ∀ j : ℕ, 315000000 ≤ j → j < 315125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 630000000) (x1 := 630249998) (lo := 630000069) (W := 366287)
    (Ds := offsets.take 177) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315125000, 315250000). -/
private theorem chunk_314500000_5 :
    ∀ j : ℕ, 315125000 ≤ j → j < 315250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 630250000) (x1 := 630499998) (lo := 630250069) (W := 347001)
    (Ds := offsets.take 146) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315250000, 315375000). -/
private theorem chunk_314500000_6 :
    ∀ j : ℕ, 315250000 ≤ j → j < 315375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 630500000) (x1 := 630749998) (lo := 630500069) (W := 341271)
    (Ds := offsets.take 140) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315375000, 315500000). -/
private theorem chunk_314500000_7 :
    ∀ j : ℕ, 315375000 ≤ j → j < 315500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 630750000) (x1 := 630999998) (lo := 630750069) (W := 359211)
    (Ds := offsets.take 166) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window314500000 :
    ∀ j : ℕ, 314500000 ≤ j → j < 315500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 314625000
  · exact chunk_314500000_0 j (by omega) h0
  by_cases h1 : j < 314750000
  · exact chunk_314500000_1 j (by omega) h1
  by_cases h2 : j < 314875000
  · exact chunk_314500000_2 j (by omega) h2
  by_cases h3 : j < 315000000
  · exact chunk_314500000_3 j (by omega) h3
  by_cases h4 : j < 315125000
  · exact chunk_314500000_4 j (by omega) h4
  by_cases h5 : j < 315250000
  · exact chunk_314500000_5 j (by omega) h5
  by_cases h6 : j < 315375000
  · exact chunk_314500000_6 j (by omega) h6
  · exact chunk_314500000_7 j (by omega) hj

#print axioms window314500000

end LeanLab.DtRS1998.CoverUpper342Part1
