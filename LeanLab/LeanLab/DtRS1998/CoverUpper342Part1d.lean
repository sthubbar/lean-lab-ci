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

/-- Private helper window j in [315500000, 315625000). -/
private theorem chunk_315500000_0 :
    ∀ j : ℕ, 315500000 ≤ j → j < 315625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 631000000) (x1 := 631249998) (lo := 631000069) (W := 383321)
    (Ds := offsets.take 200) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315625000, 315750000). -/
private theorem chunk_315500000_1 :
    ∀ j : ℕ, 315625000 ≤ j → j < 315750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 631250000) (x1 := 631499998) (lo := 631250069) (W := 366287)
    (Ds := offsets.take 177) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315750000, 315875000). -/
private theorem chunk_315500000_2 :
    ∀ j : ℕ, 315750000 ≤ j → j < 315875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 631500000) (x1 := 631749998) (lo := 631500069) (W := 372341)
    (Ds := offsets.take 183) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [315875000, 316000000). -/
private theorem chunk_315500000_3 :
    ∀ j : ℕ, 315875000 ≤ j → j < 316000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 631750000) (x1 := 631999998) (lo := 631750069) (W := 350363)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316000000, 316125000). -/
private theorem chunk_315500000_4 :
    ∀ j : ℕ, 316000000 ≤ j → j < 316125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 632000000) (x1 := 632249998) (lo := 632000069) (W := 340673)
    (Ds := offsets.take 139) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316125000, 316250000). -/
private theorem chunk_315500000_5 :
    ∀ j : ℕ, 316125000 ≤ j → j < 316250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 632250000) (x1 := 632499998) (lo := 632250069) (W := 345113)
    (Ds := offsets.take 144) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316250000, 316375000). -/
private theorem chunk_315500000_6 :
    ∀ j : ℕ, 316250000 ≤ j → j < 316375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 632500000) (x1 := 632749998) (lo := 632500069) (W := 351479)
    (Ds := offsets.take 159) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316375000, 316500000). -/
private theorem chunk_315500000_7 :
    ∀ j : ℕ, 316375000 ≤ j → j < 316500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 632750000) (x1 := 632999998) (lo := 632750069) (W := 345113)
    (Ds := offsets.take 144) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window315500000 :
    ∀ j : ℕ, 315500000 ≤ j → j < 316500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 315625000
  · exact chunk_315500000_0 j (by omega) h0
  by_cases h1 : j < 315750000
  · exact chunk_315500000_1 j (by omega) h1
  by_cases h2 : j < 315875000
  · exact chunk_315500000_2 j (by omega) h2
  by_cases h3 : j < 316000000
  · exact chunk_315500000_3 j (by omega) h3
  by_cases h4 : j < 316125000
  · exact chunk_315500000_4 j (by omega) h4
  by_cases h5 : j < 316250000
  · exact chunk_315500000_5 j (by omega) h5
  by_cases h6 : j < 316375000
  · exact chunk_315500000_6 j (by omega) h6
  · exact chunk_315500000_7 j (by omega) hj

#print axioms window315500000

end LeanLab.DtRS1998.CoverUpper342Part1
