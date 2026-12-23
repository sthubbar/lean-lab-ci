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

/-- Private helper window j in [322500000, 322625000). -/
private theorem chunk_322500000_0 :
    ∀ j : ℕ, 322500000 ≤ j → j < 322625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 645000000) (x1 := 645249998) (lo := 645000069) (W := 337581)
    (Ds := offsets.take 135) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322625000, 322750000). -/
private theorem chunk_322500000_1 :
    ∀ j : ℕ, 322625000 ≤ j → j < 322750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 645250000) (x1 := 645499998) (lo := 645250069) (W := 375149)
    (Ds := offsets.take 188) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322750000, 322875000). -/
private theorem chunk_322500000_2 :
    ∀ j : ℕ, 322750000 ≤ j → j < 322875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 645500000) (x1 := 645749998) (lo := 645500069) (W := 351479)
    (Ds := offsets.take 159) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [322875000, 323000000). -/
private theorem chunk_322500000_3 :
    ∀ j : ℕ, 322875000 ≤ j → j < 323000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 645750000) (x1 := 645999998) (lo := 645750069) (W := 362909)
    (Ds := offsets.take 172) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [323000000, 323125000). -/
private theorem chunk_322500000_4 :
    ∀ j : ℕ, 323000000 ≤ j → j < 323125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 646000000) (x1 := 646249998) (lo := 646000069) (W := 368037)
    (Ds := offsets.take 181) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [323125000, 323250000). -/
private theorem chunk_322500000_5 :
    ∀ j : ℕ, 323125000 ≤ j → j < 323250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 646250000) (x1 := 646499998) (lo := 646250069) (W := 365147)
    (Ds := offsets.take 174) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [323250000, 323375000). -/
private theorem chunk_322500000_6 :
    ∀ j : ℕ, 323250000 ≤ j → j < 323375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 646500000) (x1 := 646749998) (lo := 646500069) (W := 350363)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [323375000, 323500000). -/
private theorem chunk_322500000_7 :
    ∀ j : ℕ, 323375000 ≤ j → j < 323500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 646750000) (x1 := 646999998) (lo := 646750069) (W := 333713)
    (Ds := offsets.take 129) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window322500000 :
    ∀ j : ℕ, 322500000 ≤ j → j < 323500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 322625000
  · exact chunk_322500000_0 j (by omega) h0
  by_cases h1 : j < 322750000
  · exact chunk_322500000_1 j (by omega) h1
  by_cases h2 : j < 322875000
  · exact chunk_322500000_2 j (by omega) h2
  by_cases h3 : j < 323000000
  · exact chunk_322500000_3 j (by omega) h3
  by_cases h4 : j < 323125000
  · exact chunk_322500000_4 j (by omega) h4
  by_cases h5 : j < 323250000
  · exact chunk_322500000_5 j (by omega) h5
  by_cases h6 : j < 323375000
  · exact chunk_322500000_6 j (by omega) h6
  · exact chunk_322500000_7 j (by omega) hj

#print axioms window322500000

end LeanLab.DtRS1998.CoverUpper342Part1
