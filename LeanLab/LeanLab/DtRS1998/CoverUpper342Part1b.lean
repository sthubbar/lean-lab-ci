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

/-- Private helper window j in [313500000, 313625000). -/
private theorem chunk_313500000_0 :
    ∀ j : ℕ, 313500000 ≤ j → j < 313625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 627000000) (x1 := 627249998) (lo := 627000069) (W := 340053)
    (Ds := offsets.take 138) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313625000, 313750000). -/
private theorem chunk_313500000_1 :
    ∀ j : ℕ, 313625000 ≤ j → j < 313750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 627250000) (x1 := 627499998) (lo := 627250069) (W := 359639)
    (Ds := offsets.take 167) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313750000, 313875000). -/
private theorem chunk_313500000_2 :
    ∀ j : ℕ, 313750000 ≤ j → j < 313875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 627500000) (x1 := 627749998) (lo := 627500069) (W := 350363)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [313875000, 314000000). -/
private theorem chunk_313500000_3 :
    ∀ j : ℕ, 313875000 ≤ j → j < 314000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 627750000) (x1 := 627999998) (lo := 627750069) (W := 348587)
    (Ds := offsets.take 151) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314000000, 314125000). -/
private theorem chunk_313500000_4 :
    ∀ j : ℕ, 314000000 ≤ j → j < 314125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 628000000) (x1 := 628249998) (lo := 628000069) (W := 348401)
    (Ds := offsets.take 150) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314125000, 314250000). -/
private theorem chunk_313500000_5 :
    ∀ j : ℕ, 314125000 ≤ j → j < 314250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 628250000) (x1 := 628499998) (lo := 628250069) (W := 348587)
    (Ds := offsets.take 151) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314250000, 314375000). -/
private theorem chunk_313500000_6 :
    ∀ j : ℕ, 314250000 ≤ j → j < 314375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 628500000) (x1 := 628749998) (lo := 628500069) (W := 375149)
    (Ds := offsets.take 188) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [314375000, 314500000). -/
private theorem chunk_313500000_7 :
    ∀ j : ℕ, 314375000 ≤ j → j < 314500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 628750000) (x1 := 628999998) (lo := 628750069) (W := 359639)
    (Ds := offsets.take 167) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window313500000 :
    ∀ j : ℕ, 313500000 ≤ j → j < 314500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 313625000
  · exact chunk_313500000_0 j (by omega) h0
  by_cases h1 : j < 313750000
  · exact chunk_313500000_1 j (by omega) h1
  by_cases h2 : j < 313875000
  · exact chunk_313500000_2 j (by omega) h2
  by_cases h3 : j < 314000000
  · exact chunk_313500000_3 j (by omega) h3
  by_cases h4 : j < 314125000
  · exact chunk_313500000_4 j (by omega) h4
  by_cases h5 : j < 314250000
  · exact chunk_313500000_5 j (by omega) h5
  by_cases h6 : j < 314375000
  · exact chunk_313500000_6 j (by omega) h6
  · exact chunk_313500000_7 j (by omega) hj

#print axioms window313500000

end LeanLab.DtRS1998.CoverUpper342Part1
