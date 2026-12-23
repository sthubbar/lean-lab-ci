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

/-- Private helper window j in [318500000, 318625000). -/
private theorem chunk_318500000_0 :
    ∀ j : ℕ, 318500000 ≤ j → j < 318625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 637000000) (x1 := 637249998) (lo := 637000069) (W := 359699)
    (Ds := offsets.take 168) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318625000, 318750000). -/
private theorem chunk_318500000_1 :
    ∀ j : ℕ, 318625000 ≤ j → j < 318750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 637250000) (x1 := 637499998) (lo := 637250069) (W := 359639)
    (Ds := offsets.take 167) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318750000, 318875000). -/
private theorem chunk_318500000_2 :
    ∀ j : ℕ, 318750000 ≤ j → j < 318875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 637500000) (x1 := 637749998) (lo := 637500069) (W := 347823)
    (Ds := offsets.take 147) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318875000, 319000000). -/
private theorem chunk_318500000_3 :
    ∀ j : ℕ, 318875000 ≤ j → j < 319000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 637750000) (x1 := 637999998) (lo := 637750069) (W := 345113)
    (Ds := offsets.take 144) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319000000, 319125000). -/
private theorem chunk_318500000_4 :
    ∀ j : ℕ, 319000000 ≤ j → j < 319125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 638000000) (x1 := 638249998) (lo := 638000069) (W := 366287)
    (Ds := offsets.take 177) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319125000, 319250000). -/
private theorem chunk_318500000_5 :
    ∀ j : ℕ, 319125000 ≤ j → j < 319250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 638250000) (x1 := 638499998) (lo := 638250069) (W := 349409)
    (Ds := offsets.take 154) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319250000, 319375000). -/
private theorem chunk_318500000_6 :
    ∀ j : ℕ, 319250000 ≤ j → j < 319375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 638500000) (x1 := 638749998) (lo := 638500069) (W := 347913)
    (Ds := offsets.take 148) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [319375000, 319500000). -/
private theorem chunk_318500000_7 :
    ∀ j : ℕ, 319375000 ≤ j → j < 319500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 638750000) (x1 := 638999998) (lo := 638750069) (W := 366287)
    (Ds := offsets.take 177) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window318500000 :
    ∀ j : ℕ, 318500000 ≤ j → j < 319500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 318625000
  · exact chunk_318500000_0 j (by omega) h0
  by_cases h1 : j < 318750000
  · exact chunk_318500000_1 j (by omega) h1
  by_cases h2 : j < 318875000
  · exact chunk_318500000_2 j (by omega) h2
  by_cases h3 : j < 319000000
  · exact chunk_318500000_3 j (by omega) h3
  by_cases h4 : j < 319125000
  · exact chunk_318500000_4 j (by omega) h4
  by_cases h5 : j < 319250000
  · exact chunk_318500000_5 j (by omega) h5
  by_cases h6 : j < 319375000
  · exact chunk_318500000_6 j (by omega) h6
  · exact chunk_318500000_7 j (by omega) hj

#print axioms window318500000

end LeanLab.DtRS1998.CoverUpper342Part1
