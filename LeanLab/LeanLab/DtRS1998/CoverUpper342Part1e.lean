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

/-- Private helper window j in [316500000, 316625000). -/
private theorem chunk_316500000_0 :
    ∀ j : ℕ, 316500000 ≤ j → j < 316625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 633000000) (x1 := 633249998) (lo := 633000069) (W := 376359)
    (Ds := offsets.take 191) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316625000, 316750000). -/
private theorem chunk_316500000_1 :
    ∀ j : ℕ, 316625000 ≤ j → j < 316750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 633250000) (x1 := 633499998) (lo := 633250069) (W := 354771)
    (Ds := offsets.take 162) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316750000, 316875000). -/
private theorem chunk_316500000_2 :
    ∀ j : ℕ, 316750000 ≤ j → j < 316875000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 633500000) (x1 := 633749998) (lo := 633500069) (W := 348867)
    (Ds := offsets.take 153) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [316875000, 317000000). -/
private theorem chunk_316500000_3 :
    ∀ j : ℕ, 316875000 ≤ j → j < 317000000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 633750000) (x1 := 633999998) (lo := 633750069) (W := 350151)
    (Ds := offsets.take 156) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317000000, 317125000). -/
private theorem chunk_316500000_4 :
    ∀ j : ℕ, 317000000 ≤ j → j < 317125000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 634000000) (x1 := 634249998) (lo := 634000069) (W := 361143)
    (Ds := offsets.take 171) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317125000, 317250000). -/
private theorem chunk_316500000_5 :
    ∀ j : ℕ, 317125000 ≤ j → j < 317250000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 634250000) (x1 := 634499998) (lo := 634250069) (W := 365147)
    (Ds := offsets.take 174) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317250000, 317375000). -/
private theorem chunk_316500000_6 :
    ∀ j : ℕ, 317250000 ≤ j → j < 317375000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 634500000) (x1 := 634749998) (lo := 634500069) (W := 350151)
    (Ds := offsets.take 156) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317375000, 317500000). -/
private theorem chunk_316500000_7 :
    ∀ j : ℕ, 317375000 ≤ j → j < 317500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 634750000) (x1 := 634999998) (lo := 634750069) (W := 362909)
    (Ds := offsets.take 172) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window316500000 :
    ∀ j : ℕ, 316500000 ≤ j → j < 317500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 316625000
  · exact chunk_316500000_0 j (by omega) h0
  by_cases h1 : j < 316750000
  · exact chunk_316500000_1 j (by omega) h1
  by_cases h2 : j < 316875000
  · exact chunk_316500000_2 j (by omega) h2
  by_cases h3 : j < 317000000
  · exact chunk_316500000_3 j (by omega) h3
  by_cases h4 : j < 317125000
  · exact chunk_316500000_4 j (by omega) h4
  by_cases h5 : j < 317250000
  · exact chunk_316500000_5 j (by omega) h5
  by_cases h6 : j < 317375000
  · exact chunk_316500000_6 j (by omega) h6
  · exact chunk_316500000_7 j (by omega) hj

#print axioms window316500000

end LeanLab.DtRS1998.CoverUpper342Part1
