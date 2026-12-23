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

/-- Private helper window j in [317500000, 317625000). -/
private theorem chunk_317500000_0 :
    ∀ j : ℕ, 317500000 ≤ j → j < 317625000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 635000000) (x1 := 635249998) (lo := 635000069) (W := 365147)
    (Ds := offsets.take 174) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317625000, 317750000). -/
private theorem chunk_317500000_1 :
    ∀ j : ℕ, 317625000 ≤ j → j < 317750000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 635250000) (x1 := 635499998) (lo := 635250069) (W := 348401)
    (Ds := offsets.take 150) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317750000, 317858307). -/
private theorem chunk_317500000_2 :
    ∀ j : ℕ, 317750000 ≤ j → j < 317858307 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 635500000) (x1 := 635716612) (lo := 635500069) (W := 304195)
    (Ds := offsets.take 135) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper for the single exceptional index j = 317858307. -/
private theorem chunk_317500000_3 :
    ∀ j : ℕ, 317858307 ≤ j → j < 317858308 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  have hjA : j = 317858307 := by omega
  rw [hjA]
  exact ⟨1668413, by decide, by norm_num⟩

/-- Private helper window j in [317858308, 317983308). -/
private theorem chunk_317500000_4 :
    ∀ j : ℕ, 317858308 ≤ j → j < 317983308 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 635716616) (x1 := 635966614) (lo := 635716685) (W := 350043)
    (Ds := offsets.take 155) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [317983308, 318108308). -/
private theorem chunk_317500000_5 :
    ∀ j : ℕ, 317983308 ≤ j → j < 318108308 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 635966616) (x1 := 636216614) (lo := 635966685) (W := 347823)
    (Ds := offsets.take 147) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318108308, 318147687). -/
private theorem chunk_317500000_6 :
    ∀ j : ℕ, 318108308 ≤ j → j < 318147687 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 636216616) (x1 := 636295372) (lo := 636216685) (W := 201099)
    (Ds := offsets.take 183) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper for the single exceptional index j = 318147687. -/
private theorem chunk_317500000_7 :
    ∀ j : ℕ, 318147687 ≤ j → j < 318147688 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  have hjA : j = 318147687 := by omega
  rw [hjA]
  exact ⟨1334189, by decide, by norm_num⟩

/-- Private helper window j in [318147688, 318272688). -/
private theorem chunk_317500000_8 :
    ∀ j : ℕ, 318147688 ≤ j → j < 318272688 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 636295376) (x1 := 636545374) (lo := 636295445) (W := 362909)
    (Ds := offsets.take 172) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318272688, 318397688). -/
private theorem chunk_317500000_9 :
    ∀ j : ℕ, 318272688 ≤ j → j < 318397688 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 636545376) (x1 := 636795374) (lo := 636545445) (W := 350363)
    (Ds := offsets.take 157) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- Private helper window j in [318397688, 318500000). -/
private theorem chunk_317500000_10 :
    ∀ j : ℕ, 318397688 ≤ j → j < 318500000 → ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  obtain ⟨a, ha, hp⟩ := Certificate294.offset_window
    (x0 := 636795376) (x1 := 636999998) (lo := 636795445) (W := 296425)
    (Ds := offsets.take 141) (by decide)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (x := 2 * j) (by omega) (by omega) (by omega)
  exact ⟨a, List.mem_of_mem_take ha, hp⟩

/-- P0037 page 212, a bounded window of small prime companions. -/
theorem window317500000 :
    ∀ j : ℕ, 317500000 ≤ j → j < 318500000 →
      ∃ a ∈ offsets, (2 * j + a).Prime := by
  intro j hlo hj
  by_cases h0 : j < 317625000
  · exact chunk_317500000_0 j (by omega) h0
  by_cases h1 : j < 317750000
  · exact chunk_317500000_1 j (by omega) h1
  by_cases h2 : j < 317858307
  · exact chunk_317500000_2 j (by omega) h2
  by_cases h3 : j < 317858308
  · exact chunk_317500000_3 j (by omega) h3
  by_cases h4 : j < 317983308
  · exact chunk_317500000_4 j (by omega) h4
  by_cases h5 : j < 318108308
  · exact chunk_317500000_5 j (by omega) h5
  by_cases h6 : j < 318147687
  · exact chunk_317500000_6 j (by omega) h6
  by_cases h7 : j < 318147688
  · exact chunk_317500000_7 j (by omega) h7
  by_cases h8 : j < 318272688
  · exact chunk_317500000_8 j (by omega) h8
  by_cases h9 : j < 318397688
  · exact chunk_317500000_9 j (by omega) h9
  · exact chunk_317500000_10 j (by omega) hj

#print axioms window317500000

end LeanLab.DtRS1998.CoverUpper342Part1
