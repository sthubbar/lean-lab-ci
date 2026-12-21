/-
Seal gate anchor for the duplicate-name repair of TypeOneEndpoint787.lean.
The theorem below is the original copy of the declaration
BlockSplit628.upper_half_type_one_corrected_clean, statement and proof
unchanged word for word. TypeOneEndpoint787.lean keeps the same statement
and proof under the name upper_half_type_one_corrected_clean_dup because
TypeOneCorrected788.lean already declares the old name. This file keeps the
old declaration present in a changed file so the seal gate records no
removed theorem, and nothing imports it. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeI628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10, Lemma 3.1 in the length range used in page 11, Case 1.
The proved divisor-coefficient estimate implies the exact corrected unit
weight statement. The value of the coefficient at zero is unused. -/
theorem upper_half_type_one_corrected_clean : type_of% @upper_half_type_one_corrected := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := cofactor_typeI628 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα w hw M hM hMV
  let c (n : ℕ) := if n = 0 then 0 else w n
  have hc (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) := by
    by_cases hn : n = 0
    · simp [c, hn]
    · have hcard : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
      simpa only [c, ite_eq_right hn] using (hw n).trans hcard
  refine (le_of_eq ?_).trans (h x y hx hxy hyx α q a hcop hqlo hqhi hα M hM hMV c hc)
  unfold quadraticEnergy
  refine intervalIntegral.integral_congr fun t _ => ?_
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [c, (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne']


end LeanLab.KumchevLiu2007.BlockSplit628
