/-
P0088 page 10 Lemma 3.1 with the logarithmic margin on the interval length.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeI628
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 with the corrected logarithmic margin.
The divisor bounded Type I estimate on main gives the unit bounded case.
The zero coefficient index never occurs in a divisor sum. -/
theorem upper_half_type_one_corrected_clean (A : ℝ) (hA : 0 < A) :
    type_of% (upper_half_type_one_corrected A hA) := by
  obtain ⟨B0, hB0, h⟩ := cofactor_typeI628 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hy hyx α q a hcop hqlo hqhi hα w hw M hM hMcap
  let v (d : ℕ) : ℂ := if d = 0 then 0 else w d
  have hv (d : ℕ) : ‖v d‖ ≤ (d.divisors.card : ℝ) := by
    by_cases hd : d = 0
    · simp [v, hd]
    have hcard : 1 ≤ d.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
    simpa only [v, ite_eq_right hd] using (hw d).trans (by exact_mod_cast hcard)
  have heq (n : ℕ) :
      (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), v d) =
        ∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [v, ite_eq_right (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne']
  simpa only [quadraticEnergy, heq] using h x y hx hy hyx α q a hcop hqlo hqhi hα M hM hMcap v hv

end LeanLab.KumchevLiu2007.BlockSplit628
