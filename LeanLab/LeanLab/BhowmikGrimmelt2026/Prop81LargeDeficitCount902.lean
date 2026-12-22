/-
The empty count in the upper portion of the Proposition 8.1 split width.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.Prop81LargeDeficit902

namespace LeanLab.BhowmikGrimmelt2026

attribute [local instance] Classical.propDecidable

/-- The exact secondary filter of the Proposition 8.1 split is empty above
log X equal to eight when the scaled deficit is between one quarter and one
half. The singular coefficient bound of page 23 display 6.5 is the input. -/
theorem leaf_count_second_eq_zero_of_large_deficit902 (h65 : Bound65)
    (X : ℝ) (hX : 2 ≤ X) (hlog : 8 ≤ Real.log X)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδhi : δ ≤ (1 / 2) / Real.log X) (hδlo : 1 / 4 ≤ δ * Real.log X) :
    ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter (fun N : ℕ => Even N ∧
        ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
            (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
          (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
            singular N * N * r / (Nat.totient r : ℝ) ^ 2 + X ^ (1 - (1 : ℝ) / 10)) / 2)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hwin, _, hbad⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hwin
  have hnlo : X / 2 ≤ (n : ℝ) := Nat.ceil_le.mp hlo
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
  apply hbad
  simpa only [betaC] using character_term_le_half_threshold_of_large_deficit902
    X δ (singular n) r (Nat.totient r) (genSing χ χ n) n hX hlog hδ hδhi hδlo
    hn1 hnX (Nat.cast_nonneg r) (h65 r r χ χ hprim hprim n hn1)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_count_second_eq_zero_of_large_deficit902
