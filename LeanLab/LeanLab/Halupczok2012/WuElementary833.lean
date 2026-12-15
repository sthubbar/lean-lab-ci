import LeanLab.Halupczok2012.SPLIT_leaf_wu2004_thm5_sifted

/-!
Elementary steps of the sifting passage in Halupczok page 345, citing Wu 2004
Theorem 5. These are twins of two existing open declarations in the Wu split.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompJ219LeavesWu

open Finset
open scoped Classical

/-- Halupczok page 345, proof of Corollary 1.3. The prime divisor lower bound
used in the Wu sifting condition is equivalent to excluding small prime divisors. -/
theorem split_sifted_iff_no_small_divisor_proved_t833 (n : ℕ) (Z : ℝ) :
    ((∀ r : ℕ, r.Prime → r ∣ n → Z ≤ r) ↔ (∀ r : ℕ, r.Prime → r < Z → ¬ r ∣ n)) := by
  constructor
  · intro h r hp hsmall hdvd
    exact (not_lt_of_ge (h r hp hdvd)) hsmall
  · intro h r hp hdvd
    exact le_of_not_gt (fun hsmall => h r hp hsmall hdvd)

/-- Halupczok page 345, proof of Corollary 1.3. Enlarging the Wu counting set
from the upper half to the whole interval preserves a lower bound. -/
theorem split_bound_of_upper_half_proved_t833 {δ x : ℝ} (c : ℝ) :
    c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  intro h
  refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hmem, hprime, hP2, hsift, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hmem, hprime, hP2, hsift⟩

/-- Halupczok page 345, proof of Corollary 1.3. The full sifted Wu count follows
from the upper half lower bound. Conditional on the supplied upper half input. -/
theorem sifted_count_of_upper_half
    (hupper : type_of% @split_p2_sifted_lower_bound_upper_half) :
    type_of% @leaf_wu2004_thm5_sifted := by
  obtain ⟨δ, hδ, c, hc, x0, hx0, hbound⟩ := hupper
  refine ⟨δ, hδ, c, hc, x0, hx0, fun x hx => ?_⟩
  apply split_bound_of_upper_half_proved_t833 (δ := δ) (x := x) c
  refine (hbound x hx).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp', hprime, hP, hdiv, hhalf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp', hprime, hP,
    (split_sifted_iff_no_small_divisor_proved_t833 (p + 2) (x ^ δ)).mpr hdiv, hhalf⟩

end LeanLab.Halupczok2012.DecompJ219LeavesWu
