import LeanLab.Halupczok2012.Statements

/-!
Elementary steps of the Wu sifting reduction used in Halupczok journal
pages 345 to 346, Corollary 1.3. The short interval Wu input is from
Wu 2004 Theorem 5 and the proof adaptation on arXiv page 42.
https://doi.org/10.5802/jtnb.839
https://arxiv.org/abs/0705.1652
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompJ219LeavesWu

open Finset
open scoped Classical

/-- The prime divisor form of the sifting condition equals the exclusion form.
Halupczok journal pages 345 to 346, proof of Corollary 1.3. -/
theorem sifted_iff_no_small_divisor_proved (n : ℕ) (Z : ℝ) :
    ((∀ r : ℕ, r.Prime → r ∣ n → Z ≤ r) ↔ (∀ r : ℕ, r.Prime → r < Z → ¬ r ∣ n)) := by
  constructor
  · intro h r hr hrZ hdiv
    exact (not_lt_of_ge (h r hr hdiv)) hrZ
  · intro h r hr hdiv
    exact le_of_not_gt fun hrZ => h r hr hrZ hdiv

/-- A lower bound for the restricted upper-half count is a lower bound for
the full window. Halupczok journal pages 345 to 346, proof of Corollary 1.3. -/
theorem bound_of_upper_half_proved {δ x : ℝ} (c : ℝ) :
    c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  intro h
  apply h.trans
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    obtain ⟨hpw, hprime, hP, hdiv, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpw, hprime, hP, hdiv⟩)

end LeanLab.Halupczok2012.DecompJ219LeavesWu
