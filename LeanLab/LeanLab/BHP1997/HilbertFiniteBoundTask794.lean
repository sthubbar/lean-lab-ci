/-
P0069 page 52 display 5.21. A finite cardinality bound for the Hilbert
form used in Montgomery and Vaughan, Hilbert's Inequality, Theorem 1.
The bound reaches their constant for at most five frequencies.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_521_mvt

set_option autoImplicit false

namespace LeanLab.BHP1997.Audit7577
open Complex

/-- The triangle inequality and the two spacing bounds give a factor of
the number of other frequencies at each index. This is a cardinality
dependent bound for the cited form behind P0069 page 52 display 5.21. -/
theorem hilbert_cardinality_bound_task794 (S : Finset ℕ) (lam δ : ℕ → ℝ) (x : ℕ → ℂ)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ r ≤ |lam r - lam s|) :
    ‖∑ r ∈ S, ∑ s ∈ S.erase r, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤
      ((S.card : ℝ) - 1) * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r := by
  let w : ℕ → ℝ := fun r => ‖x r‖ ^ 2 / δ r
  have hterm (r : ℕ) (hr : r ∈ S) (s : ℕ) (hs : s ∈ S.erase r) :
      ‖x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤ (w r + w s) / 2 := by
    obtain ⟨hsr, hsS⟩ := Finset.mem_erase.mp hs
    have hgapr := hgap r hr s hsS hsr.symm
    have hgaps : δ s ≤ |lam r - lam s| := by
      rw [abs_sub_comm]
      exact hgap s hsS r hr hsr
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real]
    calc
      _ ≤ ((‖x r‖ ^ 2 + ‖x s‖ ^ 2) / 2) / |lam r - lam s| :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖x r‖ - ‖x s‖)]) (abs_nonneg _)
      _ = (‖x r‖ ^ 2 / |lam r - lam s| + ‖x s‖ ^ 2 / |lam r - lam s|) / 2 := by ring
      _ ≤ (w r + w s) / 2 :=
        div_le_div_of_nonneg_right
          (add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (hδ r hr) hgapr)
            (div_le_div_of_nonneg_left (sq_nonneg _) (hδ s hsS) hgaps)) (by norm_num)
  have herase (r : ℕ) : S.erase r = S.filter (· ≠ r) := by
    ext s
    simp [and_comm]
  have hswap : (∑ r ∈ S, ∑ s ∈ S.erase r, w s) = ∑ r ∈ S, ∑ s ∈ S.erase r, w r := by
    simp only [herase, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : r = s
    · simp [h]
    · simp [h, Ne.symm h]
  have hcount : (∑ r ∈ S, ∑ _s ∈ S.erase r, w r) = ((S.card : ℝ) - 1) * ∑ r ∈ S, w r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem hr]
  calc
    _ ≤ ∑ r ∈ S, ∑ s ∈ S.erase r, (w r + w s) / 2 :=
      norm_sum_le_of_le _ fun r hr => norm_sum_le_of_le _ (hterm r hr)
    _ = ((S.card : ℝ) - 1) * ∑ r ∈ S, w r := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [hswap, hcount]
      ring

/-- The cited local-spacing constant in P0069 page 52 display 5.21
follows from the cardinality estimate for at most five frequencies. -/
theorem hilbert_five_frequencies_task794 (S : Finset ℕ) (lam δ : ℕ → ℝ) (x : ℕ → ℂ)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ r ≤ |lam r - lam s|)
    (hcard : S.card ≤ 5) :
    ‖∑ r ∈ S, ∑ s ∈ S.erase r, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤
      3 * Real.pi / 2 * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r := by
  have hcardReal : (S.card : ℝ) ≤ 5 := by exact_mod_cast hcard
  have hw : 0 ≤ ∑ r ∈ S, ‖x r‖ ^ 2 / δ r :=
    Finset.sum_nonneg fun r hr => div_nonneg (sq_nonneg _) (hδ r hr).le
  exact (hilbert_cardinality_bound_task794 S lam δ x hδ hgap).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hw)

end LeanLab.BHP1997.Audit7577
