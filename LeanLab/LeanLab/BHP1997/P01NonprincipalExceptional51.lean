/-
P0069 page 19, page 43 Lemma 29 and page 3 display 1.9.
DOI 10.1017/cbo9780511526091.004.

The count and the moment refer to the same exceptional family. The moment
for the lab coefficient remains the cited display 5.1 input. The transfer
uses its estimate only at the selected logarithmic power.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DQLeaf518Split
import LeanLab.BHP1997.SPLIT_P01_lower_exceptional
import LeanLab.BHP1997.S64LowExcCharNonprincipal

namespace LeanLab.BHP1997.SplitP01

open Classical Complex MeasureTheory DecompC165b DecompC165d LowerShortC165

/-- LEAF MEDIUM. P0069 page 43 Lemma 29, displays 5.1 and 5.3.
CONDITIONAL on the height moment at the selected exponent and the divisor
bound. The exceptional set is fixed. Sum the checked per-character Perron
inequality from S64LowExcCharNP.leaf_char_nonprincipal_of_leaves over
the nonprincipal characters outside that set. Use Prep1121LowExc.leaf_card_le
and Prep1121LowExc.leaf_error_arith for the sum of the errors. -/
theorem leaf_P01_nonprincipal_window_of_level_moment
    (b : ℝ → ℕ → ℝ) {ε B A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * (k.divisors.card : ℝ) ^ B)
    (E : ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Y / ((q : ℝ) * sieveQ ε x)
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E x q).filter (· ≠ 1),
        ∫ t in (-Y)..Y,
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) ≤
        C * (Y / T ^ 2) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      ∀ z : ℝ, ((q : ℝ) * sieveQ ε x) / (6 * Y) ≤ z →
        z ≤ 6 * q * sieveQ ε x / Y →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E x q).filter (· ≠ 1),
          ∫ y in (Y / 2)..(3 * Y),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
  sorry

/-- LEAF EASY. P0069 page 3, display 1.9 and its exceptional count.
A common constant serves as the lower threshold for both estimates and
preserves their bounds at nonnegative scales. -/
theorem leaf_P01_nonprincipal_shared_constant (Ccount Cwindow : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ Ccount ≤ C ∧ Cwindow ≤ C ∧
      (∀ r : ℝ, 0 ≤ r → Ccount * r ≤ C * r ∧ Cwindow * r ≤ C * r) := by
  sorry

/-- Page 3 display 1.9 restricted to nonprincipal characters.
CONDITIONAL on display 5.1 with the page 19 count for the same family, and
on the single-level transfer and shared constant leaves. -/
theorem p01_nonprincipal_exceptional_of_51
    (hTransfer : type_of% @leaf_P01_nonprincipal_window_of_level_moment)
    (hConstant : type_of% @leaf_P01_nonprincipal_shared_constant)
    (h51 : type_of% @DQLeaf518Split.leaf_518_E_M0) :
    type_of% @leaf_P01_nonprincipal_exceptional := by
  intro h4 h9 ω hω hzω ε hε hε8
  obtain ⟨E, hE⟩ := h51 h4 h9 ω hω hzω hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨Ccount, hcount⟩ := hE A hA A hA
  obtain ⟨Cwindow, hwindow⟩ := hTransfer
    (lowerShortWeight ω ε) hε hA (lowerShortWeight_divisor_bound ω ε (le_refl 4))
    (E A) ⟨Ccount, fun x hx q hq hqQ => (hcount x hx q hq hqQ).2⟩
  obtain ⟨C, h1, hcountC, hwindowC, hscale⟩ :=
    hConstant Ccount Cwindow
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (h1.trans hx)
  refine ⟨?_, ?_⟩
  · refine (hcount x (hcountC.trans hx) q hq hqQ).1.trans ?_
    have hnonneg := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) (1 / 2))
      (Real.rpow_nonneg hlog (-2 * A))
    simpa only [mul_assoc] using (hscale _ hnonneg).1
  · intro z hzlo hzhi
    refine (hwindow x (hwindowC.trans hx) q hq hqQ z hzlo hzhi).trans ?_
    have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith [h1.trans hx]) _
    have hnonneg := mul_nonneg
      (mul_nonneg (sq_nonneg ((q : ℝ) * sieveQ ε x)) hY)
      (Real.rpow_nonneg hlog (-A))
    simpa only [mul_assoc] using (hscale _ hnonneg).2

/-- The exact nonprincipal step of display 1.9. CONDITIONAL on the
display 5.1 input with its count and the two nonprincipal leaves. -/
theorem p01_nonprincipal_exceptional_assembled : type_of% @leaf_P01_nonprincipal_exceptional :=
  p01_nonprincipal_exceptional_of_51 @leaf_P01_nonprincipal_window_of_level_moment
    @leaf_P01_nonprincipal_shared_constant @DQLeaf518Split.leaf_518_E_M0

end LeanLab.BHP1997.SplitP01
