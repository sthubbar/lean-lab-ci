import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.ArcMain611

/-! The partial summation estimate preceding P0015 display 6.10 tilde on page 364.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset U1539 UpJ200.Lemma2MV

/-- The exceptional weighted exponential sum satisfies the same bound as each unweighted prefix. -/
theorem weighted_arc_bound (A B : ℕ) (β η : ℝ) (hβ : β ≤ 1)
    (hη : 0 < |η|) (hhalf : |η| ≤ 1 / 2) :
    ‖∑ m ∈ Ioc A B, (((m : ℝ) ^ (β - 1) : ℝ) : ℂ) * eC (η * m)‖ ≤ 1 / (2 * |η|) := by
  let w (m : ℕ) := (m : ℝ) ^ (β - 1)
  let S (j : ℕ) := ∑ m ∈ Ioc A j, eC (η * m)
  let W (j : ℕ) := ∑ m ∈ Ioc A j, (w m : ℂ) * eC (η * m)
  let K := 1 / (2 * |η|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw (m : ℕ) : 0 ≤ w m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hanti (m : ℕ) : w (m + 2) ≤ w (m + 1) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ (m + 1))
    linarith
  have hsum (j : ℕ) (hj : A ≤ j) : ‖S j‖ ≤ K := arc611_T_bound A j hj η hη hhalf
  by_cases hAB : A ≤ B
  · have rest (j : ℕ) (hj : A ≤ j) :
        ‖W j - (w (j + 1) : ℂ) * S j‖ ≤ (w (A + 1) - w (j + 1)) * K := by
      induction j, hj using Nat.le_induction with
      | base => simp [W, S]
      | succ j hj ih =>
        have hd := sub_nonneg.mpr (hanti j)
        have step : W (j + 1) - (w (j + 2) : ℂ) * S (j + 1) =
            (W j - (w (j + 1) : ℂ) * S j) + ((w (j + 1) - w (j + 2) : ℝ) : ℂ) * S (j + 1) := by
          simp only [W, S, sum_Ioc_succ_top hj, Complex.ofReal_sub]
          ring
        rw [step]
        calc _ ≤ ‖W j - (w (j + 1) : ℂ) * S j‖ +
              ‖((w (j + 1) - w (j + 2) : ℝ) : ℂ) * S (j + 1)‖ := norm_add_le _ _
             _ ≤ (w (A + 1) - w (j + 1)) * K + (w (j + 1) - w (j + 2)) * K := by
               rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
               exact add_le_add ih (mul_le_mul_of_nonneg_left (hsum _ (by omega)) hd)
             _ = _ := by ring
    have hfirst : w (A + 1) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.succ_pos A
      · linarith
    change ‖W B‖ ≤ K
    calc _ = ‖(W B - (w (B + 1) : ℂ) * S B) + (w (B + 1) : ℂ) * S B‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
         _ ≤ (w (A + 1) - w (B + 1)) * K + w (B + 1) * K := by
           rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
           exact add_le_add (rest B hAB) (mul_le_mul_of_nonneg_left (hsum B hAB) (hw _))
         _ = w (A + 1) * K := by ring
         _ ≤ _ := mul_le_of_le_one_left hK hfirst
  · simpa [Finset.Ioc_eq_empty_of_le (by omega : B ≤ A)] using hK

end LeanLab.ExceptionalSet.Task737
