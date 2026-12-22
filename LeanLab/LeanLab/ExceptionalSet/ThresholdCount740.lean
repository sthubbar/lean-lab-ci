import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Montgomery and Vaughan page 367, display 8.3.
The normalized threshold in the lab is x over four.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open Filter Finset Real

/-- At arbitrarily large scales the small value estimate at the Section 8 threshold
alone gives no power saving at the normalized threshold used for Theorem 5.1.
The witness is a constant real function on the window of even integers. -/
theorem section8_threshold_count_obstruction {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1)
    (C : ℝ) (X0 : ℕ) :
    ∃ x : ℕ, X0 ≤ x ∧ ∃ R : ℕ → ℝ,
      ((Icc (x / 2 + 1) x).filter
        (fun n => Even n ∧ R n ≤ (x : ℝ) ^ (1 - 2 * δ))).card = 0 ∧
      C * (x : ℝ) ^ θ < (((Icc (x / 2 + 1) x).filter
        (fun n => Even n ∧ R n ≤ (x : ℝ) / 4)).card : ℝ) := by
  classical
  have ht : Tendsto (fun k : ℕ => 4 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hg (s : ℝ) (hs : 0 < s) (B : ℝ) :
      ∀ᶠ k : ℕ in atTop, B < (4 * (k : ℝ)) ^ s :=
    ((tendsto_rpow_atTop hs).comp ht).eventually_gt_atTop B
  obtain ⟨k, hk, hkpos, hlow, hhigh⟩ :=
    ((eventually_ge_atTop X0).and ((eventually_ge_atTop 1).and
      ((hg (2 * δ) (by linarith) 4).and (hg (1 - θ) (by linarith) (4 * C))))).exists
  let x : ℕ := 4 * k
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by dsimp [x]; omega)
  have hxcast : (x : ℝ) = 4 * (k : ℝ) := by simp [x]
  rw [← hxcast] at hlow hhigh
  have hsmall : (x : ℝ) ^ (1 - 2 * δ) < x / 4 := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
    exact div_lt_div_of_pos_left hxpos (by norm_num) hlow
  have hbig : C * (x : ℝ) ^ θ < (k : ℝ) := by
    rw [Real.rpow_sub hxpos, Real.rpow_one, lt_div_iff₀ (Real.rpow_pos_of_pos hxpos θ)] at hhigh
    linarith only [hhigh, hxcast]
  refine ⟨x, by dsimp [x]; omega, fun _ => x / (4 : ℝ), ?_, ?_⟩
  · simp [not_le.mpr hsmall]
  · apply hbig.trans_le
    exact_mod_cast (show k ≤ _ from calc
      k = (range k).card := (card_range k).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun i => 2 * (k + i + 1))
        · intro i hi
          have hi' := mem_range.mp hi
          simp only [Finset.mem_coe, mem_filter, mem_Icc, le_refl, and_true]
          exact ⟨⟨by dsimp [x]; omega, by dsimp [x]; omega⟩, ⟨k + i + 1, by omega⟩⟩
        · intro i hi j hj hij
          dsimp at hij
          omega)

end LeanLab.ExceptionalSet.BG2026
