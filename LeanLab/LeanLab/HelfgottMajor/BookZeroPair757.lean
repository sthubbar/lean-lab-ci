import LeanLab.HelfgottMajor.ZeroCount1623

/-!
The arithmetic of the paired count cited in Helfgott Part I page 86 footnote 5.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroPair757

/-- The pair error and the count asymmetry together characterize simultaneous one sided bounds. -/
theorem two_one_sided_errors_iff (a b m E : ℝ) :
    (|a - m| ≤ E ∧ |b - m| ≤ E) ↔
      |a + b - 2 * m| + |a - b| ≤ 2 * E := by
  constructor
  · rintro ⟨ha, hb⟩
    rw [abs_le] at ha hb
    rcases le_total 0 (a + b - 2 * m) with hsum | hsum <;>
      rcases le_total 0 (a - b) with hdiff | hdiff
    · rw [abs_of_nonneg hsum, abs_of_nonneg hdiff]
      linarith
    · rw [abs_of_nonneg hsum, abs_of_nonpos hdiff]
      linarith
    · rw [abs_of_nonpos hsum, abs_of_nonneg hdiff]
      linarith
    · rw [abs_of_nonpos hsum, abs_of_nonpos hdiff]
      linarith
  · intro h
    have hs := le_abs_self (a + b - 2 * m)
    have hs' := neg_le_abs (a + b - 2 * m)
    have hd := le_abs_self (a - b)
    have hd' := neg_le_abs (a - b)
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The lower side of Bennett et al. Corollary 1.2 in the first height band.
Here the main term is already below the permitted error. -/
theorem bmor_lower_at_short_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) (hshort : T ≤ 0.298 * Real.pi) :
    T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) -
      (0.298 * Real.log ((q : ℝ) * T) + 4.358) ≤
        ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset, (ZeroCount1623.mult χ ρ : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hqT : 1 ≤ (q : ℝ) * T := by
    calc
      _ ≤ 2 * (5 / 7 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul hq2 hT (by norm_num) (by positivity)
  have hdenom : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_le_mul hpi he (by norm_num) (by linarith : 0 ≤ 2 * Real.pi)]
  have hlog : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
      Real.log ((q : ℝ) * T) := by
    rw [Real.log_div (by positivity) (by positivity)]
    linarith [Real.log_nonneg hdenom]
  have hscale : T / Real.pi ≤ 0.298 := (div_le_iff₀ Real.pi_pos).2 hshort
  have hmain : T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
      0.298 * Real.log ((q : ℝ) * T) := by
    calc
      _ ≤ T / Real.pi * Real.log ((q : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Real.log_nonneg hqT)
  have hcount : 0 ≤ ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset,
      (ZeroCount1623.mult χ ρ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end LeanLab.HelfgottMajor.BookZeroPair757
