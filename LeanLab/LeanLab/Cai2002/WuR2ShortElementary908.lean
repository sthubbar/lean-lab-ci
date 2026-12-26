/- Wu 1993 page 113, Lemma 2.5.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_small_unrestricted_short

open Finset Real

namespace LeanLab.Cai2002

open Classical in
/-- Split the twisted Mangoldt sum over two disjoint intervals. -/
theorem wu_r2_short_interval_cut908 :
    type_of% leaf_wu_R2_small_unrestricted_short_interval_cut := by
  intro f χ z t u hzt htu
  let whole := (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u)
  let left := (range (⌊t⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ t)
  let right := (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => t < (n : ℝ) ∧ (n : ℝ) ≤ u)
  let F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  change ‖∑ n ∈ whole, F n‖ ≤ ‖∑ n ∈ left, F n‖ + ‖∑ n ∈ right, F n‖
  have hfloor := Nat.floor_mono htu
  have hunion : whole = left ∪ right := by
    ext n
    simp only [whole, left, right, mem_filter, mem_range, mem_union]
    constructor
    · rintro ⟨hnu, hzn, hleu⟩
      rcases le_or_gt (n : ℝ) t with hl | hr
      · exact Or.inl ⟨Nat.lt_succ_of_le (Nat.le_floor hl), hzn, hl⟩
      · exact Or.inr ⟨hnu, hr, hleu⟩
    · rintro (⟨hnt, hzn, hlet⟩ | ⟨hnu, htn, hleu⟩)
      · exact ⟨by omega, hzn, hlet.trans htu⟩
      · exact ⟨hnu, hzt.trans_lt htn, hleu⟩
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro n hl hr
    exact ((Finset.mem_filter.mp hr).2.1.not_ge) (Finset.mem_filter.mp hl).2.2
  rw [hunion, Finset.sum_union hdisj]
  exact norm_add_le _ _

/-- The number of conductors times the largest cube gives the budget. -/
theorem wu_r2_short_conductor_budget908 :
    type_of% leaf_wu_R2_small_unrestricted_short_conductor_budget := by
  intro r X hr hX
  have hX0 : 0 < X := by linarith
  have hlog : 1 ≤ log X := (Real.le_log_iff_exp_le hX0).2
    (Real.exp_one_lt_three.le.trans hX)
  have hlog0 : 0 ≤ log X := zero_le_one.trans hlog
  let b := ⌊log X ^ r⌋₊
  have hpow : 1 ≤ log X ^ r := Real.one_le_rpow hlog hr.le
  have hb : (b : ℝ) ≤ log X ^ r := Nat.floor_le (zero_le_one.trans hpow)
  have hcard : ((Icc 2 b).card : ℝ) ≤ (b : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show b + 1 - 2 ≤ b by omega)
  calc
    ∑ f ∈ Icc 2 b, (f : ℝ) ^ 3 ≤ ∑ _f ∈ Icc 2 b, (b : ℝ) ^ 3 := by
      refine Finset.sum_le_sum fun f hf => ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg f) (by exact_mod_cast (mem_Icc.mp hf).2) 3
    _ = ((Icc 2 b).card : ℝ) * (b : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (b : ℝ) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (b : ℝ) ^ 4 := by ring
    _ ≤ (log X ^ r) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb 4
    _ = log X ^ (4 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    _ ≤ log X ^ (4 * r + 1) := Real.rpow_le_rpow_of_exponent_le hlog (by linarith)

end LeanLab.Cai2002
