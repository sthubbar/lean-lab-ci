/-
P0088 page 10 Lemma 3.1 and page 11 display 42.
An exact negation of the sealed upper-half Type I input.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma31Endpoint768
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one
import LeanLab.KumchevLiu2007.SPLIT_type_one_window_lower

namespace LeanLab.KumchevLiu2007.Task791

open Filter MeasureTheory
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. The sealed Type I input
fails at the square root endpoint. Use a large natural q, x equal to sixteen
q to the fourth, y equal to four q squared, frequency one over q, and M and
the divisor coefficients equal to one. The lower bound x over six survives
while the claimed upper bound loses a logarithm. -/
theorem upper_half_type_one_endpoint_fails :
    ¬ (type_of% @BlockSplit628.upper_half_type_one) := by
  intro hclaim
  obtain ⟨B, _hB, h⟩ := hclaim 1 one_pos
  obtain ⟨C, x0, hC, _hx0, h⟩ := h B le_rfl
  obtain ⟨q, hq0, hq10, hparam⟩ :=
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x0)).and
      ((eventually_ge_atTop (10 : ℕ)).and (Task768.endpoint_rational_parameters B (6 * C)))).exists
  let y := 4 * (q : ℝ) ^ 2
  let x := y ^ 2
  change 6 * C < Real.log x ∧ Real.log x ^ B ≤ (q : ℝ) ∧
    (q : ℝ) ≤ y / Real.log x ^ B ∧ 1 ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B at hparam
  obtain ⟨hlog, hqlo, hqhi, hM⟩ := hparam
  have hq10' : (10 : ℝ) ≤ q := by exact_mod_cast hq10
  have hqy : (q : ℝ) ≤ y := by dsimp [y]; nlinarith [sq_nonneg ((q : ℝ) - 1)]
  have hy10 : 10 ≤ y := hq10'.trans hqy
  have hyx : y ≤ x := by dsimp [x]; nlinarith [sq_nonneg (y - 1)]
  have hxx : x0 ≤ x := hq0.trans (hqy.trans hyx)
  have hx100 : 100 ≤ x := by
    calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      _ ≤ y ^ 2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hy10
  have hs : Real.sqrt x = y := Real.sqrt_sq (by linarith)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hα : |(1 : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  have hu := h x y hxx hs.le hyx ((1 : ℝ) / q) q 1 isCoprime_one_left hqlo hqhi hα
    (fun _ => 1) (fun _ => by simp) 1 le_rfl hM
  have hl := BlockSplit628.type_one_window_lower x hx100 ((1 : ℝ) / q)
  rw [hs] at hl
  have hineq : x / 6 ≤ C * x / Real.log x := by
    simpa only [Real.rpow_one] using hl.trans hu
  rw [le_div_iff₀ (by linarith : 0 < Real.log x)] at hineq
  nlinarith [mul_pos (show 0 < x by linarith) (sub_pos.mpr hlog)]

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. At the square root
endpoint the off-diagonal part of the Type I overlap expansion vanishes
for any coefficients. An interval above x cannot meet two different
square frequencies in a window of length square root x. -/
theorem type_one_endpoint_offdiagonal_zero (x : ℝ) (hx : 0 < x) (c : ℕ → ℂ) :
    (∑ m ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).erase m,
        max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - Real.sqrt x)) *
          (c m * (starRingEnd ℂ) (c n)).re) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.sum_eq_zero
  intro n hn
  have hne := (Finset.mem_erase.mp hn).1
  let a := max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - Real.sqrt x)
  let b := min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2))
  have hzero : max 0 (b - a) = 0 := by
    apply max_eq_left
    by_contra h
    have hab : a < b := sub_pos.mp (lt_of_not_ge h)
    have hxm : b ≤ (m : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hxn : b ≤ (n : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hm : (m : ℝ) ^ 2 - Real.sqrt x ≤ a :=
      (sub_le_sub_right (le_max_left _ _) _).trans (le_max_right _ _)
    have hn : (n : ℝ) ^ 2 - Real.sqrt x ≤ a :=
      (sub_le_sub_right (le_max_right _ _) _).trans (le_max_right _ _)
    have hmn := BlockSplit628.window_unique x hx a (le_max_left _ _)
      ⟨hab.trans_le hxm, by linarith⟩ ⟨hab.trans_le hxn, by linarith⟩
    exact hne hmn.symm
  change max 0 (b - a) * _ = 0
  rw [hzero, zero_mul]

end LeanLab.KumchevLiu2007.Task791
