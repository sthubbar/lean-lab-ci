import LeanLab.HelfgottMajor.BookTailRates757

/-!
The conductor in the scalar comparison derived from Major arcs page 41, Lemma 4.5.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real
open S16LargeSide S16LargeNumeric

/-- The corrected large scalar comparison for all conductors at least three is equivalent to
its restriction to conductor three. The normalization is by the positive logarithmic density. -/
theorem large_scalar_iff_conductor_three :
    (type_of% @S16LargeNumeric.large_scalar) ↔
      (type_of% (@S16LargeNumeric.large_scalar 3 (by norm_num))) := by
  constructor
  · intro h
    exact h 3 (by norm_num)
  · intro hThree q hq δ T hδ hT
    have : NeZero q := ⟨by omega⟩
    have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
    have hT0 : 0 < T := by linarith
    let L (n : ℕ) := log ((n : ℝ) * T / (2 * π))
    let leftover := 1 / (4 * T * rateInv δ T) + 0.3 * log (2 * π) + 6.778
    let lhs (n : ℕ) := bookEnv δ T * (L n / (2 * π * rateMain n δ T) +
      1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError n T
    let α := 0.1065 / (π * δ) ^ 2
    let coeff := (4.226 - 1 / 10 ^ 6) * exp (-0.1598 * T) / (2 * π * 0.1598) +
      4.226 * exp (-α * T ^ 2) / (2 * π) * ((1 - 1 / (2 * α * T ^ 2)) / (2 * α * T))
    have hconst (n : ℕ) :
        (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L n / (2 * π * 0.1598)) +
        4.226 * (exp (-α * T ^ 2) * (L n / (2 * π)) *
          ((1 - 1 / (2 * α * T ^ 2)) / (2 * α * T))) = L n * coeff := by
      dsimp only [coeff]
      ring
    have hsmall : lhs 3 ≤ L 3 * coeff := by
      have h := hThree δ T hδ hT
      change lhs 3 ≤ _ at h
      exact h.trans_eq (hconst 3)
    change lhs q ≤ _
    rw [hconst q]
    have hLpos (n : ℕ) (hn : 1 ≤ n) : 0 < L n := by
      dsimp only [L]
      apply Real.log_pos
      rw [lt_div_iff₀ (by positivity), one_mul]
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnt : T ≤ (n : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hnr hT0.le
      linarith [Real.pi_lt_four]
    have hL3 := hLpos 3 (by norm_num)
    have hLq := hLpos q (by omega)
    have hLmono : L 3 ≤ L q := by
      have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqr hT0.le) (by positivity))
    obtain ⟨hR3, hRi⟩ := book_tail_rates_pos 3 δ T hδ hT
    have hRq := (book_tail_rates_pos q δ T hδ hT).1
    have hRmono : rateMain 3 δ T ≤ rateMain q δ T := by
      change rateInv δ T - 1 / (T * L 3) ≤ rateInv δ T - 1 / (T * L q)
      exact sub_le_sub_left (one_div_le_one_div_of_le (mul_pos hT0 hL3)
        (mul_le_mul_of_nonneg_left hLmono hT0.le)) _
    have hrem : 0 ≤ leftover := by
      have hlog : 0 ≤ log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      dsimp [leftover]
      positivity
    have hnormalize (n : ℕ) (hn : 0 < (n : ℝ)) (hLn : 0 < L n)
        (hRn : 0 < rateMain n δ T) :
        lhs n / L n = bookEnv δ T * (1 / (2 * π * rateMain n δ T) + 0.3 + leftover / L n) := by
      have hlog : log ((n : ℝ) * T) = L n + log (2 * π) := by
        dsimp only [L]
        rw [Real.log_div (by positivity) (by positivity)]
        ring
      dsimp only [lhs, leftover, ZeroCount1623.bookError]
      rw [hlog]
      field_simp [hLn.ne', hRn.ne', hRi.ne', hT0.ne', Real.pi_ne_zero]
      ring
    have hnorm : lhs q / L q ≤ lhs 3 / L 3 := by
      rw [hnormalize q (by positivity) hLq hRq, hnormalize 3 (by norm_num) hL3 hR3]
      apply mul_le_mul_of_nonneg_left _ (S16LargeCount.bookEnv_nonneg δ hT0)
      apply add_le_add
      · have hcoef : 0 < 2 * π := by positivity
        exact add_le_add_left
          (one_div_le_one_div_of_le (mul_pos hcoef hR3)
            (mul_le_mul_of_nonneg_left hRmono hcoef.le)) 0.3
      · exact div_le_div_of_nonneg_left hrem hL3 hLmono
    have hfinal : lhs q / L q ≤ coeff := hnorm.trans ((div_le_iff₀ hL3).2 (by
      rwa [mul_comm coeff]))
    exact (div_le_iff₀ hLq).mp hfinal |>.trans_eq (mul_comm coeff (L q))

end LeanLab.HelfgottMajor.BookTail757
