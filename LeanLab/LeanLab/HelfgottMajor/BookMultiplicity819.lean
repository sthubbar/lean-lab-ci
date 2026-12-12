import LeanLab.HelfgottMajor.SPLIT_book_count_le_main_add_error
import LeanLab.HelfgottMajor.SPLIT_Gaussian123Base_tail_mass_of_corollary

/-!
Multiplicity in a high unit window. The local count replaces the global count
in the auxiliary exponential estimate for the proof of Helfgott Lemma 4.5,
P0014 pages 40 and 41. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookMultiplicity819

open Real ZeroCount1623

/-- At height at least one hundred and modulus at most the exponential of the
height, the local Jensen count controls the multiplicity of a single strip zero.
The count is taken at the primitive conductor, using the identical strip
multiplicity for the inducing character. -/
theorem zero_multiplicity_subexponential_of_le_exp (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : χ.LFunction s = 0)
    (hre0 : 0 < s.re) (hre1 : s.re < 1) (him : 100 ≤ |s.im|)
    (hqt : (q : ℝ) ≤ exp |s.im|) :
    (analyticOrderNatAt χ.LFunction s : ℝ) ≤ exp (0.6 * |s.im|) := by
  classical
  let t := |s.im|
  have ht : 100 ≤ t := him
  have ht0 : 0 < t := by linarith only [ht]
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcpos : (0 : ℝ) < χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hs' : s ∈ stripZeros χ.primitiveCharacter t := by
    rw [← Decomp269c.stripZeros_primitiveCharacter q χ t]
    exact ⟨hs, hre0, hre1, le_rfl⟩
  have hcount := SplitGaussian123.tail_shifted_unit_count χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive t ht 0 {s} (by
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst z
      exact ⟨⟨hs'.1, hs'.2.1, hs'.2.2.1⟩, by simp [t], by simp [t]⟩)
  simp only [Finset.sum_singleton, Nat.cast_zero, zero_add, mul_one] at hcount
  have hclog := (log_le_iff_le_exp hcpos).mpr (hcq.trans hqt)
  have hlog : log ((χ.conductor : ℝ) * t / (2 * π)) ≤ 2 * t := by
    rw [log_div (mul_ne_zero hcpos.ne' ht0.ne') (by positivity), log_mul hcpos.ne' ht0.ne']
    have hden := log_nonneg (show 1 ≤ 2 * π by linarith only [pi_gt_three])
    linarith only [hclog, log_le_sub_one_of_pos ht0, hden]
  have hexp := pow_div_factorial_le_exp (0.6 * t) (by positivity) 4
  have hcubic := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) ht 3) ht0.le
  norm_num [Nat.factorial] at hexp hcubic
  have hscalar : 2000 * t ≤ exp (0.6 * t) := by nlinarith only [hexp, hcubic, ht0]
  change (mult χ s : ℝ) ≤ exp (0.6 * t)
  rw [Decomp269c.mult_eq_primitiveCharacter q χ hre0 hre1 hs]
  exact (show (mult χ.primitiveCharacter s : ℝ) ≤ 2000 * t by
    unfold mult
    linarith only [hcount, hlog]).trans hscalar

end LeanLab.HelfgottMajor.BookMultiplicity819
