import LeanLab.HelfgottMajor.Prep1121ContourRect
import LeanLab.HelfgottMajor.MainHyps123
import LeanLab.HelfgottMajor.Gamma503
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
A rectangle height condition from P0014 page 33.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

open Real Set
open SplitGaussian123 MainLemma41Split123

/-- P0014 page 33, display 4.7, uses a positive rectangle height.
With the cited count of Helfgott Part I page 86, display 3.95, a primitive character
modulo three and a pole in the rectangle at height parameter minus one thousand
refute the sealed assertion for unrestricted height parameters. -/
theorem poles_off_origin_false_of_book_zero_count (hB : MainHyps123.BookZeroCount) :
    ¬ (type_of% @Prep1121ContourRect.poles_off_origin) := by
  intro H
  have primitive_mod_three_exists :
      ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive := by
    have hCard : 1 < Nat.card (DirichletCharacter ℂ 3) := by
      rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      norm_num [Nat.totient_prime]
    have : Nontrivial (DirichletCharacter ℂ 3) :=
      Finite.one_lt_card_iff_nontrivial.mp hCard
    obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact ⟨χ, h⟩

  have book_mod_three_main_gt_error :
      ZeroCount1623.bookError 3 1000 < ZeroCount1623.bookMain 3 1000 := by
    have hLog : 1 ≤ log (3000 / (2 * π * exp 1)) := by
      rw [← exp_le_exp, exp_log (by positivity), le_div_iff₀ (by positivity)]
      have hh : 2 * π * exp 1 ≤ 24 := by
        have h := mul_le_mul (show 2 * π ≤ 8 by linarith [pi_lt_four])
          exp_one_lt_three.le (exp_nonneg _) (by positivity)
        norm_num at h
        exact h
      have h := mul_le_mul exp_one_lt_three.le hh (by positivity) (by norm_num)
      linarith
    have h12 : log (3000 : ℝ) ≤ 12 := by
      rw [← exp_le_exp, exp_log (by norm_num)]
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) exp_one_gt_two.le 12
      rw [exp_one_pow] at h
      norm_num at h
      linarith
    have hMain : 125 ≤ 1000 / (2 * π) * log (3000 / (2 * π * exp 1)) := by
      have h : 125 ≤ 1000 / (2 * π) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [pi_lt_four]
      have hh := mul_le_mul_of_nonneg_left hLog (show (0 : ℝ) ≤ 1000 / (2 * π) by positivity)
      linarith
    unfold ZeroCount1623.bookMain ZeroCount1623.bookError
    norm_num only [Nat.cast_ofNat, show (3 : ℝ) * 1000 = 3000 by norm_num]
    linarith

  have book_positive_count_witness (χ : DirichletCharacter ℂ 3)
      (hcount : |ZeroCount1623.bookCount χ 1000 - ZeroCount1623.bookMain 3 1000| ≤
        ZeroCount1623.bookError 3 1000) :
      ∃ ρ ∈ ZeroCount1623.stripZeros χ 1000, ZeroCount1623.mult χ ρ ≠ 0 := by
    classical
    have hpos : 0 < ZeroCount1623.bookCount χ 1000 := by
      linarith [(abs_le.mp hcount).1, book_mod_three_main_gt_error]
    unfold ZeroCount1623.bookCount at hpos
    obtain ⟨ρ, hρ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine ⟨ρ, (ZeroCount1623.stripZeros_finite χ 1000).mem_toFinset.mp (Finset.mem_filter.mp hρ).1, ?_⟩
    intro hm
    exact hne (by simp [hm])
  obtain ⟨χ, hχ⟩ := primitive_mod_three_exists
  obtain ⟨ρ, hρ, hm⟩ := book_positive_count_witness χ (hB 3 χ hχ (by norm_num))
  obtain ⟨hL, h0, h1, hh⟩ := hρ
  have hρ0 : ρ ≠ 0 := by
    intro he
    simp [he] at h0
  have hRect : ρ ∈ Complex.Rectangle ⟨-1 / 2, 1000⟩ ⟨2, -1000⟩ := by
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · exact Set.mem_uIcc.mpr (Or.inl
        ⟨by change -1 / 2 ≤ ρ.re; linarith, by change ρ.re ≤ 2; linarith⟩)
    · exact Set.mem_uIcc.mpr (Or.inr (abs_le.mp hh))
  have hMellin : gaussianMellin 0 ρ ≠ 0 := by
    intro h
    have hs := Gamma503.gaussian_mellin_regularized ρ h0
    rw [h, mul_zero] at hs
    have hp : (2 : ℂ) ^ (ρ / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    have hg : Complex.Gamma (ρ / 2 + 1) ≠ 0 := by
      refine Complex.Gamma_ne_zero ?_
      intro n hn
      have hre := congrArg Complex.re hn
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_ne_zero hp hg) hs.symm
  have hRes : residue (contourIntegrand χ 0 1) ρ ≠ 0 := by
    rw [Prep1121ContourRect.residue_at_zero_point χ hχ 0 (x := 1) le_rfl hL h0 h1]
    simpa only [SplitGaussian123.zeroTerm, nsmul_eq_mul, Complex.ofReal_one,
      Complex.one_cpow, mul_one] using
      mul_ne_zero (Nat.cast_ne_zero.mpr hm) hMellin
  have hRect' : ρ ∈ Complex.Rectangle ⟨-1 / 2, -(-1000)⟩ ⟨2, -1000⟩ := by
    simpa only [neg_neg] using hRect
  have hM := Prep1121ContourRect.integrand_meromorphicOn χ hχ (by decide) 0
    (x := 1) le_rfl (-1000) ρ hRect'
  have hPole : meromorphicOrderAt (contourIntegrand χ 0 1) ρ < 0 := by
    by_contra! h
    exact hRes (residue_eq_zero_of_not_pole_of_meromorphicAt hM h)
  have h := @H 3 _ χ hχ (by decide) 0 1 le_rfl (-1000) ρ hRect' hρ0 hPole
  exact (abs_nonneg _).not_gt (lt_of_le_of_lt h.2.2.2 (by norm_num))


end LeanLab.HelfgottMajor

#print axioms LeanLab.HelfgottMajor.poles_off_origin_false_of_book_zero_count
