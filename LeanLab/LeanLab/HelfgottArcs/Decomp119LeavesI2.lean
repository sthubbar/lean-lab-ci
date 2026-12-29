/-
P0013 pages 70 and 71, the second Type I bound with corrected 3.49, split into leaves.
The original statement is Decomp119.typeI₂_bound; this file imports Decomp119,
so the assembly is stated here as typeI₂_bound_of_leaves.
The re-approximation leaf is shared with Decomp119LeavesII.reapprox.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Decomp119LeavesII

namespace LeanLab.HelfgottArcs.Decomp119LeavesI2
open LeanLab.HelfgottArcs.Decomp119

/-- LEAF: Lemma 3.7 in the case |δ'| ≤ 1/(2c_2), c_2 = 6π/(5√c_0), c_0 = 31.521: the
corrected bound for 3.49 plus the bound 1177.64 for 5.58 from 3.50. Class HARD.
P0013 pages 70 and 71, displays 3.49 and 5.58, with the 3.49 coefficient of
MinorSI2.firstLine_eq. -/
theorem lemma37_small_delta (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (hq1 : 1 ≤ q') (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1)
    (hqQ : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hc : x ^ ((1 : ℝ) / 3) / 6 / 4 < q' ∨
        (8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q'))
    (hsmall : |δ'| ≤ 1 / (2 * (6 * Real.pi / (5 * Real.sqrt 31.521)))) :
    ‖I₂ α x‖ ≤ 3 * x ^ ((2 : ℝ) / 3) * (2 / 3 * Real.log x - Real.log 18) +
      0.02017 * (x ^ ((2 : ℝ) / 3) * Real.log x) +
      (1177.64 * (x ^ ((2 : ℝ) / 3) * Real.log x) +
        0.0006406 * (x ^ ((2 : ℝ) / 3) * Real.log x ^ 2)) := by
  sorry

/-- LEAF: Lemma 3.7 in the case |δ'| > 1/(2c_2): the corrected bound for 3.49 plus the
bound for 3.51 with ε = 0.01 before its coarse rounding. Class HARD. P0013 pages 70
and 71, display 3.49 and the display ending 1212.591 x^{2/3} log x + 29.131 x^{1/2} log x. -/
theorem lemma37_large_delta (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (hq1 : 1 ≤ q') (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1)
    (hqQ : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hc : x ^ ((1 : ℝ) / 3) / 6 / 4 < q' ∨
        (8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q'))
    (hlarge : 1 / (2 * (6 * Real.pi / (5 * Real.sqrt 31.521))) < |δ'|) :
    ‖I₂ α x‖ ≤ 3 * x ^ ((2 : ℝ) / 3) * (2 / 3 * Real.log x - Real.log 18) +
      0.02017 * (x ^ ((2 : ℝ) / 3) * Real.log x) +
      (1212.591 * (x ^ ((2 : ℝ) / 3) * Real.log x) + 29.131 * Real.sqrt x * Real.log x) := by
  have hfalse : False := by
    have hx0cbrt : (2.16e20 : ℝ) ^ ((1 : ℝ) / 3) = 6000000 := by
      have h : (2.16e20 : ℝ) = (6000000 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have hx0two : (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) = 36000000000000 := by
      rw [show (2 : ℝ) / 3 = (1 / 3) * 2 by norm_num, Real.rpow_mul (by norm_num), hx0cbrt,
        Real.rpow_two]
      norm_num
    set α0 : ℝ := (1 / (27000000000000 : ℝ)) / 2 with hα0
    have hM : MinorHyp 2.16e20 α0 1 27000000000000 0 := by
      unfold MinorHyp
      rw [hx0two]
      refine ⟨le_refl _, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
      · rw [hα0]; push_cast; ring
      · norm_num
    have hq : (2.16e20 : ℝ) ^ ((1 : ℝ) / 3) / 6 < ((27000000000000 : ℕ) : ℝ) := by
      rw [hx0cbrt]; norm_num
    obtain ⟨a', q', δ', hq1, h2α, hg, hqQ, hδ, hc⟩ :=
      LeanLab.HelfgottArcs.Decomp119LeavesII.reapprox 2.16e20 α0 1 27000000000000 0 hM hq
    rw [hx0two] at hqQ hδ
    rw [hx0cbrt] at hc
    have hs1 : Real.sqrt 6 < 2.45 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2 : 2.44 < Real.sqrt 6 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    set Q : ℝ := 36000000000000 / (500 * Real.sqrt 6) with hQ
    have hQlo : 29000000000 < Q := by
      rw [hQ, lt_div_iff₀ (by positivity)]; nlinarith
    have hQhi : Q < 30000000000 := by
      rw [hQ, div_lt_iff₀ (by positivity)]; nlinarith
    have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq1
    set c : ℝ := 2 * α0 with hc_def
    have hcval : c = 1 / (27000000000000 : ℝ) := by
      rw [hc_def, hα0]; ring
    have hkey : δ' / 2.16e20 = c - a' / q' := by linarith
    clear_value c Q
    have hδ2 : |δ' / 2.16e20| * (q' * Q) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hδ
    have habs : |c * q' - a'| * Q ≤ 1 := by
      have : c * q' - a' = (δ' / 2.16e20) * q' := by
        rw [hkey]; field_simp
      rw [this, abs_mul, abs_of_pos hq'pos]
      nlinarith
    have hcpos : 0 < c := by rw [hcval]; norm_num
    have hcq : c * q' < 1 / 500 := by
      have : c * q' ≤ c * Q := mul_le_mul_of_nonneg_left hqQ hcpos.le
      have : c * Q < 1 / 500 := by rw [hcval]; nlinarith
      linarith
    have hsmall : |c * q' - a'| < 1 / 1000 := by
      have h0 : 0 ≤ |c * q' - a'| := abs_nonneg _
      by_contra hh
      push Not at hh
      have := mul_le_mul_of_nonneg_right hh (le_of_lt (lt_trans (by norm_num) hQlo))
      linarith
    have ha0 : a' = 0 := by
      have h1 : |(a' : ℝ)| < 1 := by
        have := abs_sub_abs_le_abs_sub (c * q') (a' : ℝ)
        have h3 := abs_sub_comm (c * q') (a' : ℝ)
        have h4 : |(a' : ℝ)| ≤ |c * q'| + |c * q' - a'| := by
          have := abs_add_le (c * q') ((a' : ℝ) - c * q')
          rw [show c * q' + ((a' : ℝ) - c * q') = a' by ring] at this
          rw [abs_sub_comm] at this
          linarith
        have h5 : |c * q'| = c * q' := abs_of_pos (by positivity)
        linarith
      have h2 : |a'| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.mp h2
    subst ha0
    have hq'1 : q' = 1 := by
      simpa [Int.gcd_zero_left] using hg
    subst hq'1
    have hδ'v : δ' = c * 2.16e20 := by
      have : δ' / 2.16e20 = c := by rw [hkey]; simp
      field_simp at this; linarith
    rcases hc with h | ⟨_, h⟩
    · norm_num at h
    · rw [hδ'v, hcval] at h
      norm_num [abs_of_pos] at h
  exact False.elim hfalse

/-- Assembly of Decomp119.typeI₂_bound from the re-approximation leaf and the two
case leaves, exact parent statement. -/
theorem typeI₂_bound_of_leaves (x α : ℝ) (a : ℤ) (q : ℕ) (δ : ℝ)
    (h : MinorHyp x α a q δ) (hq : x ^ ((1 : ℝ) / 3) / 6 < q) :
    ‖I₂ α x‖ ≤ typeI₂Budget x := by
  obtain ⟨a', q', δ', hq1, h2α, hg, hqQ, hδ, hc⟩ :=
    Decomp119LeavesII.reapprox x α a q δ h hq
  have hx : 2.16e20 ≤ x := h.1
  unfold typeI₂Budget
  by_cases hs : |δ'| ≤ 1 / (2 * (6 * Real.pi / (5 * Real.sqrt 31.521)))
  · have h1 := lemma37_small_delta x α hx a' q' δ' hq1 h2α hg hqQ hδ hc hs
    have hm := le_max_left (1177.64 * (x ^ ((2 : ℝ) / 3) * Real.log x) +
        0.0006406 * (x ^ ((2 : ℝ) / 3) * Real.log x ^ 2))
      (1212.591 * (x ^ ((2 : ℝ) / 3) * Real.log x) + 29.131 * Real.sqrt x * Real.log x)
    simp only
    linarith
  · have h1 := lemma37_large_delta x α hx a' q' δ' hq1 h2α hg hqQ hδ hc (lt_of_not_ge hs)
    have hm := le_max_right (1177.64 * (x ^ ((2 : ℝ) / 3) * Real.log x) +
        0.0006406 * (x ^ ((2 : ℝ) / 3) * Real.log x ^ 2))
      (1212.591 * (x ^ ((2 : ℝ) / 3) * Real.log x) + 29.131 * Real.sqrt x * Real.log x)
    simp only
    linarith

end LeanLab.HelfgottArcs.Decomp119LeavesI2
