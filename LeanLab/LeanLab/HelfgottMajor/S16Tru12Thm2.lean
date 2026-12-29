import Mathlib

/-!
# S16Tru12Thm2: the printed Theorem 2 of Trudgian 2012 does not reach the constant of Theorem 1

FABLE RESET BURST fable-20261129, session S16, step book-upper-p2.

Target: the LEAF `BookZeroS1127.tru12_S`, abs S of T at most 0.17 log T + 1.998, the first line
of book display 3.63, Helfgott, The ternary Goldbach problem, Part I, page 73, cited there as
Trudgian, An improved upper bound for the argument of the Riemann zeta function on the critical
line, Math. Comp. 81 2012, Theorem 1, display 1.5, journal page 1055. It sits under
`BookZeroSplit1122.zeta_362_363_first`, one of the five leaves of
`S11BookBUpper.book_zero_count_large_height_upper`.

The paper derives Theorem 1 in one line, journal page 1059: it follows at once from the first
row of the middle column of Table 1, along with the calculation of `a` from display 5.2. That is
Theorem 2, displays 5.1 to 5.3, journal page 1058, checked on the page image:
`|S(t)| ≤ a + b log t` for `t > t₀ > 3` with
`a = 1.85 log ζ(1 + η) + 0.71 log B - 0.58 + 1/t₀`,
`b = (2θ (1 + π/3 - √3) + (η + 1/2)(√3 - π/3)) / (2π log 2)`,
and `B = 2.53` for `θ = 1/4`, the middle column.

BLOCKED, with the obstruction PROVED here: with `θ = 1/4` and `B = 2.53`, every `η > 0` with
`b ≤ 0.17` has `η ≤ 0.3511`, `eta_le_of_b_le`, and then, since `ζ(1 + η) > 1/η`, the printed `a`
is above `2.006`, `printed_a_gt`, whatever `t₀` is. So no choice of the parameters in the printed
Theorem 2 gives `0.17 log t + 1.998`; the faithful split of `tru12_S` into Theorem 2 plus the
calculation of `a` does not close. The inequality `ζ(1 + η) ≥ 1/η`, the classical integral
comparison, is PROVED here as `inv_le_zeta_real`, so `printed_theorem2_misses_theorem1_zeta`
has no hypothesis on zeta.

mpmath, 20 digits: `b = 0.17` at `η = 0.350994`, where `ζ(1 + η) = 3.4505` and the printed
`a` is `2.3707`, against the `1.998` of Theorem 1; the best value of `a + b log t₀` at
`t₀ = 10^10` over all `η` is `6.267` against the `5.912` of Table 1. With the coefficient `1.55`
in place of the printed `1.85` the whole middle column of Table 1 is reproduced: `b` in all
eight rows and `a = 1.9991` in the first. See the QUESTION in
notes/fable-20261129/HelfgottMajor-S16-book-upper-p2.md. No LEAF is added, so no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16Tru12Thm2
open Filter Topology

/-- `exp x ≤ 1/(1 - x)` for `x < 1`. No input. -/
theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos x
  rw [le_div_iff₀ (by linarith)]
  calc Real.exp x * (1 - x) ≤ Real.exp x * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- Trudgian 2012 display 5.3, journal page 1058, with `θ = 1/4`: the coefficient `b` of `log t`
is at most `0.17` only if `η ≤ 0.3511`. -/
theorem eta_le_of_b_le {η : ℝ}
    (hb : (2 * (1 / 4) * (1 + Real.pi / 3 - Real.sqrt 3) +
        (η + 1 / 2) * (Real.sqrt 3 - Real.pi / 3)) / (2 * Real.pi * Real.log 2) ≤ 0.17) :
    η ≤ 0.3511 := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hs1 : (1.7320508 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < 2 * Real.pi * Real.log 2 := by positivity
  rw [div_le_iff₀ hden] at hb
  have hpl : Real.pi * Real.log 2 ≤ 3.141593 * 0.6931471808 :=
    mul_le_mul hpi2.le hl2.le (by linarith) (by norm_num)
  by_contra hcon
  push_neg at hcon
  have hprod : 0 ≤ (η - 0.3511) * (Real.sqrt 3 - Real.pi / 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Trudgian 2012 display 5.2, journal page 1058, with `B = 2.53`: for `0 < η ≤ 0.3511` and any
`Z ≥ 1/η`, in particular `Z = ζ(1 + η)`, the printed `a` without its term `1/t₀` exceeds
`2.006`. -/
theorem printed_a_gt {η Z : ℝ} (hη : 0 < η) (hη' : η ≤ 0.3511) (hZ : 1 / η ≤ Z) :
    2.006 < 1.85 * Real.log Z + 0.71 * Real.log 2.53 - 0.58 := by
  have he := Real.exp_one_lt_d9
  have hinv : (2.8481 : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    nlinarith
  have hZpos : 0 < Z := by linarith
  have h1 : (1.045 : ℝ) ≤ Real.log Z := by
    rw [Real.le_log_iff_exp_le hZpos]
    have hsplit : Real.exp 1.045 = Real.exp 1 * Real.exp 0.045 := by
      rw [← Real.exp_add]
      norm_num
    have hsmall := exp_le_inv_one_sub (x := 0.045) (by norm_num)
    have hsmall' : Real.exp 0.045 ≤ 1.04713 := hsmall.trans (by norm_num)
    have hp := Real.exp_pos 0.045
    have hmul := mul_le_mul he.le hsmall' hp.le (by norm_num : (0 : ℝ) ≤ 2.7182818286)
    rw [hsplit]
    refine hmul.trans (le_trans ?_ (hinv.trans hZ))
    norm_num
  have h2 : (0.92 : ℝ) ≤ Real.log 2.53 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsplit : Real.exp 0.92 = Real.exp 1 * Real.exp (-0.08) := by
      rw [← Real.exp_add]
      norm_num
    have hsmall := exp_le_inv_one_sub (x := -0.08) (by norm_num)
    have hsmall' : Real.exp (-0.08) ≤ 0.926 := hsmall.trans (by norm_num)
    have hp := Real.exp_pos (-0.08)
    have hmul := mul_le_mul he.le hsmall' hp.le (by norm_num : (0 : ℝ) ≤ 2.7182818286)
    rw [hsplit]
    refine hmul.trans ?_
    norm_num
  linarith

/-- The classical integral comparison `ζ(1 + η) ≥ 1/η` for real `η > 0`: the sum of `n^(-s)`
is at least the integral of `x^(-s)` over `x ≥ 1`. Used for `ζ(1 + η)` in display 5.2. -/
theorem inv_le_zeta_real {η : ℝ} (hη : 0 < η) :
    1 / η ≤ (riemannZeta (((1 + η : ℝ)) : ℂ)).re := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + η := ⟨_, rfl⟩
  rw [← hs]
  have hs1 : 1 < s := by linarith
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) := by
    have h := (Real.summable_one_div_nat_rpow (p := s)).mpr hs1
    have h2 := (summable_nat_add_iff 1).mpr h
    simpa using h2
  have hz : riemannZeta ((s : ℝ) : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs1), Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hz, Complex.ofReal_re]
  have hpart : ∀ N : ℕ, (1 - ((1 : ℝ) + N) ^ (1 - s)) / (s - 1) ≤
      ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
    intro N
    have hanti : AntitoneOn (fun x : ℝ => 1 / x ^ s) (Set.Icc (1 : ℝ) (1 + N)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := by linarith [hx.1]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 s)
        (Real.rpow_le_rpow hx0.le hxy (by linarith))
    have h := hanti.integral_le_sum
    have hint : (∫ x in (1 : ℝ)..1 + N, 1 / x ^ s) = (1 - ((1 : ℝ) + N) ^ (1 - s)) / (s - 1) := by
      have hc : (∫ x in (1 : ℝ)..1 + N, 1 / x ^ s) = ∫ x in (1 : ℝ)..1 + N, x ^ (-s) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        have hle : (1 : ℝ) ≤ 1 + N := by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith
        rw [Set.uIcc_of_le hle] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        simp only [one_div]
        rw [Real.rpow_neg hx0.le]
      have hle : (1 : ℝ) ≤ 1 + N := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      rw [hc, integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le hle]
        intro h0
        linarith [h0.1]⟩)]
      rw [Real.one_rpow]
      have h1 : -s + 1 = 1 - s := by ring
      rw [h1]
      have hne : (1 : ℝ) - s ≠ 0 := by linarith
      have hne' : s - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hint] at h
    refine h.trans ?_
    have hle := hsum.sum_le_tsum (Finset.range N) (fun i _ => by positivity)
    refine le_trans (le_of_eq ?_) hle
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm (1 : ℝ) (i : ℝ)]
  have hlim : Tendsto (fun N : ℕ => (1 - ((1 : ℝ) + N) ^ (1 - s)) / (s - 1)) atTop
      (𝓝 ((1 - 0) / (s - 1))) := by
    have hneg : Tendsto (fun x : ℝ => x ^ (-(s - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hN : Tendsto (fun N : ℕ => (1 : ℝ) + N) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop
    have hcomp := hneg.comp hN
    have hcomp' : Tendsto (fun N : ℕ => ((1 : ℝ) + N) ^ (1 - s)) atTop (𝓝 0) := by
      refine hcomp.congr fun N => ?_
      simp only [Function.comp]
      congr 1
      ring
    exact (tendsto_const_nhds.sub hcomp').div_const _
  have hfin := le_of_tendsto' hlim hpart
  have he : 1 / η = (1 - 0) / (s - 1) := by
    rw [hs]
    ring_nf
  rw [he]
  exact hfin

/-- The obstruction: in the printed Theorem 2 of Trudgian 2012 with `θ = 1/4`, `B = 2.53`,
displays 5.1 to 5.3, any `η > 0` and `t₀ > 0` with `b ≤ 0.17` give a constant `a` above
the `1.998` of Theorem 1, display 1.5. Numerically `a` is above `2.006`; that is not proved here. Here `Z` stands for `ζ(1 + η)`, of which only
`ζ(1 + η) ≥ 1/η` is used. -/
theorem printed_theorem2_misses_theorem1 {η t₀ Z : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀)
    (hZ : 1 / η ≤ Z)
    (hb : (2 * (1 / 4) * (1 + Real.pi / 3 - Real.sqrt 3) +
        (η + 1 / 2) * (Real.sqrt 3 - Real.pi / 3)) / (2 * Real.pi * Real.log 2) ≤ 0.17) :
    1.998 < 1.85 * Real.log Z + 0.71 * Real.log 2.53 - 0.58 + 1 / t₀ := by
  have h := printed_a_gt hη (eta_le_of_b_le hb) hZ
  have ht : 0 < 1 / t₀ := by positivity
  linarith

/-- The obstruction with `ζ(1 + η)` itself, no hypothesis left: in the printed Theorem 2 of
Trudgian 2012 with `θ = 1/4`, `B = 2.53`, displays 5.1 to 5.3, any `η > 0` and `t₀ > 0` with
`b ≤ 0.17` give `a > 1.998`, the constant of Theorem 1, display 1.5. -/
theorem printed_theorem2_misses_theorem1_zeta {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀)
    (hb : (2 * (1 / 4) * (1 + Real.pi / 3 - Real.sqrt 3) +
        (η + 1 / 2) * (Real.sqrt 3 - Real.pi / 3)) / (2 * Real.pi * Real.log 2) ≤ 0.17) :
    1.998 < 1.85 * Real.log (riemannZeta (((1 + η : ℝ)) : ℂ)).re + 0.71 * Real.log 2.53 - 0.58 +
      1 / t₀ :=
  printed_theorem2_misses_theorem1 hη ht₀ (inv_le_zeta_real hη) hb

end LeanLab.HelfgottMajor.S16Tru12Thm2

#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.exp_le_inv_one_sub
#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.eta_le_of_b_le
#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.printed_a_gt
#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.printed_theorem2_misses_theorem1
#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.inv_le_zeta_real
#print axioms LeanLab.HelfgottMajor.S16Tru12Thm2.printed_theorem2_misses_theorem1_zeta
