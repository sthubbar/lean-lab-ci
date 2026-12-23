/-
Schoenfeld 1976, Math. Comp. 30, pp. 337-360, Corollary 1, display (6.18):
under RH, `|π x - li x| < √x log x / (8π)` for `x ≥ 2657`.

This file splits Schoenfeld's proof of (6.18) on pp. 339-340 into its own steps.
Each cited step is a `LEAF` with a class tag; the glue between them is proved.

* (6.1), θ half, and (6.3) of Theorem 10, the RH bounds for θ: split by S70 into the
  leaves of `SchoenfeldThm10S70`, see that file.
* (6.19a), which is [10, (4.17)], the partial summation identity for π via θ: MEDIUM leaf.
* [10, (7.6)], the partial integration identity for li: PROVED here from `liPV_eq`.
* (6.19b) with ξ = 10⁸, `ξ' ≅ 88.26`: MEDIUM numerical leaf, stated as `|ξ'| < 89`.
* The Brent range `5·10⁷ ≤ x ≤ 49·10⁸`, bound 4613.5: HARD numerical leaf.
* The Appel-Rosser table (6.20) on `[3169, 5·10⁷]` and its 2.444 variant on
  `[2659, 3169)`: MEDIUM numerical leaves.
* The direct calculation on `[2657, 2659)`: MEDIUM numerical leaf.

Proved glue: the combination of (6.19a) and [10, (7.6)] into the display after (6.19b),
the integral estimate of that display with `ξ = 10⁸`, the passage from each numerical
range to (6.18), and the assembly `cor1_6_18` of the statement `PaperInputs148.Lemma1J`.

Schoenfeld's `π` is the prime count up to and including `x`, which is `primeCount`;
his `li` is the principal value integral of [10], which is `liPV`. Schoenfeld's
inequality is strict; `Lemma1J` asks for `≤`, which is weaker.

AI wrote this Lean code, Claude, ROUTE BURST S63 burst-20261122, unit lemma1_schoenfeld.
Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV
import LeanLab.BS2022GRH.BrentRangeS63
import LeanLab.BS2022GRH.SchoenfeldXiS70
import LeanLab.BS2022GRH.SchoenfeldFiniteS70
import LeanLab.BS2022GRH.SchoenfeldThm10S70
import LeanLab.BS2022GRH.SchoenfeldWireS76
import LeanLab.BS2022GRH.SchoenfeldWireS114

import LeanLab.Common.U1391Popc

namespace LeanLab.BS2022GRH.SchoenfeldCor1S63
open Real MeasureTheory intervalIntegral Set
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section

/-! ### Cited leaves -/

/-- Schoenfeld 1976 Theorem 10, display (6.1), the θ half. Was a HARD leaf; S70 split it
into the cited leaves of `SchoenfeldThm10S70`, glue proved there.
Under RH, `|θ x - x| < (1/(8π)) √x (log x - 2) log x` for `x ≥ 23·10⁸`.
Its proof is the RH explicit formula with Lemmas 8 and 9 of Rosser-Schoenfeld,
displays (6.6) to (6.14). -/
theorem thm10_61 : RiemannHypothesis → ∀ x : ℝ, 23 * 10 ^ 8 ≤ x →
    |Chebyshev.theta x - x| < √x * (log x - 2) * log x / (8 * π) :=
  SchoenfeldThm10S70.thm10_61_S70

/-- Schoenfeld 1976 Theorem 10, display (6.3). Was a HARD leaf; S70 split it
into the cited leaves of `SchoenfeldThm10S70`, glue proved there.
Under RH, `|θ x - x| < (1/(8π)) √x log² x` for `x ≥ 599`. Its proof is the RH explicit
formula for `x ≥ e¹⁶`, displays (6.6) to (6.14), and [10, Theorems 18, 19] with the
Rosser-Walker tables for `599 ≤ x < e¹⁶`, displays (6.15) and (6.16). -/
theorem thm10_63 : RiemannHypothesis → ∀ x : ℝ, 599 ≤ x →
    |Chebyshev.theta x - x| < √x * log x ^ 2 / (8 * π) :=
  SchoenfeldWireS76.thm10_63_S76

/-- `primeCount x` is Mathlib's `π ⌊x⌋₊`. -/
lemma primeCount_eq (x : ℝ) : primeCount x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  unfold primeCount
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- The kernel `θ t / (t log² t)` is interval integrable on any interval in `(1, ∞)`. -/
lemma kern_ii {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t => Chebyshev.theta t / (t * log t ^ 2)) volume a b := by
  have h1 : IntervalIntegrable Chebyshev.theta volume a b :=
    Chebyshev.theta_mono.intervalIntegrable
  have hpos : ∀ t ∈ uIcc a b, 1 < t := by
    intro t ht
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht; linarith [ht.1]
    · rw [uIcc_of_ge h] at ht; linarith [ht.1]
  have h2 : ContinuousOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (uIcc a b) := by
    refine ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_log.mono ?_).pow 2)) ?_
    · intro t ht; have := hpos t ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · intro t ht
      have := hpos t ht
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (log_pos this).ne')
  simpa [div_eq_mul_inv] using h1.mul_continuousOn h2

/-- Mathlib's Abel summation for `π` via `θ`, extended from `x ≥ 2` to `x > 1`. -/
lemma pc_formula {x : ℝ} (hx : 1 < x) :
    primeCount x = Chebyshev.theta x / log x
      + ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2) := by
  rcases le_or_gt 2 x with h2 | h2
  · rw [primeCount_eq]; exact Chebyshev.primeCounting_eq_theta_div_log_add_integral h2
  · have hfl : ⌊x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; constructor <;> push_cast <;> linarith
    have hpc : primeCount x = 0 := by
      rw [primeCount_eq, hfl]; simp
    have hth : Chebyshev.theta x = 0 := Chebyshev.theta_eq_zero_of_lt_two h2
    have hI : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2)) = 0 := by
      rw [integral_symm, integral_of_le h2.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_zero_of_forall_eq_zero]
      · simp
      · intro t ht
        rw [Chebyshev.theta_eq_zero_of_lt_two ht.2, zero_div]
    rw [hpc, hth, hI]; simp

/-- LEAF: Schoenfeld 1976 display (6.19a), cited as Rosser-Schoenfeld 1962 (4.17). MEDIUM.
Partial summation: for `x ≥ ξ > 1`,
`π x - π ξ = θ x / log x - θ ξ / log ξ + ∫_ξ^x θ y / (y log² y) dy`. -/
theorem display_6_19a : ∀ ξ x : ℝ, 1 < ξ → ξ ≤ x →
    primeCount x - primeCount ξ = Chebyshev.theta x / log x - Chebyshev.theta ξ / log ξ
      + ∫ y in ξ..x, Chebyshev.theta y / (y * log y ^ 2) := by
  intro ξ x hξ hx
  have hx1 : 1 < x := lt_of_lt_of_le hξ hx
  rw [pc_formula hx1, pc_formula hξ, ← integral_interval_sub_left
    (kern_ii (a := 2) (by norm_num) hx1) (kern_ii (a := 2) (by norm_num) hξ)]
  ring

/-- `li x - li ξ = ∫_ξ^x dt / log t` for `x ≥ ξ > 1`, from `liPV_eq`. -/
lemma liPV_sub_eq (ξ x : ℝ) (hξ : 1 < ξ) (hx : ξ ≤ x) :
    liPV x - liPV ξ = ∫ t in ξ..x, 1 / log t := by
  have hn : (1 : ℝ) ∉ uIcc ξ x := by
    intro h; rw [uIcc_of_le hx] at h; linarith [h.1]
  rw [liPV_eq (lt_of_lt_of_le hξ hx), liPV_eq hξ]
  have hf : (fun t : ℝ => 1 / log t) = fun t => gli t + 1 / (t - 1) := funext inv_log_eq
  have hs : (∫ t in (0 : ℝ)..x, gli t) - (∫ t in (0 : ℝ)..ξ, gli t) = ∫ t in ξ..x, gli t :=
    integral_interval_sub_left (gli_ii (le_refl 0) (by linarith))
      (gli_ii (le_refl 0) (by linarith))
  rw [hf, integral_add (gli_ii (by linarith) (by linarith)) (inv_sub_one_ii hn),
    integral_inv_sub_one hn, log_div (by linarith) (by linarith)]
  linarith

/-- Integration by parts, `∫_ξ^x dt / log t = x/log x - ξ/log ξ + ∫_ξ^x dt / log² t`. -/
lemma parts (ξ x : ℝ) (hξ : 1 < ξ) (hx : ξ ≤ x) :
    (∫ t in ξ..x, 1 / log t) = x / log x - ξ / log ξ + ∫ y in ξ..x, 1 / log y ^ 2 := by
  have hsub : ∀ t ∈ uIcc ξ x, 1 < t := by
    intro t ht; rw [uIcc_of_le hx] at ht; linarith [ht.1]
  have key : ∀ t ∈ uIcc ξ x,
      HasDerivAt (fun t => t / log t) (1 / log t - 1 / log t ^ 2) t := by
    intro t ht
    have h1 := hsub t ht
    have ht0 : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (log_pos h1).ne'
    have h := (hasDerivAt_id' t).div (hasDerivAt_log ht0) hl
    convert h using 1
    field_simp
  have hc1 : ContinuousOn (fun t : ℝ => 1 / log t) (uIcc ξ x) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_log.mono ?_) ?_
    · intro t ht; have := hsub t ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · intro t ht; exact (log_pos (hsub t ht)).ne'
  have hc2 : ContinuousOn (fun t : ℝ => 1 / log t ^ 2) (uIcc ξ x) := by
    refine ContinuousOn.div continuousOn_const ((continuousOn_log.mono ?_).pow 2) ?_
    · intro t ht; have := hsub t ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · intro t ht; exact pow_ne_zero 2 (log_pos (hsub t ht)).ne'
  have hI := integral_eq_sub_of_hasDerivAt key ((hc1.sub hc2).intervalIntegrable)
  rw [integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hI
  linarith

/-- Rosser-Schoenfeld 1962 (7.6), used by Schoenfeld 1976 right after (6.19b). PROVED here
from the lab's `liPV_eq`. Partial integration of the logarithmic integral: for `x ≥ ξ > 1`,
`li x - li ξ = x / log x - ξ / log ξ + ∫_ξ^x dy / log² y`. -/
theorem rs62_7_6 : ∀ ξ x : ℝ, 1 < ξ → ξ ≤ x →
    liPV x - liPV ξ = x / log x - ξ / log ξ + ∫ y in ξ..x, 1 / log y ^ 2 := by
  intro ξ x hξ hx
  rw [liPV_sub_eq ξ x hξ hx, parts ξ x hξ hx]

/-- The quantity `ξ'` of Schoenfeld 1976 display (6.19b),
`ξ' = {li ξ - π ξ} - {ξ - θ ξ} / log ξ`. -/
def xiPrime (ξ : ℝ) : ℝ :=
  (liPV ξ - primeCount ξ) - (ξ - Chebyshev.theta ξ) / log ξ

/-- Schoenfeld 1976 p. 340 line 1, "Taking ξ = 10⁸, we obtain ξ' ≅ 88.26", stated with the
rounded margin `|ξ'| < 89`, which is all the proof uses. Was a LEAF; S70 split it into the
three values `π 10⁸`, `θ 10⁸`, `li 10⁸`, LEAFs in SchoenfeldXiS70, with the rest proved there. -/
theorem xiPrime_1e8 : |xiPrime (10 ^ 8)| < 89 := by
  unfold xiPrime
  exact SchoenfeldXiS70.xiPrime_1e8_of_values

/-- LEAF: Schoenfeld 1976 p. 340, the Brent [3], [4] range. HARD.
From Brent's Table 1, `[li p + 1/2] - π p ≤ 4612` for primes `p ≤ 50·10⁸`, and the
display `|π x - li x| ≤ [li p + 1/2] - {π p - 1} + 1/2 ≤ 4613.5` for
`5·10⁷ ≤ x ≤ 49·10⁸` with `p` the least prime above `x`. -/
theorem brent_range : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    |primeCount x - liPV x| ≤ 4613.5 := by
  exact LeanLab.BS2022GRH.BrentRangeS63.brent_range_glue

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option synthInstance.maxSize 4096

/-! ### Private helpers for `display_6_20` (tag `_q8w3`) -/

private lemma primeCount_natCast_q8w3 (n : ℕ) :
    primeCount (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  rw [primeCount_eq, Nat.floor_natCast]

private lemma primeCount_mono_nat_q8w3 {m n : ℕ} (h : m ≤ n) :
    primeCount (m : ℝ) ≤ primeCount (n : ℝ) := by
  rw [primeCount_natCast_q8w3, primeCount_natCast_q8w3]
  exact_mod_cast Nat.monotone_primeCounting h

private lemma primeCounting_add_q8w3 (a b : ℕ) :
    Nat.primeCounting (a + b) =
      Nat.primeCounting a + Nat.count (fun k => (a + 1 + k).Prime) b := by
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [show a + b + 1 = (a + 1) + b by ring, Nat.count_add]

private lemma exp_two_le_2657_q8w3 : Real.exp 2 ≤ 2657 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private lemma flog_eq_log2_q8w3 (x : ℕ) (hx : x ≤ 100000000) :
    (if x ≤ 1 then 0 else if x ≤ 3 then 1 else if x ≤ 7 then 2 else if x ≤ 15 then 3 else if x ≤ 31 then 4 else if x ≤ 63 then 5 else if x ≤ 127 then 6 else if x ≤ 255 then 7 else if x ≤ 511 then 8 else if x ≤ 1023 then 9 else if x ≤ 2047 then 10 else if x ≤ 4095 then 11 else if x ≤ 8191 then 12 else if x ≤ 16383 then 13 else if x ≤ 32767 then 14 else if x ≤ 65535 then 15 else if x ≤ 131071 then 16 else if x ≤ 262143 then 17 else if x ≤ 524287 then 18 else if x ≤ 1048575 then 19 else if x ≤ 2097151 then 20 else if x ≤ 4194303 then 21 else if x ≤ 8388607 then 22 else if x ≤ 16777215 then 23 else if x ≤ 33554431 then 24 else if x ≤ 67108863 then 25 else if x ≤ 134217727 then 26 else 27) = Nat.log2 x := by
  by_cases h0 : x ≤ 1
  · rw [if_pos h0]
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl <;> decide
  · rw [if_neg h0]
    by_cases h1 : x ≤ 3
    · rw [if_pos h1]
      have hlog : Nat.log2 x = 1 := by
        rw [Nat.log2_eq_iff (by omega)]
        constructor <;> norm_num <;> omega
      exact hlog.symm
    · rw [if_neg h1]
      by_cases h2 : x ≤ 7
      · rw [if_pos h2]
        have hlog : Nat.log2 x = 2 := by
          rw [Nat.log2_eq_iff (by omega)]
          constructor <;> norm_num <;> omega
        exact hlog.symm
      · rw [if_neg h2]
        by_cases h3 : x ≤ 15
        · rw [if_pos h3]
          have hlog : Nat.log2 x = 3 := by
            rw [Nat.log2_eq_iff (by omega)]
            constructor <;> norm_num <;> omega
          exact hlog.symm
        · rw [if_neg h3]
          by_cases h4 : x ≤ 31
          · rw [if_pos h4]
            have hlog : Nat.log2 x = 4 := by
              rw [Nat.log2_eq_iff (by omega)]
              constructor <;> norm_num <;> omega
            exact hlog.symm
          · rw [if_neg h4]
            by_cases h5 : x ≤ 63
            · rw [if_pos h5]
              have hlog : Nat.log2 x = 5 := by
                rw [Nat.log2_eq_iff (by omega)]
                constructor <;> norm_num <;> omega
              exact hlog.symm
            · rw [if_neg h5]
              by_cases h6 : x ≤ 127
              · rw [if_pos h6]
                have hlog : Nat.log2 x = 6 := by
                  rw [Nat.log2_eq_iff (by omega)]
                  constructor <;> norm_num <;> omega
                exact hlog.symm
              · rw [if_neg h6]
                by_cases h7 : x ≤ 255
                · rw [if_pos h7]
                  have hlog : Nat.log2 x = 7 := by
                    rw [Nat.log2_eq_iff (by omega)]
                    constructor <;> norm_num <;> omega
                  exact hlog.symm
                · rw [if_neg h7]
                  by_cases h8 : x ≤ 511
                  · rw [if_pos h8]
                    have hlog : Nat.log2 x = 8 := by
                      rw [Nat.log2_eq_iff (by omega)]
                      constructor <;> norm_num <;> omega
                    exact hlog.symm
                  · rw [if_neg h8]
                    by_cases h9 : x ≤ 1023
                    · rw [if_pos h9]
                      have hlog : Nat.log2 x = 9 := by
                        rw [Nat.log2_eq_iff (by omega)]
                        constructor <;> norm_num <;> omega
                      exact hlog.symm
                    · rw [if_neg h9]
                      by_cases h10 : x ≤ 2047
                      · rw [if_pos h10]
                        have hlog : Nat.log2 x = 10 := by
                          rw [Nat.log2_eq_iff (by omega)]
                          constructor <;> norm_num <;> omega
                        exact hlog.symm
                      · rw [if_neg h10]
                        by_cases h11 : x ≤ 4095
                        · rw [if_pos h11]
                          have hlog : Nat.log2 x = 11 := by
                            rw [Nat.log2_eq_iff (by omega)]
                            constructor <;> norm_num <;> omega
                          exact hlog.symm
                        · rw [if_neg h11]
                          by_cases h12 : x ≤ 8191
                          · rw [if_pos h12]
                            have hlog : Nat.log2 x = 12 := by
                              rw [Nat.log2_eq_iff (by omega)]
                              constructor <;> norm_num <;> omega
                            exact hlog.symm
                          · rw [if_neg h12]
                            by_cases h13 : x ≤ 16383
                            · rw [if_pos h13]
                              have hlog : Nat.log2 x = 13 := by
                                rw [Nat.log2_eq_iff (by omega)]
                                constructor <;> norm_num <;> omega
                              exact hlog.symm
                            · rw [if_neg h13]
                              by_cases h14 : x ≤ 32767
                              · rw [if_pos h14]
                                have hlog : Nat.log2 x = 14 := by
                                  rw [Nat.log2_eq_iff (by omega)]
                                  constructor <;> norm_num <;> omega
                                exact hlog.symm
                              · rw [if_neg h14]
                                by_cases h15 : x ≤ 65535
                                · rw [if_pos h15]
                                  have hlog : Nat.log2 x = 15 := by
                                    rw [Nat.log2_eq_iff (by omega)]
                                    constructor <;> norm_num <;> omega
                                  exact hlog.symm
                                · rw [if_neg h15]
                                  by_cases h16 : x ≤ 131071
                                  · rw [if_pos h16]
                                    have hlog : Nat.log2 x = 16 := by
                                      rw [Nat.log2_eq_iff (by omega)]
                                      constructor <;> norm_num <;> omega
                                    exact hlog.symm
                                  · rw [if_neg h16]
                                    by_cases h17 : x ≤ 262143
                                    · rw [if_pos h17]
                                      have hlog : Nat.log2 x = 17 := by
                                        rw [Nat.log2_eq_iff (by omega)]
                                        constructor <;> norm_num <;> omega
                                      exact hlog.symm
                                    · rw [if_neg h17]
                                      by_cases h18 : x ≤ 524287
                                      · rw [if_pos h18]
                                        have hlog : Nat.log2 x = 18 := by
                                          rw [Nat.log2_eq_iff (by omega)]
                                          constructor <;> norm_num <;> omega
                                        exact hlog.symm
                                      · rw [if_neg h18]
                                        by_cases h19 : x ≤ 1048575
                                        · rw [if_pos h19]
                                          have hlog : Nat.log2 x = 19 := by
                                            rw [Nat.log2_eq_iff (by omega)]
                                            constructor <;> norm_num <;> omega
                                          exact hlog.symm
                                        · rw [if_neg h19]
                                          by_cases h20 : x ≤ 2097151
                                          · rw [if_pos h20]
                                            have hlog : Nat.log2 x = 20 := by
                                              rw [Nat.log2_eq_iff (by omega)]
                                              constructor <;> norm_num <;> omega
                                            exact hlog.symm
                                          · rw [if_neg h20]
                                            by_cases h21 : x ≤ 4194303
                                            · rw [if_pos h21]
                                              have hlog : Nat.log2 x = 21 := by
                                                rw [Nat.log2_eq_iff (by omega)]
                                                constructor <;> norm_num <;> omega
                                              exact hlog.symm
                                            · rw [if_neg h21]
                                              by_cases h22 : x ≤ 8388607
                                              · rw [if_pos h22]
                                                have hlog : Nat.log2 x = 22 := by
                                                  rw [Nat.log2_eq_iff (by omega)]
                                                  constructor <;> norm_num <;> omega
                                                exact hlog.symm
                                              · rw [if_neg h22]
                                                by_cases h23 : x ≤ 16777215
                                                · rw [if_pos h23]
                                                  have hlog : Nat.log2 x = 23 := by
                                                    rw [Nat.log2_eq_iff (by omega)]
                                                    constructor <;> norm_num <;> omega
                                                  exact hlog.symm
                                                · rw [if_neg h23]
                                                  by_cases h24 : x ≤ 33554431
                                                  · rw [if_pos h24]
                                                    have hlog : Nat.log2 x = 24 := by
                                                      rw [Nat.log2_eq_iff (by omega)]
                                                      constructor <;> norm_num <;> omega
                                                    exact hlog.symm
                                                  · rw [if_neg h24]
                                                    by_cases h25 : x ≤ 67108863
                                                    · rw [if_pos h25]
                                                      have hlog : Nat.log2 x = 25 := by
                                                        rw [Nat.log2_eq_iff (by omega)]
                                                        constructor <;> norm_num <;> omega
                                                      exact hlog.symm
                                                    · rw [if_neg h25]
                                                      by_cases h26 : x ≤ 134217727
                                                      · rw [if_pos h26]
                                                        have hlog : Nat.log2 x = 26 := by
                                                          rw [Nat.log2_eq_iff (by omega)]
                                                          constructor <;> norm_num <;> omega
                                                        exact hlog.symm
                                                      · rw [if_neg h26]
                                                        exfalso
                                                        omega

private lemma log_bounds_q8w3 (x : ℕ) (hx : 2 ≤ x) :
    (((Nat.log2 x * 693147180300 + ∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1)) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) : ℝ)
        / 1000000000000
      ≤ Real.log (x : ℝ)) ∧
    (Real.log (x : ℝ) ≤
      (((Nat.log2 x * 693147180800 + ∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1) +
          (2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1) - 1) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) + 1500000 : ℕ) : ℝ)
        / 1000000000000) := by
  set k := Nat.log2 x with hk
  set B := 2 ^ k with hB
  set p := x - B with hp
  set q := x + B with hq
  have hxne : x ≠ 0 := by omega
  have hBle : B ≤ x := by rw [hB, hk]; exact Nat.log2_self_le hxne
  have hxlt : x < 2 * B := by
    have h := Nat.lt_log2_self (n := x)
    rw [← hk] at h
    calc x < 2 ^ (k + 1) := h
      _ = 2 * 2 ^ k := by rw [pow_succ']
      _ = 2 * B := by rw [hB]
  have hBpos : 0 < B := by rw [hB]; positivity
  have hqpos : 0 < q := by rw [hq]; omega
  have hBrz : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hqRpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  set y : ℝ := (x : ℝ) / (B : ℝ) with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hBrz]
    simpa using (show ((B : ℝ)) ≤ (x : ℝ) by exact_mod_cast hBle)
  have hden : 0 < y + 1 := by linarith
  set z : ℝ := (y - 1) / (y + 1) with hz
  have hz0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) (by linarith)
  have hzlt : z < 1 := by rw [hz, div_lt_one hden]; linarith
  have hpR : (p : ℝ) = (x : ℝ) - (B : ℝ) := by rw [hp, Nat.cast_sub hBle]
  have hqR : (q : ℝ) = (x : ℝ) + (B : ℝ) := by rw [hq, Nat.cast_add]
  have hz_eq : z = (p : ℝ) / (q : ℝ) := by
    rw [hz, hy, hpR, hqR]
    field_simp [hBrz.ne', hqRpos.ne']
    all_goals ring
  have hlogratio : Real.log (1 + z) - Real.log (1 - z) = Real.log y := by
    have h1z : (0 : ℝ) < 1 - z := by linarith
    have h1pz : (0 : ℝ) < 1 + z := by linarith
    rw [← Real.log_div h1pz.ne' h1z.ne']
    congr 1
    rw [hz]
    field_simp [hden.ne']
    all_goals ring
  have hlogdiv : Real.log ((1 + z) / (1 - z)) = Real.log y := by
    have h1z : (0 : ℝ) < 1 - z := by linarith
    have h1pz : (0 : ℝ) < 1 + z := by linarith
    rw [Real.log_div h1pz.ne' h1z.ne']
    exact hlogratio
  have hlogx_eq : Real.log (x : ℝ) = (k : ℝ) * Real.log 2 + Real.log y := by
    have hypos : 0 < y := by linarith
    have hxmul : (x : ℝ) = (B : ℝ) * y := by rw [hy]; field_simp [hBrz.ne']; all_goals ring
    rw [hxmul, Real.log_mul hBrz.ne' hypos.ne']
    congr 1
    have hBcast : (B : ℝ) = (2 : ℝ) ^ k := by
      rw [hB]
      simpa using (Nat.cast_pow (α := ℝ) 2 k)
    rw [hBcast, Real.log_pow]
  have hSlo : (∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1))
      ≤ Real.log y := by
    have h := Real.sum_range_le_log_div hz0 hzlt 6
    rw [hlogdiv] at h
    calc (∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1))
        = 2 * (∑ j ∈ Finset.range 6, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ 2 * (1 / 2 * Real.log y) := by linarith
      _ = Real.log y := by ring
  have hSup : Real.log y ≤
      (∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1))
        + 2 * z ^ 13 / (1 - z ^ 2) := by
    have h := Real.log_div_le_sum_range_add hz0 hzlt 6
    rw [hlogdiv] at h
    have hS : (∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1))
        = 2 * (∑ j ∈ Finset.range 6, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    have hz3 : 2 * (6 : ℕ) + 1 = 13 := by norm_num
    rw [hz3] at h2
    have he1 : 2 * (1 / 2 * Real.log y) = Real.log y := by ring
    have he2 : 2 * ((∑ j ∈ Finset.range 6, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        z ^ 13 / (1 - z ^ 2)) =
        2 * (∑ j ∈ Finset.range 6, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
          2 * z ^ 13 / (1 - z ^ 2) := by
      rw [mul_add, mul_div_assoc]
    rw [he1, he2] at h2
    rw [hS]
    exact h2
  have hzle : z ≤ 1 / 3 := by
    rw [hz_eq, div_le_iff₀ hqRpos]
    have hxltR : (x : ℝ) < 2 * (B : ℝ) := by exact_mod_cast hxlt
    linarith
  have hrem : 2 * z ^ 13 / (1 - z ^ 2) ≤ 1500000 / 1000000000000 := by
    have hz2 : z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hzle 2
    have h1z2 : (1 : ℝ) - (1 / 3 : ℝ) ^ 2 ≤ 1 - z ^ 2 := by linarith
    have hdenpos : (0 : ℝ) < 1 - z ^ 2 := by
      have hpos : (0 : ℝ) < (1 : ℝ) - (1 / 3 : ℝ) ^ 2 := by norm_num
      linarith
    have hp13 : z ^ 13 ≤ (1 / 3 : ℝ) ^ 13 := pow_le_pow_left₀ hz0 hzle 13
    have h1 : 2 * z ^ 13 ≤ 2 * (1 / 3 : ℝ) ^ 13 := by linarith
    have hinv : 1 / (1 - z ^ 2) ≤ 1 / (1 - (1 / 3 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by norm_num) h1z2
    calc 2 * z ^ 13 / (1 - z ^ 2)
        = (2 * z ^ 13) * (1 / (1 - z ^ 2)) := by ring
      _ ≤ (2 * (1 / 3 : ℝ) ^ 13) * (1 / (1 - (1 / 3 : ℝ) ^ 2)) := by
          exact mul_le_mul h1 hinv (le_of_lt (one_div_pos.mpr hdenpos)) (by positivity)
      _ ≤ 1500000 / 1000000000000 := by norm_num
  constructor
  · -- lower bound on log x
    set an : ℕ → ℕ := fun j => 2 * 1000000000000 * p ^ (2 * j + 1) with han
    set bt : ℕ → ℕ := fun j => (2 * j + 1) * q ^ (2 * j + 1) with hbt
    have hbtpos : ∀ j : ℕ, 0 < bt j := by intro j; rw [hbt]; positivity
    have hterm : ∀ j ∈ Finset.range 6,
        (((an j / bt j : ℕ) : ℝ) / 1000000000000) ≤
          2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1) := by
      intro j _
      have hle : ((an j / bt j : ℕ) : ℝ) ≤ (an j : ℝ) / (bt j : ℝ) := Nat.cast_div_le
      have hle2 : ((an j / bt j : ℕ) : ℝ) / 1000000000000
          ≤ (an j : ℝ) / (bt j : ℝ) / 1000000000000 :=
        div_le_div_of_nonneg_right hle (by norm_num)
      have heq : (an j : ℝ) / (bt j : ℝ) / 1000000000000
          = 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1) := by
        simp only [hz_eq, han, hbt]
        have hqne : (q : ℝ) ≠ 0 := hqRpos.ne'
        have hqpowne : ((q : ℝ) ^ (2 * j + 1)) ≠ 0 := pow_ne_zero _ hqne
        have h2j : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hqne, hqpowne, h2j]
        rw [div_pow]
        field_simp [hqne, hqpowne]
        ring
      rwa [heq] at hle2
    have hsumcast :
        (((k * 693147180300 + ∑ j ∈ Finset.range 6, an j / bt j : ℕ) : ℝ)
          / 1000000000000)
        = (k : ℝ) * 693147180300 / 1000000000000
          + ∑ j ∈ Finset.range 6, (((an j / bt j : ℕ) : ℝ) / 1000000000000) := by
      push_cast
      rw [add_div, Finset.sum_div]
    have hkterm : (k : ℝ) * 693147180300 / 1000000000000 ≤ (k : ℝ) * Real.log 2 := by
      have hlog2 := Real.log_two_gt_d9
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hc : (693147180300 : ℝ) / 1000000000000 = 0.6931471803 := by norm_num
      have h := mul_le_mul_of_nonneg_left hlog2.le hk0
      calc (k : ℝ) * 693147180300 / 1000000000000
          = (k : ℝ) * ((693147180300 : ℝ) / 1000000000000) := by ring
        _ = (k : ℝ) * (0.6931471803 : ℝ) := by rw [hc]
        _ ≤ (k : ℝ) * Real.log 2 := h
    calc ((k : ℝ) * 693147180300 +
          ↑(∑ j ∈ Finset.range 6, (an j / bt j : ℕ))) / 1000000000000
        = (k : ℝ) * 693147180300 / 1000000000000
          + ∑ j ∈ Finset.range 6, (((an j / bt j : ℕ) : ℝ) / 1000000000000) := by
            push_cast
            rw [add_div, Finset.sum_div]
      _ ≤ (k : ℝ) * Real.log 2
          + ∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1) := by
            apply add_le_add hkterm (Finset.sum_le_sum hterm)
      _ ≤ (k : ℝ) * Real.log 2 + Real.log y := by linarith
      _ = Real.log (x : ℝ) := by rw [hlogx_eq]
  · -- upper bound on log x
    set an : ℕ → ℕ := fun j => 2 * 1000000000000 * p ^ (2 * j + 1) with han
    set bt : ℕ → ℕ := fun j => (2 * j + 1) * q ^ (2 * j + 1) with hbt
    set ct : ℕ → ℕ := fun j => (an j + bt j - 1) / bt j with hct
    have hbtpos : ∀ j : ℕ, 0 < bt j := by intro j; rw [hbt]; positivity
    have hterm : ∀ j ∈ Finset.range 6,
        2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1) ≤
          (((ct j : ℕ) : ℝ) / 1000000000000) := by
      intro j _
      have hb := hbtpos j
      have hdm := Nat.div_add_mod (an j + bt j - 1) (bt j)
      have hr := Nat.mod_lt (an j + bt j - 1) hb
      have hcast : (((ct j : ℕ) : ℝ)) * (bt j : ℝ) + (((an j + bt j - 1) % bt j : ℕ) : ℝ)
          = ((an j + bt j - 1 : ℕ) : ℝ) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) hdm
        push_cast at h
        simpa [hct, mul_comm] using h
      have hsub : ((an j + bt j - 1 : ℕ) : ℝ) = (an j : ℝ) + (bt j : ℝ) - 1 := by
        have h1 : 1 ≤ an j + bt j := by omega
        rw [Nat.cast_sub h1]
        push_cast; ring
      have hrR : (((an j + bt j - 1) % bt j : ℕ) : ℝ) < (bt j : ℝ) := by
        exact_mod_cast hr
      have hrleR : (((an j + bt j - 1) % bt j : ℕ) : ℝ) ≤ (bt j : ℝ) - 1 := by
        have h1 : ((an j + bt j - 1) % bt j : ℕ) ≤ bt j - 1 := by omega
        calc (((an j + bt j - 1) % bt j : ℕ) : ℝ) ≤ ((bt j - 1 : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ = (bt j : ℝ) - 1 := by
            have hb1 : 1 ≤ bt j := Nat.succ_le_of_lt hb
            rw [Nat.cast_sub hb1]; push_cast; ring
      have hkey : (an j : ℝ) ≤ (((ct j : ℕ) : ℝ)) * (bt j : ℝ) := by
        linarith
      have hdiv : (an j : ℝ) / (bt j : ℝ) ≤ ((ct j : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hb)]
        linarith
      have heq : 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1)
          = (an j : ℝ) / (bt j : ℝ) / 1000000000000 := by
        simp only [hz_eq, han, hbt]
        have hqne : (q : ℝ) ≠ 0 := hqRpos.ne'
        have hqpowne : ((q : ℝ) ^ (2 * j + 1)) ≠ 0 := pow_ne_zero _ hqne
        have h2j : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hqne, hqpowne, h2j]
        rw [div_pow]
        field_simp [hqne, hqpowne]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 1000000000000)
    have hsumcast :
        (((k * 693147180800 + (∑ j ∈ Finset.range 6, ct j) + 1500000 : ℕ) : ℝ)
          / 1000000000000)
        = (k : ℝ) * 693147180800 / 1000000000000
          + (∑ j ∈ Finset.range 6, (((ct j : ℕ) : ℝ) / 1000000000000))
          + 1500000 / 1000000000000 := by
      push_cast
      rw [add_div, add_div, Finset.sum_div]
    have hkterm : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 693147180800 / 1000000000000 := by
      have hlog2 := Real.log_two_lt_d9
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hc : (693147180800 : ℝ) / 1000000000000 = 0.6931471808 := by norm_num
      have h := mul_le_mul_of_nonneg_left hlog2.le hk0
      calc (k : ℝ) * Real.log 2
          ≤ (k : ℝ) * (0.6931471808 : ℝ) := h
        _ = (k : ℝ) * ((693147180800 : ℝ) / 1000000000000) := by
              rw [show (0.6931471808 : ℝ) = (693147180800 : ℝ) / 1000000000000 from hc.symm]
        _ = (k : ℝ) * 693147180800 / 1000000000000 := by ring
    calc Real.log (x : ℝ)
        = (k : ℝ) * Real.log 2 + Real.log y := hlogx_eq
      _ ≤ (k : ℝ) * Real.log 2
          + ((∑ j ∈ Finset.range 6, 2 / (2 * (j : ℝ) + 1) * z ^ (2 * j + 1))
              + 2 * z ^ 13 / (1 - z ^ 2)) := by linarith
      _ ≤ (k : ℝ) * 693147180800 / 1000000000000
          + (∑ j ∈ Finset.range 6, (((ct j : ℕ) : ℝ) / 1000000000000))
          + 1500000 / 1000000000000 := by
            have hsum := Finset.sum_le_sum hterm
            linarith
      _ = (((k * 693147180800 + (∑ j ∈ Finset.range 6, ct j) + 1500000 : ℕ) : ℝ)
            / 1000000000000) := hsumcast.symm

private lemma convex_inv_log_q8w3 :
    ConvexOn ℝ (Set.Ioi (1 : ℝ)) (fun t : ℝ => 1 / Real.log t) := by
  have hf : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Ioi (1 : ℝ)) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        have ht1 : (1 : ℝ) < t := ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht1])
    · intro t ht
      have ht1 : (1 : ℝ) < t := ht
      exact (Real.log_pos ht1).ne'
  have hderiv1 : ∀ t ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ => 1 / Real.log x)
        (-t⁻¹ / (Real.log t) ^ 2) (Set.Ioi 1) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : t ≠ 0 := by linarith
    have htn1 : t ≠ -1 := by linarith
    have hfun : (fun x : ℝ => 1 / Real.log x) = (fun x : ℝ => (Real.log x)⁻¹) := by
      funext x
      rw [one_div]
    rw [hfun]
    exact (Real.hasDerivAt_inv_log ht0 (by linarith) htn1).hasDerivWithinAt
  have hderiv2 : ∀ t ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ => -x⁻¹ / (Real.log x) ^ 2)
        ((Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) (Set.Ioi 1) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hA : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht0).neg
    have hB : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2)
        ((2 : ℕ) * (Real.log t) ^ (2 - 1) * t⁻¹) t := (Real.hasDerivAt_log ht0).pow 2
    have h := hA.div hB (pow_ne_zero 2 hlog)
    have hfun : (fun x : ℝ => -x⁻¹ / (Real.log x) ^ 2) =
        (fun x : ℝ => -x⁻¹) / (fun x : ℝ => (Real.log x) ^ 2) := by
      funext x
      simp only [Pi.div_apply]
    rw [hfun]
    refine (h.congr_deriv ?_).hasDerivWithinAt
    field_simp [ht0, hlog]
    all_goals ring
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (D := Set.Ioi (1 : ℝ)) (f := fun t : ℝ => 1 / Real.log t)
    (f' := fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2)
    (f'' := fun t : ℝ => (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3))
    (convex_Ioi 1) hf ?_ ?_ ?_
  · rw [interior_Ioi]; exact hderiv1
  · rw [interior_Ioi]; exact hderiv2
  · rw [interior_Ioi]
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have hden : 0 < t ^ 2 * (Real.log t) ^ 3 := by positivity
    exact div_nonneg (by linarith) hden.le

private lemma integral_inv_log_trapezoid_q8w3 {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    (∫ t in A..B, 1 / Real.log t) ≤ (B - A) * (1 / Real.log A + 1 / Real.log B) / 2 := by
  rcases eq_or_lt_of_le hAB with hEq | hABlt
  · rw [hEq]; simp
  have hconv := convex_inv_log_q8w3
  have hBsub : 0 < B - A := sub_pos.mpr hABlt
  have hA1 : (1 : ℝ) < A := by linarith
  have hB1 : (1 : ℝ) < B := by linarith
  set g : ℝ → ℝ := fun t => 1 / Real.log t with hg
  have hgcont : ContinuousOn g (Set.uIcc A B) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hAB] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    · intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have hgii : IntervalIntegrable g volume A B := hgcont.intervalIntegrable
  have hpt : ∀ t ∈ Set.Icc A B, g t ≤
      (1 - (t - A) / (B - A)) * g A + ((t - A) / (B - A)) * g B := by
    intro t ht
    have hlam0 : 0 ≤ (t - A) / (B - A) := div_nonneg (by linarith [ht.1]) hBsub.le
    have hlam1 : (t - A) / (B - A) ≤ 1 := by
      rw [div_le_one hBsub]; linarith [ht.2]
    have hcomb : (1 - (t - A) / (B - A)) * A + ((t - A) / (B - A)) * B = t := by
      field_simp [hBsub.ne']; all_goals ring
    have hconv' : ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioi (1 : ℝ) → y ∈ Set.Ioi (1 : ℝ) →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          (fun s : ℝ => 1 / Real.log s) (a • x + b • y) ≤
            a • (1 / Real.log x) + b • (1 / Real.log y) := by
      intro x y hx hy a b ha hb hab
      exact hconv.2 hx hy ha hb hab
    have ha0 : 0 ≤ 1 - (t - A) / (B - A) := by linarith
    have hsum1 : (1 - (t - A) / (B - A)) + ((t - A) / (B - A)) = 1 := by ring
    have hcv := hconv' hA1 hB1 ha0 hlam0 hsum1
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hcv
    have hcv' : g t ≤ (1 - (t - A) / (B - A)) * g A +
        ((t - A) / (B - A)) * g B := by
      conv_lhs => rw [← hcomb]
      simpa [hg] using hcv
    exact hcv'
  have haffcont : ContinuousOn
      (fun t : ℝ => (1 - (t - A) / (B - A)) * g A + ((t - A) / (B - A)) * g B)
      (Set.uIcc A B) := by
    have hfrac : ContinuousOn (fun t : ℝ => (t - A) / (B - A)) (Set.uIcc A B) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_const
        (fun t _ => hBsub.ne')
    apply ContinuousOn.add
    · apply ContinuousOn.mul
      · exact ContinuousOn.sub continuousOn_const hfrac
      · exact continuousOn_const
    · apply ContinuousOn.mul
      · exact hfrac
      · exact continuousOn_const
  have haffii : IntervalIntegrable
      (fun t : ℝ => (1 - (t - A) / (B - A)) * g A + ((t - A) / (B - A)) * g B)
      volume A B := haffcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hAB hgii haffii hpt
  have hanti : ∀ t ∈ Set.uIcc A B,
      HasDerivAt
        (fun t : ℝ => -((B - t) ^ 2) / (2 * (B - A)) * g A
          + ((t - A) ^ 2) / (2 * (B - A)) * g B)
        ((1 - (t - A) / (B - A)) * g A + ((t - A) / (B - A)) * g B) t := by
    intro t _
    have h1a : HasDerivAt (fun t : ℝ => B - t) (-1) t := by
      have h := HasDerivAt.const_sub B (hasDerivAt_id t)
      simpa using h
    have h1b : HasDerivAt (fun t : ℝ => (B - t) ^ 2) (2 * (B - t) * (-1)) t := by
      have h := h1a.pow 2
      convert h using 1
      simp
    have h1 : HasDerivAt (fun t : ℝ => -((B - t) ^ 2) / (2 * (B - A)))
        ((B - t) / (B - A)) t := by
      have h := h1b.neg.div_const (2 * (B - A))
      convert h using 1
      field_simp [hBsub.ne']; all_goals ring
    have h2a : HasDerivAt (fun t : ℝ => t - A) (1 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const A)
    have h2b : HasDerivAt (fun t : ℝ => (t - A) ^ 2) (2 * (t - A) * 1) t := by
      have h := h2a.pow 2
      convert h using 1
      simp
    have h2 : HasDerivAt (fun t : ℝ => (t - A) ^ 2 / (2 * (B - A)))
        ((t - A) / (B - A)) t := by
      have h := h2b.div_const (2 * (B - A))
      convert h using 1
      field_simp [hBsub.ne']; all_goals ring
    have hsum := (h1.mul_const (g A)).add (h2.mul_const (g B))
    refine hsum.congr_deriv ?_
    field_simp [hBsub.ne']
    all_goals ring_nf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti haffii
  have hval : (∫ t in A..B,
      (1 - (t - A) / (B - A)) * g A + ((t - A) / (B - A)) * g B)
      = (B - A) * (g A + g B) / 2 := by
    rw [hFTC]
    field_simp [hBsub.ne']
    all_goals ring
  rw [hval] at hmono
  simpa [hg] using hmono

private lemma liPV_diff_eq_integral_q8w3 {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    liPV B - liPV A = ∫ t in A..B, 1 / Real.log t := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume (2 : ℝ) A :=
    LeanLab.BS2022GRH.SchoenfeldLiS76.ii_inv_log (by norm_num) hA
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume A B :=
    LeanLab.BS2022GRH.SchoenfeldLiS76.ii_inv_log hA (le_trans hA hAB)
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [LeanLab.BS2022GRH.liPV_eq_add hA,
    LeanLab.BS2022GRH.liPV_eq_add (le_trans hA hAB)]
  linarith

private lemma liPV_diff_ge_log_endpoint_q8w3 {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    (B - A) / Real.log B ≤ liPV B - liPV A := by
  rw [liPV_diff_eq_integral_q8w3 hA hAB]
  have hB2 : 2 ≤ B := le_trans hA hAB
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 / Real.log B : ℝ)) volume A B :=
    intervalIntegrable_const
  have hii := LeanLab.BS2022GRH.SchoenfeldLiS76.ii_inv_log hA (le_trans hA hAB)
  have hmono := intervalIntegral.integral_mono_on hAB hconst hii (fun t ht => by
    have ht2 : (0 : ℝ) < t := by linarith [ht.1]
    have htB : t ≤ B := ht.2
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hle := Real.log_le_log ht2 htB
    exact one_div_le_one_div_of_le hlogpos hle)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [show (B - A) / Real.log B = (B - A) * (1 / Real.log B) by ring]
  exact hmono

private lemma liPV_diff_le_trapezoid_q8w3 {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    liPV B - liPV A ≤ (B - A) * (1 / Real.log A + 1 / Real.log B) / 2 := by
  rw [liPV_diff_eq_integral_q8w3 hA hAB]
  exact integral_inv_log_trapezoid_q8w3 hA hAB

private lemma upper_ratio_lt_q8w3 (A U cS lha : ℕ) (hA : 2 ≤ A)
    (hpos : cS < U) (hlha : 0 < lha)
    (hsq : ((U - cS) * lha) ^ 2 * 1000 ^ 2 <
      2523 ^ 2 * A * (1000000000000 * 1000000000000) ^ 2) :
    ((U - cS : ℕ) : ℝ) / 1000000000000 * ((lha : ℕ) : ℝ) / 1000000000000
      / Real.sqrt (A : ℝ) < 2.523 := by
  have hU : (0 : ℝ) < ((U - cS : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hpos)
  have hlaR : (0 : ℝ) < (lha : ℝ) := by exact_mod_cast hlha
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hsqR : ((((U - cS : ℕ) : ℝ) * (lha : ℝ) * 1000) ^ 2) <
      (2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ)) ^ 2 := by
    have h1 : (((U - cS : ℕ) : ℝ) * (lha : ℝ)) ^ 2 * (1000 : ℝ) ^ 2 <
        (2523 : ℝ) ^ 2 * (A : ℝ) * ((1000000000000 : ℝ) * 1000000000000) ^ 2 := by
      exact_mod_cast hsq
    have hsqrt : (Real.sqrt (A : ℝ)) ^ 2 = (A : ℝ) := Real.sq_sqrt hA0.le
    calc ((((U - cS : ℕ) : ℝ) * (lha : ℝ) * 1000) ^ 2)
        = (((U - cS : ℕ) : ℝ) * (lha : ℝ)) ^ 2 * (1000 : ℝ) ^ 2 := by ring
      _ < 2523 ^ 2 * (A : ℝ) * ((1000000000000 : ℝ) * 1000000000000) ^ 2 := h1
      _ = (2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ)) ^ 2 := by
            calc 2523 ^ 2 * (A : ℝ) * ((1000000000000 : ℝ) * 1000000000000) ^ 2
                = 2523 ^ 2 * (Real.sqrt (A : ℝ)) ^ 2 *
                    ((1000000000000 : ℝ) * 1000000000000) ^ 2 := by rw [hsqrt]
              _ = (2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ)) ^ 2 := by ring
  have hX : (((U - cS : ℕ) : ℝ) * (lha : ℝ) * 1000) <
      2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ) := by
    have ha : (0 : ℝ) ≤ ((U - cS : ℕ) : ℝ) * (lha : ℝ) * 1000 := by positivity
    have hb : (0 : ℝ) ≤ 2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ) := by positivity
    exact (pow_lt_pow_iff_left₀ ha hb (by norm_num : (2 : ℕ) ≠ 0)).mp hsqR
  have hgoal : ((U - cS : ℕ) : ℝ) * (lha : ℝ) /
      (1000000000000 * 1000000000000) < (2523 / 1000) * Real.sqrt (A : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    calc ((U - cS : ℕ) : ℝ) * (lha : ℝ)
        < (2523 * ((1000000000000 : ℝ) * 1000000000000) * Real.sqrt (A : ℝ)) / 1000 :=
          (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr hX
      _ = (2523 / 1000) * Real.sqrt (A : ℝ) *
            ((1000000000000 : ℝ) * 1000000000000) := by
            rw [div_eq_mul_inv]; ring
  have hD : (1000000000000 : ℝ) ≠ 0 := by norm_num
  have hsqrtne : Real.sqrt (A : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA0).ne'
  calc ((U - cS : ℕ) : ℝ) / 1000000000000 * ((lha : ℕ) : ℝ) / 1000000000000
        / Real.sqrt (A : ℝ)
      = (((U - cS : ℕ) : ℝ) * ((lha : ℕ) : ℝ) / (1000000000000 * 1000000000000))
          / Real.sqrt (A : ℝ) := by field_simp [hsqrtne]
    _ < ((2523 / 1000) * Real.sqrt (A : ℝ)) / Real.sqrt (A : ℝ) := by
          apply div_lt_div_of_pos_right hgoal (Real.sqrt_pos.mpr hA0)
    _ = 2.523 := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hA0).ne']
          norm_num

private lemma div_ceil_ge_q8w3 (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hr := Nat.mod_lt (a + b - 1) hb
  have hcast : ((a + b - 1 : ℕ) : ℝ) =
      (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) + (((a + b - 1) % b : ℕ) : ℝ) := by
    conv_lhs => rw [← hdm]
    push_cast
    ring
  have hsub : ((a + b - 1 : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - 1 := by
    have h1 : 1 ≤ a + b := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have hrR : (((a + b - 1) % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hr
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hkeyNat : a ≤ b * ((a + b - 1) / b) := by omega
  have hkey : (a : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by
    rw [mul_comm]
    exact_mod_cast hkeyNat
  rw [div_le_iff₀ hbR]
  exact hkey

private lemma loglo_pos_q8w3 (x : ℕ) (hx : 2 ≤ x) :
    0 < (Nat.log2 x * 693147180300 + ∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1)) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) := by
  have hk : 1 ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr (by simpa using hx)
  have hmul : 0 < Nat.log2 x * 693147180300 := Nat.mul_pos (by omega) (by norm_num)
  exact lt_of_lt_of_le hmul (Nat.le_add_right _ _)

private lemma loghi_pos_q8w3 (x : ℕ) (hx : 2 ≤ x) :
    0 < (Nat.log2 x * 693147180800 + (∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1) +
          (2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1) - 1) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) + 1500000 : ℕ) := by
  have hk : 1 ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr (by simpa using hx)
  have hmul : 0 < Nat.log2 x * 693147180800 := Nat.mul_pos (by omega) (by norm_num)
  have h1 : Nat.log2 x * 693147180800 ≤
      Nat.log2 x * 693147180800 + (∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1) +
          (2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1) - 1) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) :=
    Nat.le_add_right _ _
  have h2 : Nat.log2 x * 693147180800 + (∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1) +
          (2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1) - 1) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) ≤
      Nat.log2 x * 693147180800 + (∑ j ∈ Finset.range 6,
        ((2 * 1000000000000 * (x - 2 ^ Nat.log2 x) ^ (2 * j + 1) +
          (2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1) - 1) /
          ((2 * j + 1) * (x + 2 ^ Nat.log2 x) ^ (2 * j + 1)) : ℕ)) + 1500000 :=
    Nat.le_add_right _ _
  exact lt_of_lt_of_le hmul (le_trans h1 h2)

private lemma wpm_zero_q8w3 (lo : ℕ) : LeanLab.Verifications.Top50.Bits.wpm lo 0 = 0 := by
  simp only [LeanLab.Verifications.Top50.Bits.wpm, Nat.pow_zero, Nat.sub_self,
    Nat.mod_one, Nat.xor_zero]

private lemma wpm_shift_q8w3 {lo G w : ℕ} (hlo : 2 ≤ lo) (hhi : lo + G ≤ 100000000)
    (hw : w ≤ G) :
    LeanLab.Verifications.Top50.Bits.wpm lo G >>> w = LeanLab.Verifications.Top50.Bits.wpm (lo + w) (G - w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight]
  rw [Bool.eq_iff_iff]
  have hhi' : lo + w + (G - w) ≤ 100000000 := by omega
  have hlo' : 2 ≤ lo + w := by omega
  have hpow8 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  have hhi8 : lo + G ≤ 10 ^ 8 := by rw [hpow8]; exact hhi
  have hhi'8 : lo + w + (G - w) ≤ 10 ^ 8 := by rw [hpow8]; exact hhi'
  rw [LeanLab.BS2022GRH.SchoenfeldBitCount883.windowBitmap_bit hlo hhi8,
    LeanLab.BS2022GRH.SchoenfeldBitCount883.windowBitmap_bit hlo' hhi'8]
  constructor
  · rintro ⟨hiG, hp⟩
    refine ⟨by omega, ?_⟩
    have heq : lo + (w + i) = lo + w + i := by omega
    rwa [heq] at hp
  · rintro ⟨hiw, hp⟩
    have heq : lo + (w + i) = lo + w + i := by omega
    exact ⟨by omega, by rwa [heq]⟩

private lemma popc_slice_q8w3 {K lo G w : ℕ} (hlo : 2 ≤ lo) (hhi : lo + G ≤ 100000000)
    (hw : w ≤ G) (hwK : w ≤ 2 ^ K) :
    LeanLab.Common.U1391.popc K (LeanLab.Verifications.Top50.Bits.wpm lo G % 2 ^ w) =
      Nat.count (fun k => (lo + k).Prime) w := by
  rw [LeanLab.Common.U1391.popc_eq, Nat.count_eq_card_filter_range]
  have hset : (Finset.range (2 ^ K)).filter
        (fun i => (LeanLab.Verifications.Top50.Bits.wpm lo G % 2 ^ w).testBit i = true)
      = (Finset.range w).filter (fun i => (lo + i).Prime) := by
    have hpow8 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
    have hhi8 : lo + G ≤ 10 ^ 8 := by rw [hpow8]; exact hhi
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hiK, hbit⟩
      rw [Nat.testBit_mod_two_pow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨hiw, hbit'⟩ := hbit
      rw [LeanLab.BS2022GRH.SchoenfeldBitCount883.windowBitmap_bit hlo hhi8] at hbit'
      exact ⟨hiw, hbit'.2⟩
    · rintro ⟨hiw, hp⟩
      refine ⟨lt_of_lt_of_le hiw hwK, ?_⟩
      rw [Nat.testBit_mod_two_pow]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, (LeanLab.BS2022GRH.SchoenfeldBitCount883.windowBitmap_bit hlo hhi8).mpr
        ⟨by omega, hp⟩⟩
  rw [hset]

private lemma step_sound_q8w3
    (A c L U lla lha w lb_lo lb_hi c' U' L' : ℕ)
    (hA : 2657 ≤ A)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 16384) (hhi : A + 1 + w ≤ 100000000)
    (hllapos : 0 < lla) (hlhapos : 0 < lha) (hlblopos : 0 < lb_lo) (hlbhipos : 0 < lb_hi)
    (hc : c = Nat.primeCounting A)
    (hL : (L : ℝ) ≤ liPV (A : ℝ) * 1000000000000)
    (hU : liPV (A : ℝ) * 1000000000000 ≤ (U : ℝ))
    (hlla : (lla : ℝ) / 1000000000000 ≤ Real.log (A : ℝ))
    (hlha : Real.log (A : ℝ) ≤ (lha : ℝ) / 1000000000000)
    (hlblo : (lb_lo : ℝ) / 1000000000000 ≤ Real.log ((A + w : ℕ) : ℝ))
    (hlbhi : Real.log ((A + w : ℕ) : ℝ) ≤ (lb_hi : ℝ) / 1000000000000)
    (hpiw : c' = Nat.primeCounting (A + w))
    (hU'def : U' = U + (1000000000000 * w * 1000000000000 * (lla + lb_lo) + 2 * lla * lb_lo - 1) / (2 * lla * lb_lo))
    (hL'def : L' = L + (1000000000000 * w * 1000000000000) / lb_hi)
    (hcond2 : c' * 1000000000000 < L)
    (hcond3 : c * 1000000000000 < U')
    (hcond4 : ((U' - c * 1000000000000) * lha) ^ 2 * 1000 ^ 2 <
      2523 ^ 2 * A * (1000000000000 * 1000000000000) ^ 2)
    (hfact : ∀ n : ℕ, 2657 ≤ n → n < A →
      0 < liPV (n : ℝ) - primeCount (n : ℝ) ∧
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523) :
    2657 ≤ A + w ∧
    c' = Nat.primeCounting (A + w) ∧
    (L' : ℝ) ≤ liPV ((A + w : ℕ) : ℝ) * 1000000000000 ∧
    liPV ((A + w : ℕ) : ℝ) * 1000000000000 ≤ (U' : ℝ) ∧
    (lb_lo : ℝ) / 1000000000000 ≤ Real.log ((A + w : ℕ) : ℝ) ∧
    Real.log ((A + w : ℕ) : ℝ) ≤ (lb_hi : ℝ) / 1000000000000 ∧
    ∀ n : ℕ, 2657 ≤ n → n < A + w →
      0 < liPV (n : ℝ) - primeCount (n : ℝ) ∧
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523 := by
  have hA2657 : (2657 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by linarith
  have hAwR : ((A + w : ℕ) : ℝ) = (A : ℝ) + (w : ℝ) := by push_cast; ring
  have hAw2 : (2 : ℝ) ≤ ((A + w : ℕ) : ℝ) := by
    rw [hAwR]
    have hw1R : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    linarith
  have hA1 : (1 : ℝ) < (A : ℝ) := by linarith
  have hAw1 : (1 : ℝ) < ((A + w : ℕ) : ℝ) := by linarith
  have hlogApos : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hlogAwpos : 0 < Real.log ((A + w : ℕ) : ℝ) := Real.log_pos hAw1
  have hllaR : (0 : ℝ) < (lla : ℝ) := by exact_mod_cast hllapos
  have hlhaR : (0 : ℝ) < (lha : ℝ) := by exact_mod_cast hlhapos
  have hlbloR : (0 : ℝ) < (lb_lo : ℝ) := by exact_mod_cast hlblopos
  have hlbhiR : (0 : ℝ) < (lb_hi : ℝ) := by exact_mod_cast hlbhipos
  have hSpos : (0 : ℝ) < (1000000000000 : ℝ) := by norm_num
  have hDpos : (0 : ℝ) < (1000000000000 : ℝ) := by norm_num
  -- (2) lower liPV update
  have hAB : (A : ℝ) ≤ ((A + w : ℕ) : ℝ) := by
    rw [hAwR]
    have hw0R : (0 : ℝ) ≤ (w : ℝ) := by positivity
    linarith
  have hlow_step : (w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ) ≤
      liPV ((A + w : ℕ) : ℝ) - liPV (A : ℝ) := by
    have h1 := liPV_diff_ge_log_endpoint_q8w3 hA2 hAB
    have hinv : (1000000000000 : ℝ) / (lb_hi : ℝ) ≤ 1 / Real.log ((A + w : ℕ) : ℝ) := by
      have hDle : (1000000000000 : ℝ) ≤ (lb_hi : ℝ) / Real.log ((A + w : ℕ) : ℝ) := by
        rw [le_div_iff₀ hlogAwpos]
        have := (le_div_iff₀ hDpos).mp hlbhi
        linarith
      have h2 := div_le_div_of_nonneg_right hDle hlbhiR.le
      have hsimp : ((lb_hi : ℝ) / Real.log ((A + w : ℕ) : ℝ)) / (lb_hi : ℝ) =
          1 / Real.log ((A + w : ℕ) : ℝ) := by
        field_simp [hlbhiR.ne', hlogAwpos.ne']
      linarith [h2, hsimp]
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (w : ℝ))
    have hwrew : ((A + w : ℕ) : ℝ) - (A : ℝ) = (w : ℝ) := by rw [hAwR]; ring
    rw [hwrew] at h1
    have h1' : (w : ℝ) * (1 / Real.log ((A + w : ℕ) : ℝ)) ≤
        liPV ((A + w : ℕ) : ℝ) - liPV (A : ℝ) := by
      convert h1 using 1
      simp [div_eq_mul_inv]
    have hmul2 : (w : ℝ) * ((1000000000000 : ℝ) / (lb_hi : ℝ)) =
        (w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ) := by ring
    linarith [h1', hmul, hmul2]
  have hLinc_le : (((1000000000000 * w * 1000000000000) / lb_hi : ℕ) : ℝ) ≤
      (1000000000000 : ℝ) * ((w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ)) := by
    have hle := Nat.cast_div_le (α := ℝ) (m := 1000000000000 * w * 1000000000000) (n := lb_hi)
    push_cast at hle
    rw [show (1000000000000 : ℝ) * ((w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ)) =
      (1000000000000 : ℝ) * (w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ) from by ring]
    exact hle
  have hL'bound : (L' : ℝ) ≤ liPV ((A + w : ℕ) : ℝ) * 1000000000000 := by
    have hmul := mul_le_mul_of_nonneg_left hlow_step hSpos.le
    calc (L' : ℝ)
        = (L : ℝ) + (((1000000000000 * w * 1000000000000) / lb_hi : ℕ) : ℝ) := by
            rw [hL'def]; push_cast; ring
      _ ≤ (L : ℝ) + (1000000000000 : ℝ) *
            ((w : ℝ) * (1000000000000 : ℝ) / (lb_hi : ℝ)) :=
            add_le_add_right hLinc_le (L : ℝ)
      _ ≤ liPV (A : ℝ) * 1000000000000 +
            (1000000000000 : ℝ) * (liPV ((A + w : ℕ) : ℝ) - liPV (A : ℝ)) :=
            add_le_add hL hmul
      _ = liPV ((A + w : ℕ) : ℝ) * 1000000000000 := by ring
  -- (3) upper liPV update
  have hia : 1 / Real.log (A : ℝ) ≤ (1000000000000 : ℝ) / (lla : ℝ) := by
    rw [div_le_div_iff₀ hlogApos hllaR]
    have := (div_le_iff₀ hDpos).mp hlla
    linarith
  have hib : 1 / Real.log ((A + w : ℕ) : ℝ) ≤ (1000000000000 : ℝ) / (lb_lo : ℝ) := by
    rw [div_le_div_iff₀ hlogAwpos hlbloR]
    have := (div_le_iff₀ hDpos).mp hlblo
    linarith
  have hup_step : liPV ((A + w : ℕ) : ℝ) - liPV (A : ℝ) ≤
      (w : ℝ) * ((1000000000000 : ℝ) / (lla : ℝ) + (1000000000000 : ℝ) / (lb_lo : ℝ)) / 2 := by
    have htr := liPV_diff_le_trapezoid_q8w3 hA2 hAB
    have hwrew : ((A + w : ℕ) : ℝ) - (A : ℝ) = (w : ℝ) := by rw [hAwR]; ring
    rw [hwrew] at htr
    have hsum := add_le_add hia hib
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (w : ℝ))
    linarith
  have hfrac_eq :
      (1000000000000 : ℝ) *
        ((w : ℝ) * ((1000000000000 : ℝ) / (lla : ℝ) + (1000000000000 : ℝ) / (lb_lo : ℝ)) / 2) =
      (((1000000000000 * w * 1000000000000 * (lla + lb_lo) : ℕ) : ℝ) /
        ((2 * lla * lb_lo : ℕ) : ℝ)) := by
    push_cast; field_simp [hllaR.ne', hlbloR.ne']; all_goals ring
  have hdenpos : 0 < 2 * lla * lb_lo := by positivity
  have hceil := div_ceil_ge_q8w3 (1000000000000 * w * 1000000000000 * (lla + lb_lo)) (2 * lla * lb_lo) hdenpos
  have hU'bound : liPV ((A + w : ℕ) : ℝ) * 1000000000000 ≤ (U' : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hup_step hSpos.le
    calc liPV ((A + w : ℕ) : ℝ) * 1000000000000
        = liPV (A : ℝ) * 1000000000000 +
            (1000000000000 : ℝ) * (liPV ((A + w : ℕ) : ℝ) - liPV (A : ℝ)) := by ring
      _ ≤ (U : ℝ) + (1000000000000 : ℝ) *
            ((w : ℝ) * ((1000000000000 : ℝ) / (lla : ℝ) + (1000000000000 : ℝ) / (lb_lo : ℝ)) / 2) :=
            add_le_add hU hmul
      _ = (U : ℝ) + ((1000000000000 * w * 1000000000000 * (lla + lb_lo) : ℕ) : ℝ) /
            ((2 * lla * lb_lo : ℕ) : ℝ) := by rw [hfrac_eq]
      _ ≤ (U : ℝ) + (((1000000000000 * w * 1000000000000 * (lla + lb_lo) + 2 * lla * lb_lo - 1) /
            (2 * lla * lb_lo) : ℕ) : ℝ) := add_le_add_right hceil (U : ℝ)
      _ = (U' : ℝ) := by rw [hU'def]; push_cast; ring
  -- (4) pointwise facts on the new block
  have hfact_ext : ∀ n : ℕ, 2657 ≤ n → n < A + w →
      0 < liPV (n : ℝ) - primeCount (n : ℝ) ∧
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523 := by
    intro n hn2657 hnAw
    rcases lt_or_ge n A with hnA | hnA
    · exact hfact n hn2657 hnA
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hnA' : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnA
      have hpi_n_ge : (c : ℝ) ≤ primeCount (n : ℝ) := by
        rw [primeCount_natCast_q8w3 n, hc]
        exact_mod_cast Nat.monotone_primeCounting hnA
      have hpi_n_le : primeCount (n : ℝ) ≤ (c' : ℝ) := by
        rw [primeCount_natCast_q8w3 n, hpiw]
        exact_mod_cast Nat.monotone_primeCounting (by omega : n ≤ A + w)
      have hlin : (c' : ℝ) < (L : ℝ) / 1000000000000 := by
        rw [lt_div_iff₀ hSpos]
        exact_mod_cast hcond2
      have hLdiv : (L : ℝ) / 1000000000000 ≤ liPV (A : ℝ) := by
        rw [div_le_iff₀ hSpos]
        simpa [mul_comm] using hL
      have hli_mono : liPV (A : ℝ) ≤ liPV (n : ℝ) :=
        LeanLab.BS2022GRH.BrentRangeS63.liPV_mono (A : ℝ) (n : ℝ) hA2 hnA'
      have hlow_n : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by linarith
      refine ⟨hlow_n, ?_⟩
      -- upper bound
      have hli_n1_le : liPV ((n : ℝ) + 1) ≤ liPV ((A + w : ℕ) : ℝ) := by
        apply LeanLab.BS2022GRH.BrentRangeS63.liPV_mono
        · linarith
        · rw [hAwR]; have : (n : ℝ) + 1 ≤ (A : ℝ) + (w : ℝ) := by
            have h1 : n + 1 ≤ A + w := by omega
            exact_mod_cast h1
          linarith
      have hUdiv : ((U' : ℝ) - (c : ℝ) * 1000000000000) =
          ((U' - c * 1000000000000 : ℕ) : ℝ) := by
        have hle : c * 1000000000000 ≤ U' := le_of_lt hcond3
        rw [Nat.cast_sub hle]
        push_cast; ring
      have hbound1 : liPV ((n : ℝ) + 1) - primeCount (n : ℝ) ≤
          ((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000 := by
        have h1 : liPV ((n : ℝ) + 1) - primeCount (n : ℝ) ≤ liPV ((A + w : ℕ) : ℝ) - (c : ℝ) := by
          linarith
        have h2 : liPV ((A + w : ℕ) : ℝ) ≤ (U' : ℝ) / 1000000000000 := by
          rw [le_div_iff₀ hSpos]
          linarith [hU'bound]
        have h3 : (U' : ℝ) / 1000000000000 - (c : ℝ) =
            ((U' : ℝ) - (c : ℝ) * 1000000000000) / 1000000000000 := by
          field_simp
        linarith [h1, h2, h3, hUdiv]
      have hlogsqrt_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
        exact div_nonneg (Real.log_pos hn1).le (Real.sqrt_nonneg _)
      have hUpc_pos : (0 : ℝ) < ((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000 := by
        rw [← hUdiv]
        apply div_pos _ hSpos
        have hlt : (c : ℝ) * 1000000000000 < (U' : ℝ) := by exact_mod_cast hcond3
        linarith
      have hmul1 :
          (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
            (((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000) *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound1 hlogsqrt_nn
      have hanti : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤
          Real.log (A : ℝ) / Real.sqrt (A : ℝ) :=
        Real.log_div_sqrt_antitoneOn
          (by linarith [exp_two_le_2657_q8w3] : Real.exp 2 ≤ (A : ℝ))
          (by linarith [exp_two_le_2657_q8w3] : Real.exp 2 ≤ (n : ℝ))
          hnA'
      have hlogA_le : Real.log (A : ℝ) / Real.sqrt (A : ℝ) ≤
          ((lha : ℝ) / 1000000000000) / Real.sqrt (A : ℝ) :=
        div_le_div_of_nonneg_right hlha (Real.sqrt_nonneg _)
      have hmul2 :
          (((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000) *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
            (((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000) *
              (((lha : ℝ) / 1000000000000) / Real.sqrt (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hanti hlogA_le) hUpc_pos.le
      have hupper := upper_ratio_lt_q8w3 A U' (c * 1000000000000) lha
        (by omega) hcond3 hlhapos hcond4
      have hgoal_eq : (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) /
            Real.sqrt (n : ℝ) =
          (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) *
            (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
        rw [div_eq_mul_inv]; ring
      rw [hgoal_eq]
      calc (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ))
          ≤ (((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000) *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := hmul1
        _ ≤ (((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000) *
              (((lha : ℝ) / 1000000000000) / Real.sqrt (A : ℝ)) := hmul2
        _ = ((U' - c * 1000000000000 : ℕ) : ℝ) / 1000000000000 * ((lha : ℕ) : ℝ) /
              1000000000000 / Real.sqrt (A : ℝ) := by ring
        _ < 2.523 := hupper
  refine ⟨by omega, hpiw, hL'bound, hU'bound, hlblo, hlbhi, hfact_ext⟩

private lemma fold_sound_q8w3
    (loglo loghi : ℕ → ℕ)
    (hloglo : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → (loglo x : ℝ) / 1000000000000 ≤ Real.log (x : ℝ))
    (hloghi : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → Real.log (x : ℝ) ≤ (loghi x : ℝ) / 1000000000000)
    (hloglopos : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → 0 < loglo x)
    (hloghipos : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → 0 < loghi x)
    (step : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)) → (ℕ × ℕ) →
            ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)))
    (hstep : ∀ (A c L U lla lha cap bm : ℕ) (ok : Bool) (w G : ℕ),
      let capN := cap + G
      let bmN := if G = 0 then bm else bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G
      let K := 14
      let pop := LeanLab.Common.U1391.popc K (bmN % 2 ^ w)
      let lb_lo := loglo (A + w)
      let lb_hi := loghi (A + w)
      let U' := U + (1000000000000 * w * 1000000000000 * (lla + lb_lo) + 2 * lla * lb_lo - 1) / (2 * lla * lb_lo)
      let L' := L + (1000000000000 * w * 1000000000000) / lb_hi
      let c' := c + pop
      let condA : Bool := Nat.ble 1 w && Nat.ble w 16384 && Nat.ble (A + 1 + capN) 100000000 &&
        Nat.ble w capN && (Nat.ble G 0 || Nat.ble cap 0)
      let cond2 : Bool := Nat.blt (c' * 1000000000000) L
      let cond3 : Bool := Nat.blt (c * 1000000000000) U'
      let cond4 : Bool := Nat.blt (((U' - c * 1000000000000) * lha) ^ 2 * 1000 ^ 2)
        (2523 ^ 2 * A * (1000000000000 * 1000000000000) ^ 2)
      let st := step ((A, c, L, U, lla, lha, ok), (cap, bm)) (w, G)
      st.1.1 = A + w ∧ st.1.2.1 = c' ∧ st.1.2.2.1 = L' ∧ st.1.2.2.2.1 = U' ∧
      st.1.2.2.2.2.1 = lb_lo ∧ st.1.2.2.2.2.2.1 = lb_hi ∧
      st.2.1 = capN - w ∧ st.2.2 = bmN >>> w ∧
      st.1.2.2.2.2.2.2 = (ok && condA && cond2 && cond3 && cond4))
    (rs : List (ℕ × ℕ)) :
    ∀ (A c L U lla lha cap bm : ℕ) (ok : Bool),
      ok = true →
      2657 ≤ A →
      bm = LeanLab.Verifications.Top50.Bits.wpm (A + 1) cap →
      A + 1 + cap ≤ 100000000 →
      c = Nat.primeCounting A →
      (L : ℝ) ≤ liPV (A : ℝ) * 1000000000000 →
      liPV (A : ℝ) * 1000000000000 ≤ (U : ℝ) →
      (lla : ℝ) / 1000000000000 ≤ Real.log (A : ℝ) →
      Real.log (A : ℝ) ≤ (lha : ℝ) / 1000000000000 →
      0 < lla → 0 < lha →
      (∀ n : ℕ, 2657 ≤ n → n < A →
        0 < liPV (n : ℝ) - primeCount (n : ℝ) ∧
        (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523) →
      (let st' := List.foldl step ((A, c, L, U, lla, lha, ok), (cap, bm)) rs
       st'.1.2.2.2.2.2.2 = true →
        2657 ≤ st'.1.1 ∧
        st'.1.2.1 = Nat.primeCounting st'.1.1 ∧
        (st'.1.2.2.1 : ℝ) ≤ liPV (st'.1.1 : ℝ) * 1000000000000 ∧
        liPV (st'.1.1 : ℝ) * 1000000000000 ≤ (st'.1.2.2.2.1 : ℝ) ∧
        (st'.1.2.2.2.2.1 : ℝ) / 1000000000000 ≤ Real.log (st'.1.1 : ℝ) ∧
        Real.log (st'.1.1 : ℝ) ≤ (st'.1.2.2.2.2.2.1 : ℝ) / 1000000000000 ∧
        0 < st'.1.2.2.2.2.1 ∧ 0 < st'.1.2.2.2.2.2.1 ∧
        ∀ n : ℕ, 2657 ≤ n → n < st'.1.1 →
          0 < liPV (n : ℝ) - primeCount (n : ℝ) ∧
          (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523) := by
  induction rs with
  | nil =>
    intro A c L U lla lha cap bm ok hok hA hbm hhi hc hL hU hlla hlha hllap hlhap hfact
    dsimp only
    intro hfinal
    simp only [List.foldl_nil] at hfinal ⊢
    exact ⟨hA, hc, hL, hU, hlla, hlha, hllap, hlhap, hfact⟩
  | cons r rest ih =>
    obtain ⟨w, G⟩ := r
    intro A c L U lla lha cap bm ok hok hA hbm hhi hc hL hU hlla hlha hllap hlhap hfact
    dsimp only
    intro hfinal
    rw [List.foldl_cons] at hfinal ⊢
    subst ok
    have hokfalse : ∀ (l : List (ℕ × ℕ))
        (s : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ))),
        s.1.2.2.2.2.2.2 = false → (List.foldl step s l).1.2.2.2.2.2.2 = false := by
      intro l
      induction l with
      | nil => intro s hs; simpa using hs
      | cons v l2 ih2 =>
        intro s hs
        rw [List.foldl_cons]
        obtain ⟨⟨sA, sc, sL, sU, slla, slha, sok⟩, ⟨scap, sbm⟩⟩ := s
        have hs' : sok = false := hs
        apply ih2
        obtain ⟨v1, v2⟩ := v
        have hh := hstep sA sc sL sU slla slha scap sbm sok v1 v2
        dsimp only at hh
        obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := hh
        simpa [hs'] using hok
    have hst_ok_true :
        (step ((A, c, L, U, lla, lha, true), (cap, bm)) (w, G)).1.2.2.2.2.2.2 = true := by
      by_contra hne
      have hf : (step ((A, c, L, U, lla, lha, true), (cap, bm)) (w, G)).1.2.2.2.2.2.2 = false := by
        cases hb : (step ((A, c, L, U, lla, lha, true), (cap, bm)) (w, G)).1.2.2.2.2.2.2 with
        | false => rfl
        | true => exact absurd hb hne
      have hfalse := hokfalse rest _ hf
      rw [hfinal] at hfalse
      simp at hfalse
    have hst := hstep A c L U lla lha cap bm true w G
    dsimp only at hst
    obtain ⟨hstA, hstc, hstL, hstU, hstla, hstlh, hstcap, hstbm, hstok⟩ := hst
    have hcondall := hst_ok_true
    rw [hstok] at hcondall
    simp only [Bool.true_and] at hcondall
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, and_assoc] at hcondall
    obtain ⟨hw1, hw2, hcapb, hwcap, hGor, hcond2, hcond3, hcond4⟩ := hcondall
    have hGor' : G = 0 ∨ cap = 0 := by
      rcases hGor with h | h
      · left; omega
      · right; omega
    have hbmN : bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G = LeanLab.Verifications.Top50.Bits.wpm (A + 1) (cap + G) := by
      rcases hGor' with hG0 | hcap0
      · subst G
        simpa [wpm_zero_q8w3] using hbm
      · subst cap
        rw [hbm]
        simp [wpm_zero_q8w3]
    have hbmN_if : (if G = 0 then bm else bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) =
        bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G := by
      rcases hGor' with hG0 | hcap0
      · subst G
        simp [wpm_zero_q8w3]
      · have hbm0 : bm = 0 := by rw [hbm, hcap0]; exact wpm_zero_q8w3 (A + 1)
        rw [hbm0]
        by_cases hG0 : G = 0
        · subst G; simp [wpm_zero_q8w3]
        · simp [hG0]
    rw [hbmN_if] at hstc hstbm hcond2
    have hstep_val : step ((A, c, L, U, lla, lha, true), (cap, bm)) (w, G) =
        (((A + w, c + LeanLab.Common.U1391.popc (14) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) % 2 ^ w),
          L + (1000000000000 * w * 1000000000000) / loghi (A + w),
          U + (1000000000000 * w * 1000000000000 * (lla + loglo (A + w)) + 2 * lla * loglo (A + w) - 1) / (2 * lla * loglo (A + w)),
          loglo (A + w), loghi (A + w), true),
         (cap + G - w, (bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) >>> w))) := by
      apply Prod.ext
      · exact Prod.ext hstA (Prod.ext hstc (Prod.ext hstL (Prod.ext hstU
          (Prod.ext hstla (Prod.ext hstlh hst_ok_true)))))
      · exact Prod.ext hstcap hstbm
    rw [hstep_val] at hfinal ⊢
    have hA2w : 2 ≤ A + w := by omega
    have hAwle : A + w ≤ 100000000 := by omega
    have hpop := popc_slice_q8w3 (K := 14) (lo := A + 1) (G := cap + G) (w := w)
      (by omega) hcapb hwcap (by rw [show (2:ℕ)^14 = 16384 by norm_num]; exact hw2)
    have hpop' : LeanLab.Common.U1391.popc (14) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) % 2 ^ w) =
        Nat.count (fun k => (A + 1 + k).Prime) w := by
      rw [hbmN]; exact hpop
    have hpiw : c + LeanLab.Common.U1391.popc (14) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) % 2 ^ w) =
        Nat.primeCounting (A + w) := by
      rw [hpop', hc]
      exact (primeCounting_add_q8w3 A w).symm
    have hhiw : A + 1 + w ≤ 100000000 :=
      Nat.le_trans (Nat.add_le_add_left hwcap (A + 1)) hcapb
    have hnew := step_sound_q8w3 A c L U lla lha w (loglo (A + w)) (loghi (A + w))
      (c + LeanLab.Common.U1391.popc (14) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) % 2 ^ w))
      (U + (1000000000000 * w * 1000000000000 * (lla + loglo (A + w)) + 2 * lla * loglo (A + w) - 1) / (2 * lla * loglo (A + w)))
      (L + (1000000000000 * w * 1000000000000) / loghi (A + w))
      hA hw1 hw2 hhiw hllap hlhap (hloglopos (A + w) hA2w hAwle) (hloghipos (A + w) hA2w hAwle)
      hc hL hU hlla hlha (hloglo (A + w) hA2w hAwle) (hloghi (A + w) hA2w hAwle)
      hpiw rfl rfl hcond2 hcond3 hcond4 hfact
    obtain ⟨hnewA, hnewc, hnewL, hnewU, hnewll, hnewlh, hnewfact⟩ := hnew
    have h2A1 : 2 ≤ A + 1 :=
      Nat.le_trans (by norm_num : 2 ≤ 2657) (Nat.le_trans hA (Nat.le_add_right A 1))
    have hshift := wpm_shift_q8w3 (lo := A + 1) (G := cap + G) (w := w)
      h2A1 hcapb hwcap
    have hAeq : (A + 1) + w = A + w + 1 := by
      rw [Nat.add_assoc A 1 w, Nat.add_assoc A w 1, Nat.add_comm 1 w]
    rw [hAeq] at hshift
    have hbm' : (bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) >>> w = LeanLab.Verifications.Top50.Bits.wpm (A + w + 1) (cap + G - w) := by
      rw [hbmN]; exact hshift
    have hihle : (A + w) + 1 + (cap + G - w) ≤ 100000000 := by
      have hsum : w + (1 + (cap + G - w)) = 1 + (cap + G) := by
        rw [← Nat.add_assoc w 1 (cap + G - w), Nat.add_right_comm w 1 (cap + G - w),
          Nat.add_sub_of_le hwcap, Nat.add_comm]
      calc (A + w) + 1 + (cap + G - w)
          = (A + w) + (1 + (cap + G - w)) := Nat.add_assoc _ _ _
        _ = A + (w + (1 + (cap + G - w))) := Nat.add_assoc _ _ _
        _ = A + (1 + (cap + G)) := by rw [hsum]
        _ = (A + 1) + (cap + G) := (Nat.add_assoc A 1 (cap + G)).symm
        _ ≤ 100000000 := hcapb
    exact ih (A + w) (c + LeanLab.Common.U1391.popc (14) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) % 2 ^ w))
      (L + (1000000000000 * w * 1000000000000) / loghi (A + w))
      (U + (1000000000000 * w * 1000000000000 * (lla + loglo (A + w)) + 2 * lla * loglo (A + w) - 1) / (2 * lla * loglo (A + w)))
      (loglo (A + w)) (loghi (A + w)) (cap + G - w) ((bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G) >>> w)
      true rfl hnewA hbm' hihle hnewc hnewL hnewU hnewll hnewlh
      (hloglopos (A + w) hA2w hAwle) (hloghipos (A + w) hA2w hAwle) hnewfact hfinal

private lemma liPV_2657_bounds_q8w3 :
    (399.5956 : ℝ) ≤ liPV 2657 ∧ liPV 2657 ≤ 399.5988 := by
  rw [LeanLab.BS2022GRH.liPV_eq_add (by norm_num : (2 : ℝ) ≤ 2657)]
  rw [LeanLab.BS2022GRH.SchoenfeldLiS76.split (b := 4) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 4) (b := 8) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 8) (b := 16) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 16) (b := 32) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 32) (b := 64) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 64) (b := 128) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 128) (b := 256) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 256) (b := 512) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 512) (b := 1024) (by norm_num) (by norm_num) (by norm_num),
    LeanLab.BS2022GRH.SchoenfeldLiS76.split (a := 1024) (b := 2048) (by norm_num) (by norm_num) (by norm_num)]
  have h0 := LeanLab.BS2022GRH.SchoenfeldLiS76.liPV_two_ge
  have h0' := LeanLab.BS2022GRH.LiTwo.liPV_two_le_1046
  obtain ⟨a1, b1⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_2_4
  obtain ⟨a2, b2⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_4_8
  obtain ⟨a3, b3⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_8_16
  obtain ⟨a4, b4⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_16_32
  obtain ⟨a5, b5⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_32_64
  obtain ⟨a6, b6⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_64_128
  obtain ⟨a7, b7⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_128_256
  obtain ⟨a8, b8⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_256_512
  obtain ⟨a9, b9⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_512_1024
  obtain ⟨a10, b10⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_1024_2048
  obtain ⟨a11, b11⟩ := LeanLab.BS2022GRH.SchoenfeldLiS76.piece_2048_2657
  constructor <;> linarith

private lemma primeCounting_2657_q8w3 : Nat.primeCounting 2657 = 384 := by
  have h := LeanLab.BS2022GRH.SchoenfeldFiniteS70.primeCount_eq_384 (((2657 : ℕ) : ℝ))
    (by norm_num) (by norm_num)
  rw [primeCount_natCast_q8w3 2657] at h
  exact_mod_cast h

/-- LEAF: Schoenfeld 1976 display (6.20), from the Appel-Rosser table. MEDIUM.
`0 < {li x - π x} log x / √x < 2.523` for `3169 ≤ x ≤ 5·10⁷`. -/
theorem display_6_20 : ∀ x : ℝ, 3169 ≤ x → x ≤ 5 * 10 ^ 7 →
    0 < (liPV x - primeCount x) * log x / √x ∧
      (liPV x - primeCount x) * log x / √x < 2.523 := by
  let loglo : ℕ → ℕ := fun x =>
    let k := if x ≤ 1 then 0 else if x ≤ 3 then 1 else if x ≤ 7 then 2 else if x ≤ 15 then 3 else if x ≤ 31 then 4 else if x ≤ 63 then 5 else if x ≤ 127 then 6 else if x ≤ 255 then 7 else if x ≤ 511 then 8 else if x ≤ 1023 then 9 else if x ≤ 2047 then 10 else if x ≤ 4095 then 11 else if x ≤ 8191 then 12 else if x ≤ 16383 then 13 else if x ≤ 32767 then 14 else if x ≤ 65535 then 15 else if x ≤ 131071 then 16 else if x ≤ 262143 then 17 else if x ≤ 524287 then 18 else if x ≤ 1048575 then 19 else if x ≤ 2097151 then 20 else if x ≤ 4194303 then 21 else if x ≤ 8388607 then 22 else if x ≤ 16777215 then 23 else if x ≤ 33554431 then 24 else if x ≤ 67108863 then 25 else if x ≤ 134217727 then 26 else 27
    k * 693147180300 + ∑ j ∈ Finset.range 6,
      (2 * 1000000000000 * (x - 2 ^ k) ^ (2 * j + 1)) /
        ((2 * j + 1) * (x + 2 ^ k) ^ (2 * j + 1))
  let loghi : ℕ → ℕ := fun x =>
    let k := if x ≤ 1 then 0 else if x ≤ 3 then 1 else if x ≤ 7 then 2 else if x ≤ 15 then 3 else if x ≤ 31 then 4 else if x ≤ 63 then 5 else if x ≤ 127 then 6 else if x ≤ 255 then 7 else if x ≤ 511 then 8 else if x ≤ 1023 then 9 else if x ≤ 2047 then 10 else if x ≤ 4095 then 11 else if x ≤ 8191 then 12 else if x ≤ 16383 then 13 else if x ≤ 32767 then 14 else if x ≤ 65535 then 15 else if x ≤ 131071 then 16 else if x ≤ 262143 then 17 else if x ≤ 524287 then 18 else if x ≤ 1048575 then 19 else if x ≤ 2097151 then 20 else if x ≤ 4194303 then 21 else if x ≤ 8388607 then 22 else if x ≤ 16777215 then 23 else if x ≤ 33554431 then 24 else if x ≤ 67108863 then 25 else if x ≤ 134217727 then 26 else 27
    k * 693147180800 + (∑ j ∈ Finset.range 6,
      (2 * 1000000000000 * (x - 2 ^ k) ^ (2 * j + 1) +
        (2 * j + 1) * (x + 2 ^ k) ^ (2 * j + 1) - 1) /
        ((2 * j + 1) * (x + 2 ^ k) ^ (2 * j + 1))) + 1500000
  let step : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)) → (ℕ × ℕ) →
      ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)) :=
    fun st d =>
      match st, d with
      | ((A, c, L, U, lla, lha, ok), (cap, bm)), (w, G) =>
        let capN := cap + G
        let bmN := if G = 0 then bm else bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G
        let K := 14
        let pop := LeanLab.Common.U1391.popc K (bmN % 2 ^ w)
        let lb_lo := loglo (A + w)
        let lb_hi := loghi (A + w)
        let U' := U + (1000000000000 * w * 1000000000000 * (lla + lb_lo) + 2 * lla * lb_lo - 1) / (2 * lla * lb_lo)
        let L' := L + (1000000000000 * w * 1000000000000) / lb_hi
        let c' := c + pop
        let condA : Bool := Nat.ble 1 w && Nat.ble w 16384 && Nat.ble (A + 1 + capN) 100000000 &&
          Nat.ble w capN && (Nat.ble G 0 || Nat.ble cap 0)
        let cond2 : Bool := Nat.blt (c' * 1000000000000) L
        let cond3 : Bool := Nat.blt (c * 1000000000000) U'
        let cond4 : Bool := Nat.blt (((U' - c * 1000000000000) * lha) ^ 2 * 1000 ^ 2)
          (2523 ^ 2 * A * (1000000000000 * 1000000000000) ^ 2)
        ((A + w, c', L', U', lb_lo, lb_hi, ok && condA && cond2 && cond3 && cond4),
          (capN - w, bmN >>> w))
  have hloglo : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 →
      (loglo x : ℝ) / 1000000000000 ≤ Real.log (x : ℝ) := by
    intro x hx hle
    have h := (log_bounds_q8w3 x hx).1
    have hk := flog_eq_log2_q8w3 x hle
    dsimp only [loglo]
    simp only [hk]
    rw [Nat.cast_add, Nat.cast_mul]
    simpa using h
  have hloghi : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 →
      Real.log (x : ℝ) ≤ (loghi x : ℝ) / 1000000000000 := by
    intro x hx hle
    have h := (log_bounds_q8w3 x hx).2
    have hk := flog_eq_log2_q8w3 x hle
    dsimp only [loghi]
    simp only [hk]
    simpa using h
  have hloglopos : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → 0 < loglo x := by
    intro x hx hle
    have h := loglo_pos_q8w3 x hx
    have hk := flog_eq_log2_q8w3 x hle
    dsimp only [loglo]
    simp only [hk]
    exact h
  have hloghipos : ∀ x : ℕ, 2 ≤ x → x ≤ 100000000 → 0 < loghi x := by
    intro x hx hle
    have h := loghi_pos_q8w3 x hx
    have hk := flog_eq_log2_q8w3 x hle
    dsimp only [loghi]
    simp only [hk]
    exact h
  have hstep : ∀ (A c L U lla lha cap bm : ℕ) (ok : Bool) (w G : ℕ),
      let capN := cap + G
      let bmN := if G = 0 then bm else bm + LeanLab.Verifications.Top50.Bits.wpm (A + 1) G
      let K := 14
      let pop := LeanLab.Common.U1391.popc K (bmN % 2 ^ w)
      let lb_lo := loglo (A + w)
      let lb_hi := loghi (A + w)
      let U' := U + (1000000000000 * w * 1000000000000 * (lla + lb_lo) + 2 * lla * lb_lo - 1) / (2 * lla * lb_lo)
      let L' := L + (1000000000000 * w * 1000000000000) / lb_hi
      let c' := c + pop
      let condA : Bool := Nat.ble 1 w && Nat.ble w 16384 && Nat.ble (A + 1 + capN) 100000000 &&
        Nat.ble w capN && (Nat.ble G 0 || Nat.ble cap 0)
      let cond2 : Bool := Nat.blt (c' * 1000000000000) L
      let cond3 : Bool := Nat.blt (c * 1000000000000) U'
      let cond4 : Bool := Nat.blt (((U' - c * 1000000000000) * lha) ^ 2 * 1000 ^ 2)
        (2523 ^ 2 * A * (1000000000000 * 1000000000000) ^ 2)
      let st := step ((A, c, L, U, lla, lha, ok), (cap, bm)) (w, G)
      st.1.1 = A + w ∧ st.1.2.1 = c' ∧ st.1.2.2.1 = L' ∧ st.1.2.2.2.1 = U' ∧
      st.1.2.2.2.2.1 = lb_lo ∧ st.1.2.2.2.2.2.1 = lb_hi ∧
      st.2.1 = capN - w ∧ st.2.2 = bmN >>> w ∧
      st.1.2.2.2.2.2.2 = (ok && condA && cond2 && cond3 && cond4) := by
    intro A c L U lla lha cap bm ok w G
    dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let c0 : List (ℕ × ℕ) := [(7,999362), (15,0), (17,0), (31,0), (41,0), (48,0), (49,0), (56,0), (49,0), (49,0), (41,0), (33,0), (41,0), (24,0), (9,0), (16,0),
    (17,0), (16,0), (16,0), (25,0), (25,0), (16,0), (1,0), (8,0), (16,0), (25,0), (32,0), (34,0), (33,0), (8,0), (9,0), (24,0),
    (17,0), (17,0), (16,0), (25,0), (41,0), (34,0), (49,0), (42,0), (50,0), (51,0), (42,0), (42,0), (42,0), (58,0), (51,0), (51,0),
    (50,0), (60,0), (42,0), (59,0), (52,0), (51,0), (42,0), (43,0), (43,0), (43,0), (42,0), (43,0), (52,0), (51,0), (43,0), (52,0),
    (26,0), (26,0), (26,0), (34,0), (43,0), (60,0), (53,0), (43,0), (43,0), (52,0), (35,0), (35,0), (26,0), (9,0), (18,0), (26,0),
    (34,0), (35,0), (53,0), (43,0), (44,0), (35,0), (53,0), (44,0), (43,0), (53,0), (79,0), (70,0), (36,0), (44,0), (53,0), (53,0),
    (53,0), (53,0), (71,0), (89,0), (71,0), (45,0), (62,0), (45,0), (53,0), (54,0), (62,0), (72,0), (53,0), (81,0), (81,0), (63,0),
    (72,0), (54,0), (54,0), (36,0), (27,0), (27,0), (36,0), (36,0), (63,0), (73,0), (72,0), (82,0), (54,0), (64,0), (72,0), (46,0),
    (46,0), (54,0), (46,0), (54,0), (55,0), (55,0), (55,0), (55,0), (27,0), (28,0), (27,0), (28,0), (27,0), (37,0), (46,0), (54,0),
    (65,0), (73,0), (55,0), (74,0), (74,0), (55,0), (64,0), (83,0), (74,0), (74,0), (102,0), (93,0), (92,0), (93,0), (112,0), (111,0),
    (84,0), (103,0), (102,0), (122,0), (103,0), (84,0), (103,0), (94,0), (94,0), (84,0), (66,0), (76,0), (84,0), (76,0), (66,0), (66,0),
    (56,0), (67,0), (56,0), (38,0), (38,0), (38,0), (10,0), (28,0), (38,0), (47,0), (38,0), (47,0), (66,0), (67,0), (66,0), (57,0),
    (48,0), (66,0), (57,0), (57,0), (58,0), (76,0), (95,0), (95,0), (95,0), (68,0), (95,0), (124,0), (115,0), (96,0), (96,0), (105,0),
    (77,0), (68,0), (115,0), (106,0), (115,0), (97,0), (86,0), (68,0), (39,0), (48,0), (39,0), (58,0), (48,0), (58,0), (58,0), (68,0),
    (67,0), (97,0), (116,0), (88,0), (87,0), (87,0), (97,0), (117,0), (126,0), (117,0), (127,0), (146,0), (147,0), (156,0), (127,0), (127,0),
    (118,0), (118,0), (98,0), (88,0), (98,0), (108,0), (99,0), (69,0), (88,0), (108,0), (119,0), (118,0), (118,0), (99,0), (118,0), (119,0),
    (138,0), (157,0), (170,0), (119,0), (109,0), (80,0), (69,0), (80,0), (50,0), (49,0), (50,0), (50,0), (20,0), (30,0), (30,0), (69,0),
    (99,0), (110,0), (70,0), (79,0), (80,0), (70,0), (100,0), (109,0), (110,0), (100,0), (120,0), (110,0), (80,0), (91,0), (70,0), (80,0),
    (80,0), (100,0), (101,0), (90,0), (80,0), (91,0), (110,0), (121,0), (120,0), (141,0), (121,0), (161,0), (171,0), (132,0), (111,0), (151,0),
    (152,0), (142,0), (172,0), (182,0), (112,0), (172,0), (162,0), (144,0), (138,0), (188,0), (191,0), (163,0), (132,0), (143,0), (123,0), (142,0),
    (123,0), (133,0), (112,0), (133,0), (123,0), (143,0), (123,0), (133,0), (143,0), (154,0), (123,0), (154,0), (174,0), (185,0), (165,0), (123,0),
    (103,0), (83,0), (103,0), (144,0), (144,0), (144,0), (124,0), (104,0), (103,0), (154,0), (176,0), (176,0), (155,0), (165,0), (197,0), (166,0),
    (125,0), (124,0), (94,0), (114,0), (134,0), (115,0), (104,0), (73,0), (93,0), (83,0), (115,0), (104,0), (104,0), (125,0), (145,0), (105,0),
    (125,0), (114,0), (105,0), (83,0), (53,0), (52,0), (83,0), (84,0), (83,0), (94,0), (136,0), (146,0), (146,0), (136,0), (157,0), (157,0),
    (137,0), (157,0), (209,0), (231,0), (210,0), (179,0), (189,0), (210,0), (231,0), (190,0), (189,0), (200,0), (180,0), (158,0), (158,0), (169,0),
    (169,0), (148,0), (159,0), (200,0), (212,0), (201,0), (201,0), (243,0), (202,0), (191,0), (170,0), (159,0), (128,0), (148,0), (160,0), (149,0),
    (180,0), (192,0), (181,0), (159,0), (202,0), (171,0), (192,0), (139,0), (138,0), (118,0), (117,0), (139,0), (128,0), (160,0), (150,0), (150,0),
    (192,0), (160,0), (214,0), (225,0), (230,0), (220,0), (228,0), (276,0), (226,0), (236,0), (183,0), (225,0), (269,0), (226,0), (237,0), (237,0),
    (205,0), (194,0), (183,0), (194,0), (152,0), (172,0), (162,0), (162,0), (173,0), (184,0), (119,0), (151,0), (130,0), (141,0), (140,0), (163,0),
    (162,0), (163,0), (141,0), (130,0), (130,0), (141,0), (130,0), (173,0), (163,0), (195,0), (185,0), (185,0), (184,0), (196,0), (239,0), (218,0),
    (207,0), (152,0), (164,0), (141,0), (164,0), (185,0), (218,0), (218,0), (229,0), (229,0), (175,0), (175,0), (175,0), (186,0), (218,0), (208,0),
    (208,0), (186,0), (208,0), (154,0)]
  let c1 : List (ℕ × ℕ) := [(197,0), (219,0), (208,0), (186,0), (198,0), (165,0), (131,0), (187,0), (208,0), (220,0), (187,0), (242,0), (242,0), (267,0), (304,0), (266,0),
    (276,0), (262,0), (270,0), (306,0), (252,0), (228,0), (216,0), (258,0), (240,0), (282,0), (290,0), (294,0), (303,0), (233,0), (287,0), (278,0),
    (266,0), (255,0), (255,0), (233,0), (233,0), (211,0), (233,0), (322,0), (267,0), (234,0), (222,0), (179,0), (189,0), (211,0), (212,0), (234,0),
    (267,0), (245,0), (201,0), (212,0), (190,0), (200,0), (224,0), (223,0), (268,0), (268,0), (268,0), (213,0), (201,0), (201,0), (202,0), (224,0),
    (201,0), (135,0), (112,0), (123,0), (123,0), (157,0), (168,0), (179,0), (180,0), (146,0), (201,0), (180,0), (224,0), (236,0), (224,0), (270,0),
    (281,0), (236,0), (225,0), (303,0), (236,0), (237,0), (236,0), (225,0), (248,0), (259,0), (259,0), (248,0), (248,0), (271,0), (282,0), (259,0),
    (237,0), (237,0), (238,0), (214,0), (226,0), (260,0), (328,0), (271,0), (249,0), (261,0), (260,0), (215,0), (238,0), (249,0), (249,0), (216,0),
    (272,0), (227,0), (294,0), (318,0), (307,0), (318,0), (352,0), (329,0), (364,0), (330,0), (352,0), (308,0), (262,0), (273,0), (296,0), (262,0),
    (285,0), (273,0), (274,0), (240,0), (251,0), (307,0), (252,0), (228,0), (263,0), (274,0), (297,0), (263,0), (194,0), (160,0), (138,0), (194,0),
    (217,0), (206,0), (229,0), (229,0), (252,0), (320,0), (309,0), (276,0), (263,0), (287,0), (252,0), (230,0), (229,0), (298,0), (321,0), (345,0),
    (367,0), (334,0), (344,0), (322,0), (345,0), (334,0), (330,0), (312,0), (360,0), (360,0), (378,0), (379,0), (357,0), (369,0), (300,0), (323,0),
    (300,0), (381,0), (347,0), (381,0), (323,0), (347,0), (301,0), (301,0), (358,0), (329,0), (340,0), (390,0), (388,0), (313,0), (324,0), (313,0),
    (325,0), (302,0), (359,0), (302,0), (348,0), (302,0), (279,0), (336,0), (384,0), (372,0), (267,0), (268,0), (279,0), (291,0), (256,0), (325,0),
    (326,0), (373,0), (337,0), (292,0), (314,0), (327,0), (303,0), (268,0), (292,0), (291,0), (327,0), (257,0), (257,0), (350,0), (292,0), (269,0),
    (257,0), (233,0), (257,0), (246,0), (245,0), (234,0), (223,0), (327,0), (304,0), (281,0), (246,0), (281,0), (257,0), (270,0), (304,0), (282,0),
    (281,0), (269,0), (258,0), (270,0), (200,0), (234,0), (246,0), (270,0), (235,0), (235,0), (293,0), (282,0), (340,0), (294,0), (329,0), (353,0),
    (329,0), (341,0), (341,0), (388,0), (353,0), (376,0), (354,0), (365,0), (353,0), (377,0), (365,0), (389,0), (295,0), (283,0), (354,0), (295,0),
    (318,0), (378,0), (377,0), (390,0), (390,0), (366,0), (402,0), (366,0), (355,0), (343,0), (343,0), (343,0), (390,0), (379,0), (390,0), (344,0),
    (355,0), (356,0), (308,0), (308,0), (332,0), (391,0), (344,0), (462,0), (427,0), (465,0), (437,0), (445,0), (458,0), (415,0), (452,0), (416,0),
    (449,0), (432,0), (406,0), (402,0), (440,0), (476,0), (393,0), (429,0), (393,0), (369,0), (370,0), (334,0), (357,0), (370,0), (394,0), (369,0),
    (370,0), (382,0), (394,0), (358,0), (335,0), (310,0), (418,0), (478,0), (431,0), (454,0), (442,0), (402,0), (416,0), (414,0), (372,0), (420,0),
    (468,0), (426,0), (430,0), (438,0), (428,0), (420,0), (492,0), (468,0), (432,0), (456,0), (492,0), (468,0), (456,0), (397,0), (432,0), (481,0),
    (421,0), (469,0), (445,0), (469,0), (385,0), (433,0), (457,0), (434,0), (445,0), (458,0), (385,0), (362,0), (397,0), (314,0), (313,0), (290,0),
    (349,0), (374,0), (362,0), (326,0), (266,0), (265,0), (229,0), (206,0), (217,0), (229,0), (242,0), (253,0), (314,0), (290,0), (314,0), (302,0),
    (266,0), (314,0), (303,0), (326,0), (363,0), (326,0), (291,0), (314,0), (351,0), (327,0), (338,0), (303,0), (218,0), (182,0), (194,0), (242,0),
    (278,0), (351,0), (364,0), (351,0), (303,0), (255,0), (254,0), (267,0), (303,0), (352,0), (339,0), (413,0), (485,0), (497,0), (353,0), (315,0),
    (280,0), (303,0), (340,0), (401,0), (413,0), (389,0), (364,0), (389,0), (365,0), (353,0), (401,0), (425,0), (523,0), (487,0), (511,0), (536,0),
    (438,0), (427,0), (475,0), (511,0), (524,0), (451,0), (476,0), (451,0), (463,0), (488,0), (525,0), (502,0), (572,0), (476,0), (464,0), (501,0),
    (476,0), (452,0), (453,0), (488,0), (502,0), (501,0), (538,0), (477,0), (514,0), (502,0), (428,0), (417,0), (416,0), (526,0), (429,0), (441,0),
    (417,0), (380,0), (355,0), (393,0), (355,0), (380,0), (368,0), (368,0), (466,0), (381,0), (405,0), (466,0), (479,0), (540,0), (503,0), (471,0),
    (504,0), (470,0), (462,0), (490,0), (618,0), (501,0), (553,0), (504,0), (517,0), (595,0), (525,0), (493,0), (419,0), (431,0), (431,0), (456,0),
    (406,0), (419,0), (456,0), (432,0)]
  let c2 : List (ℕ × ℕ) := [(530,0), (506,0), (554,0), (506,0), (531,0), (531,0), (530,0), (556,0), (519,0), (531,0), (543,0), (569,0), (531,0), (544,0), (507,0), (507,0),
    (495,0), (578,0), (474,0), (408,0), (444,0), (490,0), (498,0), (542,0), (528,0), (598,0), (577,0), (483,0), (558,0), (607,0), (521,0), (472,0),
    (421,0), (422,0), (372,0), (335,0), (410,0), (397,0), (410,0), (397,0), (409,0), (435,0), (385,0), (422,0), (435,0), (509,0), (485,0), (485,0),
    (435,0), (460,0), (435,0), (547,0), (498,0), (522,0), (523,0), (547,0), (510,0), (536,0), (588,0), (556,0), (554,0), (655,0), (511,0), (598,0),
    (622,0), (600,0), (549,0), (561,0), (586,0), (499,0), (595,0), (628,0), (599,0), (512,0), (512,0), (537,0), (600,0), (549,0), (563,0), (500,0),
    (487,0), (450,0), (450,0), (413,0), (438,0), (387,0), (438,0), (463,0), (450,0), (438,0), (451,0), (451,0), (475,0), (489,0), (463,0), (605,0),
    (647,0), (601,0), (644,0), (586,0), (608,0), (612,0), (568,0), (576,0), (694,0), (578,0), (589,0), (590,0), (590,0), (641,0), (640,0), (641,0),
    (590,0), (603,0), (578,0), (541,0), (540,0), (591,0), (553,0), (625,0), (658,0), (617,0), (578,0), (601,0), (606,0), (694,0), (542,0), (554,0),
    (541,0), (441,0), (416,0), (403,0), (517,0), (504,0), (492,0), (554,0), (555,0), (504,0), (492,0), (492,0), (454,0), (392,0), (416,0), (379,0),
    (441,0), (379,0), (379,0), (391,0), (379,0), (416,0), (354,0), (341,0), (341,0), (316,0), (316,0), (278,0), (278,0), (265,0), (240,0), (228,0),
    (252,0), (279,0), (315,0), (316,0), (329,0), (341,0), (279,0), (215,0), (215,0), (265,0), (266,0), (329,0), (379,0), (379,0), (418,0), (455,0),
    (481,0), (494,0), (481,0), (519,0), (531,0), (456,0), (406,0), (392,0), (418,0), (469,0), (418,0), (393,0), (418,0), (393,0), (342,0), (317,0),
    (368,0), (380,0), (368,0), (342,0), (393,0), (470,0), (469,0), (406,0), (431,0), (394,0), (418,0), (457,0), (470,0), (507,0), (534,0), (558,0),
    (610,0), (660,0), (693,0), (679,0), (625,0), (736,0), (647,0), (610,0), (645,0), (618,0), (674,0), (688,0), (588,0), (572,0), (670,0), (606,0),
    (584,0), (582,0), (594,0), (562,0), (564,0), (636,0), (578,0), (636,0), (624,0), (622,0), (638,0), (592,0), (590,0), (648,0), (546,0), (580,0),
    (696,0), (698,0), (654,0), (672,0), (664,0), (680,0), (670,0), (684,0), (745,0), (678,0), (595,0), (588,0), (664,0), (608,0), (628,0), (632,0),
    (634,0), (606,0), (608,0), (604,0), (560,0), (598,0), (578,0), (462,0), (502,0), (492,0), (470,0), (534,0), (636,0), (580,0), (606,0), (572,0),
    (496,0), (572,0), (708,0), (749,0), (692,0), (731,0), (718,0), (731,0), (703,0), (630,0), (648,0), (650,0), (642,0), (598,0), (644,0), (780,0),
    (700,0), (694,0), (604,0), (591,0), (540,0), (526,0), (592,0), (540,0), (552,0), (540,0), (656,0), (682,0), (656,0), (656,0), (592,0), (604,0),
    (605,0), (644,0), (643,0), (580,0), (618,0), (515,0), (554,0), (528,0), (567,0), (605,0), (593,0), (605,0), (645,0), (593,0), (541,0), (490,0),
    (477,0), (477,0), (477,0), (529,0), (632,0), (606,0), (606,0), (710,0), (679,0), (752,0), (694,0), (788,0), (740,0), (762,0), (697,0), (724,0),
    (749,0), (754,0), (784,0), (685,0), (595,0), (607,0), (608,0), (582,0), (582,0), (479,0), (478,0), (505,0), (491,0), (453,0), (401,0), (402,0),
    (439,0), (479,0), (479,0), (479,0), (518,0), (544,0), (518,0), (505,0), (582,0), (609,0), (544,0), (428,0), (428,0), (466,0), (557,0), (557,0),
    (532,0), (518,0), (480,0), (519,0), (544,0), (558,0), (557,0), (610,0), (609,0), (597,0), (597,0), (558,0), (545,0), (610,0), (597,0), (610,0),
    (636,0), (623,0), (481,0), (533,0), (571,0), (533,0), (519,0), (429,0), (533,0), (623,0), (533,0), (624,0), (650,0), (753,0), (780,0), (742,0),
    (724,0), (710,0), (732,0), (760,0), (846,0), (755,0), (690,0), (741,0), (768,0), (782,0), (776,0), (708,0), (632,0), (564,0), (666,0), (702,0),
    (816,0), (802,0), (769,0), (639,0), (743,0), (729,0), (780,0), (842,0), (792,0), (731,0), (692,0), (639,0), (640,0), (717,0), (692,0), (744,0),
    (627,0), (588,0), (653,0), (509,0), (496,0), (536,0), (509,0), (419,0), (405,0), (431,0), (379,0), (379,0), (418,0), (431,0), (497,0), (588,0),
    (497,0), (444,0), (406,0), (366,0), (484,0), (523,0), (575,0), (550,0), (536,0), (575,0), (655,0), (654,0), (693,0), (642,0), (667,0), (655,0),
    (720,0), (733,0), (851,0), (760,0), (720,0), (747,0), (799,0), (760,0), (799,0), (826,0), (839,0), (852,0), (839,0), (708,0), (552,0), (577,0),
    (616,0), (617,0), (682,0), (734,0), (722,0), (735,0), (735,0), (814,0), (709,0), (748,0), (749,0), (774,0), (821,0), (887,0), (815,0), (840,0),
    (818,0), (840,0), (734,0), (834,0)]
  let c3 : List (ℕ × ℕ) := [(889,0), (749,0), (750,0), (763,0), (868,0), (802,0), (855,0), (803,0), (790,0), (724,0), (855,0), (738,0), (816,0), (711,0), (816,0), (804,0),
    (830,0), (698,0), (764,0), (845,0), (852,0), (814,0), (834,0), (840,0), (758,0), (718,0), (812,0), (834,0), (804,0), (760,0), (674,0), (658,0),
    (708,0), (776,0), (750,0), (724,0), (722,0), (820,0), (762,0), (792,0), (768,0), (858,0), (900,0), (788,0), (846,0), (826,0), (794,0), (928,0),
    (858,0), (833,0), (846,0), (873,0), (913,0), (873,0), (780,0), (807,0), (742,0), (793,0), (768,0), (821,0), (807,0), (834,0), (848,0), (781,0),
    (768,0), (848,0), (861,0), (715,0), (716,0), (795,0), (742,0), (729,0), (742,0), (875,0), (888,0), (663,0), (783,0), (769,0), (716,0), (677,0),
    (769,0), (690,0), (663,0), (597,0), (637,0), (598,0), (597,0), (716,0), (784,0), (717,0), (770,0), (783,0), (823,0), (771,0), (757,0), (783,0),
    (837,0), (824,0), (864,0), (850,0), (771,0), (851,0), (877,0), (878,0), (904,0), (825,0), (851,0), (869,0), (712,0), (756,0), (804,0), (894,0),
    (962,0), (897,0), (892,0), (939,0), (866,0), (870,0), (876,0), (838,0), (966,0), (917,0), (891,0), (868,0), (908,0), (850,0), (840,0), (870,0),
    (830,0), (910,0), (804,0), (882,0), (858,0), (788,0), (874,0), (828,0), (780,0), (848,0), (804,0), (834,0), (852,0), (760,0), (690,0), (630,0),
    (654,0), (704,0), (732,0), (730,0), (764,0), (780,0), (820,0), (824,0), (772,0), (780,0), (872,0), (900,0), (966,0), (959,0), (922,0), (896,0),
    (803,0), (829,0), (923,0), (870,0), (869,0), (910,0), (965,0), (936,0), (1003,0), (737,0), (723,0), (749,0), (723,0), (697,0), (643,0), (616,0),
    (522,0), (576,0), (710,0), (683,0), (737,0), (697,0), (763,0), (791,0), (737,0), (831,0), (697,0), (657,0), (617,0), (737,0), (671,0), (777,0),
    (791,0), (778,0), (698,0), (697,0), (644,0), (698,0), (671,0), (684,0), (765,0), (778,0), (712,0), (725,0), (738,0), (752,0), (845,0), (820,0),
    (832,0), (793,0), (658,0), (671,0), (645,0), (685,0), (699,0), (672,0), (739,0), (739,0), (779,0), (699,0), (753,0), (766,0), (713,0), (685,0),
    (565,0), (699,0), (713,0), (833,0), (848,0), (887,0), (808,0), (726,0), (794,0), (794,0), (794,0), (754,0), (901,0), (889,0), (888,0), (848,0),
    (714,0), (740,0), (876,0), (808,0), (794,0), (862,0), (930,0), (862,0), (930,0), (903,0), (822,0), (754,0), (742,0), (768,0), (809,0), (809,0),
    (822,0), (944,0), (850,0), (930,0), (877,0), (1038,0), (958,0), (1013,0), (998,0), (948,0), (1103,0), (918,0), (972,0), (999,0), (972,0), (864,0),
    (797,0), (797,0), (850,0), (892,0), (891,0), (1014,0), (1053,0), (973,0), (1014,0), (1000,0), (933,0), (1040,0), (960,0), (974,0), (987,0), (987,0),
    (982,0), (1086,0), (1003,0), (1041,0), (948,0), (1022,0), (1061,0), (1029,0), (1029,0), (893,0), (799,0), (704,0), (704,0), (678,0), (663,0), (637,0),
    (690,0), (718,0), (677,0), (597,0), (677,0), (758,0), (732,0), (691,0), (813,0), (800,0), (759,0), (718,0), (624,0), (583,0), (596,0), (637,0),
    (692,0), (759,0), (759,0), (814,0), (746,0), (787,0), (800,0), (895,0), (909,0), (950,0), (882,0), (936,0), (923,0), (963,0), (1018,0), (964,0),
    (964,0), (978,0), (910,0), (882,0), (910,0), (883,0), (937,0), (897,0), (883,0), (965,0), (910,0), (1019,0), (979,0), (1019,0), (911,0), (938,0),
    (1019,0), (1006,0), (993,0), (952,0), (1088,0), (1047,0), (1088,0), (1018,0), (1016,0), (1056,0), (1110,0), (906,0), (1018,0), (1134,0), (1044,0), (1034,0),
    (984,0), (1104,0), (1072,0), (1021,0), (1022,0), (1109,0), (1071,0), (1117,0), (1035,0), (1063,0), (1023,0), (1022,0), (1063,0), (886,0), (1077,0), (1064,0),
    (1007,0), (978,0), (984,0), (876,0), (870,0), (936,0), (1004,0), (1020,0), (960,0), (1000,0), (882,0), (810,0), (890,0), (942,0), (996,0), (970,0),
    (1062,0), (1100,0), (1078,0), (1050,0), (1052,0), (1054,0), (1010,0), (1110,0), (1121,0), (1038,0), (1111,0), (1131,0), (1093,0), (1053,0), (1094,0), (1066,0),
    (1012,0), (971,0), (999,0), (1067,0), (1080,0), (999,0), (1040,0), (1012,0), (1218,0), (999,0), (1056,0), (1126,0), (1038,0), (990,0), (956,0), (930,0),
    (1096,0), (1034,0), (1150,0), (1112,0), (978,0), (1020,0), (1026,0), (1020,0), (960,0), (900,0), (942,0), (1000,0), (968,0), (1062,0), (940,0), (956,0),
    (954,0), (928,0), (1008,0), (1064,0), (952,0), (984,0), (1020,0), (972,0), (918,0), (936,0), (948,0), (890,0), (1110,0), (1090,0), (1130,0), (1146,0),
    (1156,0), (1044,0), (1166,0), (1054,0), (1046,0), (838,0), (786,0), (950,0), (840,0), (912,0), (1114,0), (1110,0), (1134,0), (1130,0), (1054,0), (1046,0),
    (1060,0), (1124,0), (1036,0), (1050,0), (1010,0), (880,0), (860,0), (886,0), (984,0), (954,0), (926,0), (994,0), (1028,0), (1032,0), (1018,0), (938,0),
    (1030,0), (1026,0), (1004,0), (1092,0)]
  let c4 : List (ℕ × ℕ) := [(1134,0), (1030,0), (1014,0), (972,0), (1020,0), (1110,0), (1112,0), (1152,0), (1209,0), (1116,0), (1130,0), (1199,0), (1172,0), (1171,0), (1131,0), (1185,0),
    (1021,0), (938,0), (951,0), (938,0), (883,0), (1075,0), (1076,0), (1104,0), (1158,0), (1104,0), (1021,0), (1090,0), (1049,0), (1035,0), (1160,0), (1214,0),
    (1077,0), (1207,0), (1195,0), (1050,0), (1091,0), (1050,0), (898,0), (939,0), (870,0), (870,0), (802,0), (829,0), (815,0), (856,0), (871,0), (788,0),
    (677,0), (705,0), (788,0), (746,0), (816,0), (746,0), (691,0), (733,0), (719,0), (705,0), (692,0), (774,0), (816,0), (788,0), (788,0), (789,0),
    (816,0)]
  let c5 : List (ℕ × ℕ) := [(830,998501), (913,0), (968,0), (886,0), (899,0), (982,0), (955,0), (1080,0), (1176,0), (1011,0), (1065,0), (1232,0), (1108,0), (1135,0), (1177,0), (1150,0),
    (997,0), (1108,0), (1122,0), (1233,0), (1219,0), (1136,0), (1185,0), (1196,0), (1240,0), (1190,0), (1273,0), (1178,0), (1068,0), (1178,0), (1206,0), (1137,0),
    (1137,0), (1138,0), (1068,0), (971,0), (1068,0), (1109,0), (999,0), (1096,0), (1166,0), (1013,0), (1124,0), (1083,0), (1068,0), (958,0), (958,0), (902,0),
    (861,0), (875,0), (791,0), (903,0), (778,0), (777,0), (847,0), (861,0), (848,0), (764,0), (653,0), (625,0), (653,0), (764,0), (778,0), (709,0),
    (680,0), (640,0), (694,0), (695,0), (709,0), (764,0), (806,0), (834,0), (723,0), (695,0), (695,0), (654,0), (778,0), (821,0), (875,0), (696,0),
    (695,0), (668,0), (751,0), (876,0), (959,0), (932,0), (849,0), (876,0), (863,0), (793,0), (849,0), (765,0), (751,0), (821,0), (682,0), (613,0),
    (682,0), (807,0), (779,0), (835,0), (947,0), (988,0), (1003,0), (974,0), (961,0), (780,0), (933,0), (891,0), (891,0), (934,0), (947,0), (947,0),
    (1003,0), (1031,0), (1017,0), (1059,0), (1156,0), (1129,0), (1217,0), (1290,0), (1250,0), (1316,0), (1227,0), (1338,0), (1200,0), (1157,0), (1213,0), (1060,0),
    (1088,0), (1046,0), (963,0), (990,0), (1005,0), (1144,0), (1116,0), (1144,0), (1130,0), (1242,0), (1242,0), (1284,0), (1229,0), (1145,0), (1131,0), (1075,0),
    (1117,0), (1131,0), (1019,0), (1048,0), (908,0), (1047,0), (950,0), (922,0), (922,0), (1020,0), (1062,0), (1006,0), (964,0), (964,0), (1048,0), (1034,0),
    (1077,0), (1202,0), (1132,0), (1188,0), (1172,0), (1170,0), (1244,0), (1240,0), (1236,0), (1230,0), (1170,0), (1238,0), (1356,0), (1279,0), (1275,0), (1274,0),
    (1206,0), (1122,0), (970,0), (990,0), (998,0), (984,0), (930,0), (868,0), (950,0), (940,0), (872,0), (850,0), (888,0), (854,0), (844,0), (876,0),
    (840,0), (800,0), (760,0), (866,0), (922,0), (912,0), (926,0), (870,0), (960,0), (958,0), (966,0), (1058,0), (1068,0), (1192,0), (1196,0), (1290,0),
    (1372,0), (1292,0), (1290,0), (1230,0), (1096,0), (1100,0), (1164,0), (1026,0), (1146,0), (1024,0), (1104,0), (1248,0), (1224,0), (1286,0), (1204,0), (1224,0),
    (1242,0), (1262,0), (1290,0), (1222,0), (1326,0), (1369,0), (1180,0), (1067,0), (1109,0), (1124,0), (1207,0), (1194,0), (1152,0), (1082,0), (1152,0), (1082,0),
    (1194,0), (1222,0), (1279,0), (1391,0), (1237,0), (1209,0), (1096,0), (1223,0), (1195,0), (1293,0), (1333,0), (1395,0), (1336,0), (1350,0), (1336,0), (1181,0),
    (1194,0), (1212,0), (1244,0), (1104,0), (1120,0), (1080,0), (1218,0), (1244,0), (1308,0), (1320,0), (1320,0), (1390,0), (1242,0), (1320,0), (1346,0), (1264,0),
    (1206,0), (1094,0), (1150,0), (1206,0), (1260,0), (1338,0), (1362,0), (1340,0), (1314,0), (1396,0), (1366,0), (1367,0), (1361,0), (1380,0), (1389,0), (1325,0),
    (1381,0), (1340,0), (1331,0), (1352,0), (1434,0), (1340,0), (1269,0), (1256,0), (1325,0), (1312,0), (1129,0), (1291,0), (1320,0), (1420,0), (1326,0), (1434,0),
    (1365,0), (1299,0), (1242,0), (1284,0), (1327,0), (1172,0), (1257,0), (1257,0), (1256,0), (1271,0), (1314,0), (1420,0), (1391,0), (1356,0), (1314,0), (1200,0),
    (1173,0), (1117,0), (1144,0), (1145,0), (1173,0), (1088,0), (1244,0), (1131,0), (1173,0), (1117,0), (1215,0), (1146,0), (1201,0), (1230,0), (1174,0), (1188,0),
    (1174,0), (1202,0), (1202,0), (1189,0), (1089,0), (1075,0), (1146,0), (1146,0), (1146,0), (1273,0), (1373,0), (1359,0), (1415,0), (1231,0), (1274,0), (1331,0),
    (1260,0), (1175,0), (1218,0), (1302,0), (1133,0), (1147,0), (1218,0), (1317,0), (1285,0), (1152,0), (1240,0), (1304,0), (1354,0), (1398,0), (1475,0), (1318,0),
    (1417,0), (1361,0), (1375,0), (1376,0), (1515,0), (1276,0), (1149,0), (1162,0), (1049,0), (1036,0), (1006,0), (1050,0), (922,0), (1035,0), (1064,0), (1049,0),
    (1248,0), (1234,0), (1121,0), (1078,0), (1249,0), (1248,0), (1306,0), (1433,0), (1396,0), (1434,0), (1484,0), (1420,0), (1405,0), (1391,0), (1349,0), (1420,0),
    (1476,0), (1406,0), (1489,0), (1437,0), (1323,0), (1356,0), (1396,0), (1530,0), (1398,0), (1358,0), (1302,0), (1378,0), (1272,0), (1220,0), (1428,0), (1468,0),
    (1474,0), (1450,0), (1462,0), (1480,0), (1323,0), (1422,0), (1411,0), (1452,0), (1360,0), (1260,0), (1446,0), (1442,0), (1468,0), (1326,0), (1338,0), (1268,0),
    (1182,0), (1186,0), (1164,0), (1190,0), (1278,0), (1368,0), (1326,0), (1336,0), (1248,0), (1100,0), (1032,0), (942,0), (1110,0), (978,0), (1030,0), (948,0),
    (962,0), (952,0), (870,0), (876,0), (1056,0), (974,0), (972,0), (1002,0), (1020,0), (1080,0), (1096,0), (1256,0), (1086,0), (1068,0), (1120,0), (1214,0),
    (1242,0), (1180,0), (1386,0), (1508,0), (1504,0), (1416,0), (1410,0), (1380,0), (1374,0), (1452,0), (1464,0), (1557,0), (1427,0), (1412,0), (1460,0), (1430,0),
    (1516,0), (1478,0), (1549,0), (1427,0), (1380,0), (1360,0), (1334,0), (1366,0), (1584,0), (1454,0), (1420,0), (1386,0), (1592,0), (1456,0), (1428,0), (1514,0),
    (1514,0), (1528,0), (1514,0), (1528,0)]
  let c6 : List (ℕ × ℕ) := [(1457,0), (1515,0), (1386,0), (1357,0), (1329,0), (1286,0), (1229,0), (1272,0), (1401,0), (1158,0), (1086,0), (1086,0), (1173,0), (1215,0), (1115,0), (1158,0),
    (1044,0), (1044,0), (1115,0), (1315,0), (1488,0), (1415,0), (1445,0), (1430,0), (1317,0), (1430,0), (1302,0), (1130,0), (1188,0), (1216,0), (1159,0), (1245,0),
    (1188,0), (1231,0), (1202,0), (1216,0), (1146,0), (1273,0), (1332,0), (1388,0), (1389,0), (1360,0), (1432,0), (1533,0), (1564,0), (1543,0), (1318,0), (1303,0),
    (1203,0), (1246,0), (1275,0), (1189,0), (1318,0), (1276,0), (1117,0), (1261,0), (1261,0), (1147,0), (1261,0), (1390,0), (1419,0), (1405,0), (1304,0), (1290,0),
    (1190,0), (1262,0), (1133,0), (1118,0), (1190,0), (1405,0), (1477,0), (1492,0), (1291,0), (1333,0), (1377,0), (1449,0), (1463,0), (1554,0), (1588,0), (1564,0),
    (1392,0), (1349,0), (1478,0), (1421,0), (1320,0), (1321,0), (1363,0), (1321,0), (1350,0), (1320,0), (1364,0), (1422,0), (1507,0), (1606,0), (1568,0), (1522,0),
    (1479,0), (1494,0), (1566,0), (1537,0), (1494,0), (1336,0), (1336,0), (1480,0), (1322,0), (1308,0), (1365,0), (1437,0), (1222,0), (1236,0), (1164,0), (1308,0),
    (1280,0), (1294,0), (1193,0), (1179,0), (1179,0), (1165,0), (1107,0), (1136,0), (1021,0), (1078,0), (1208,0), (1208,0), (1094,0), (1122,0), (1093,0), (1079,0),
    (1194,0), (1179,0), (1367,0), (1410,0), (1396,0), (1496,0), (1468,0), (1425,0), (1367,0), (1266,0), (1109,0), (979,0), (964,0), (907,0), (1008,0), (892,0),
    (936,0), (936,0), (950,0), (1037,0), (1008,0), (979,0), (878,0), (879,0), (1037,0), (1008,0), (1037,0), (1037,0), (993,0), (1095,0), (1109,0), (1152,0),
    (1153,0), (1196,0), (1167,0), (1066,0), (1138,0), (1153,0), (1023,0), (994,0), (1023,0), (1124,0), (1110,0), (1110,0), (1196,0), (1110,0), (1023,0), (1283,0),
    (1269,0), (1211,0), (1167,0), (1111,0), (1139,0), (1225,0), (1283,0), (1255,0), (1413,0), (1341,0), (1356,0), (1313,0), (1356,0), (1327,0), (1154,0), (1096,0),
    (1111,0), (1140,0), (1125,0), (1226,0), (1342,0), (1357,0), (1399,0), (1429,0), (1487,0), (1573,0), (1530,0), (1587,0), (1358,0), (1299,0), (1126,0), (1126,0),
    (1112,0), (1126,0), (1242,0), (1256,0), (1314,0), (1343,0), (1257,0), (1285,0), (1257,0), (1357,0), (1300,0), (1445,0), (1473,0), (1517,0), (1546,0), (1517,0),
    (1474,0), (1503,0), (1618,0), (1542,0), (1638,0), (1642,0), (1682,0), (1605,0), (1593,0), (1588,0), (1710,0), (1550,0), (1584,0), (1662,0), (1626,0), (1704,0),
    (1566,0), (1570,0), (1490,0), (1524,0), (1468,0), (1530,0), (1506,0), (1644,0), (1702,0), (1621,0), (1606,0), (1549,0), (1519,0), (1636,0), (1650,0), (1613,0),
    (1560,0), (1476,0), (1410,0), (1584,0), (1582,0), (1610,0), (1642,0), (1580,0), (1380,0), (1378,0), (1310,0), (1342,0), (1392,0), (1464,0), (1526,0), (1546,0),
    (1538,0), (1384,0), (1412,0), (1354,0), (1394,0), (1248,0), (1212,0), (1242,0), (1350,0), (1366,0), (1428,0), (1406,0), (1260,0), (1320,0), (1386,0), (1488,0),
    (1482,0), (1410,0), (1390,0), (1554,0), (1548,0), (1532,0), (1780,0), (1634,0), (1552,0), (1552,0), (1378,0), (1306,0), (1364,0), (1364,0), (1465,0), (1524,0),
    (1567,0), (1626,0), (1509,0), (1568,0), (1509,0), (1524,0), (1568,0), (1583,0), (1553,0), (1618,0), (1574,0)]
  let c7 : List (ℕ × ℕ) := [(1728,999231), (1678,0), (1592,0), (1630,0), (1344,0), (1464,0), (1482,0), (1580,0), (1404,0), (1354,0), (1332,0), (1452,0), (1406,0), (1354,0), (1338,0), (1304,0),
    (1504,0), (1442,0), (1372,0), (1386,0), (1400,0), (1452,0), (1192,0), (1202,0), (1224,0), (1212,0), (1344,0), (1326,0), (1428,0), (1336,0), (1254,0), (1466,0),
    (1354,0), (1416,0), (1548,0), (1502,0), (1600,0), (1656,0), (1700,0), (1570,0), (1490,0), (1504,0), (1538,0), (1458,0), (1342,0), (1398,0), (1484,0), (1456,0),
    (1358,0), (1332,0), (1410,0), (1560,0), (1618,0), (1710,0), (1542,0), (1622,0), (1650,0), (1732,0), (1686,0), (1610,0), (1548,0), (1624,0), (1602,0), (1656,0),
    (1790,0), (1734,0), (1768,0), (1662,0), (1670,0), (1600,0), (1548,0), (1572,0), (1604,0), (1584,0), (1678,0), (1722,0), (1712,0), (1530,0), (1650,0), (1638,0),
    (1680,0), (1710,0), (1698,0), (1644,0), (1548,0), (1612,0), (1626,0), (1650,0), (1722,0), (1596,0), (1680,0), (1652,0), (1542,0), (1578,0), (1368,0), (1504,0),
    (1496,0), (1602,0), (1554,0), (1564,0), (1604,0), (1506,0), (1362,0), (1182,0), (1210,0), (1286,0), (1242,0), (1210,0), (1290,0), (1398,0), (1502,0), (1450,0),
    (1428,0), (1452,0), (1358,0), (1476,0), (1408,0), (1340,0), (1356,0), (1374,0), (1428,0), (1578,0), (1494,0), (1518,0), (1542,0), (1462,0), (1446,0), (1500,0),
    (1310,0), (1464,0), (1426,0), (1568,0), (1854,0), (1745,0), (1765,0), (1750,0), (1670,0), (1632,0), (1456,0), (1584,0), (1530,0), (1770,0), (1764,0), (1862,0),
    (1725,0), (1755,0), (1624,0), (1696,0), (1697,0), (1711,0), (1750,0), (1878,0), (1756,0), (1640,0), (1722,0), (1768,0), (1758,0), (1876,0), (1742,0), (1800,0),
    (1812,0), (1832,0), (1713,0), (1640,0), (1668,0), (1699,0), (1698,0), (1678,0), (1676,0), (1708,0), (1680,0), (1596,0), (1530,0), (1512,0), (1314,0), (1254,0),
    (1254,0), (1206,0), (1202,0), (1272,0), (1300,0), (1370,0), (1408,0), (1664,0), (1756,0), (1682,0), (1668,0), (1588,0), (1650,0), (1646,0), (1678,0), (1766,0),
    (1656,0), (1578,0), (1476,0), (1582,0), (1508,0), (1672,0), (1670,0), (1518,0), (1480,0), (1644,0), (1676,0), (1740,0), (1882,0), (1812,0), (1887,0), (1775,0),
    (1775,0), (1643,0), (1658,0), (1804,0), (1732,0), (1541,0), (1628,0), (1702,0), (1717,0), (1644,0), (1571,0), (1629,0), (1717,0), (1688,0), (1424,0), (1541,0),
    (1425,0), (1512,0), (1439,0), (1453,0), (1483,0), (1380,0), (1454,0), (1527,0), (1469,0), (1468,0), (1631,0), (1615,0), (1616,0), (1674,0), (1675,0), (1557,0),
    (1602,0), (1439,0), (1470,0), (1454,0), (1381,0), (1573,0), (1631,0), (1528,0), (1514,0), (1602,0), (1602,0), (1763,0), (1749,0), (1647,0), (1470,0), (1602,0),
    (1735,0), (1720,0), (1617,0), (1677,0), (1661,0), (1706,0), (1544,0), (1456,0), (1382,0), (1486,0), (1544,0), (1559,0), (1604,0), (1647,0), (1677,0), (1721,0),
    (1516,0), (1574,0), (1618,0), (1604,0), (1501,0), (1501,0), (1442,0), (1472,0), (1413,0), (1354,0), (1207,0), (1442,0), (1354,0), (1325,0), (1413,0), (1443,0),
    (1383,0), (1458,0), (1413,0), (1473,0), (1648,0), (1532,0), (1531,0), (1546,0), (1606,0), (1649,0), (1546,0), (1753,0), (1679,0), (1591,0), (1473,0), (1576,0),
    (1547,0), (1341,0), (1399,0), (1429,0), (1430,0), (1385,0), (1429,0), (1385,0), (1297,0), (1311,0), (1430,0), (1591,0), (1533,0), (1459,0), (1312,0), (1297,0),
    (1401,0), (1356,0), (1415,0), (1386,0), (1356,0), (1474,0), (1416,0), (1577,0), (1549,0), (1489,0), (1401,0), (1460,0), (1534,0), (1548,0), (1667,0), (1372,0),
    (1298,0), (1357,0), (1283,0), (1298,0), (1519,0), (1711,0), (1638,0), (1505,0), (1770,0), (1801,0), (1623,0), (1638,0), (1549,0), (1653,0), (1535,0), (1520,0),
    (1476,0), (1476,0), (1491,0), (1284,0), (1476,0), (1329,0), (1329,0), (1432,0), (1461,0), (1477,0), (1344,0), (1314,0), (1447,0), (1535,0), (1521,0), (1462,0),
    (1359,0), (1447,0), (1448,0), (1477,0), (1477,0), (1477,0), (1522,0), (1624,0), (1744,0), (1669,0), (1891,0), (1965,0), (1936,0), (1891,0), (1936,0), (1847,0),
    (1774,0), (1921,0), (1921,0), (1907,0), (1907,0), (1833,0), (1700,0), (1715,0), (1597,0), (1671,0), (1641,0), (1611,0), (1701,0), (1819,0), (1848,0), (1657,0),
    (1612,0), (1568,0), (1700,0), (1642,0), (1568,0), (1509,0), (1657,0), (1864,0), (1893,0), (1791,0), (1657,0), (1642,0), (1732,0), (1701,0), (1747,0), (1805,0),
    (1924,0), (1909,0), (1924,0), (1880,0), (1879,0), (1800,0), (1884,0), (1978,0), (1716,0), (1892,0), (1950,0), (2017,0), (1763,0), (1629,0), (1762,0), (1851,0),
    (1733,0), (1822,0), (1748,0), (1762,0), (1822,0), (1823,0), (1837,0), (1970,0), (1941,0), (1950,0), (1950,0), (1872,0), (1968,0), (2025,0), (1883,0), (1914,0),
    (1876,0), (1932,0), (1862,0), (1828,0), (1764,0), (1568,0), (1680,0), (1908,0), (1750,0), (1928,0), (2094,0), (1883,0), (1913,0), (2024,0), (1995,0), (1795,0),
    (1632,0), (1750,0), (1750,0), (1988,0), (1870,0), (1780,0), (1854,0), (1677,0), (1796,0), (1721,0), (1573,0), (1677,0), (1617,0), (1692,0), (1841,0), (1870,0),
    (1781,0), (1841,0), (1885,0), (1796,0), (1826,0), (1885,0), (1708,0), (1796,0), (1664,0), (1722,0), (1708,0), (1797,0), (1930,0), (1649,0), (1515,0), (1604,0),
    (1634,0), (1589,0), (1545,0), (1560,0)]
  let c8 : List (ℕ × ℕ) := [(1723,0), (1693,0), (1827,0), (1872,0), (1754,0), (1904,0), (1892,0), (1824,0), (1920,0), (1834,0), (1802,0), (1698,0), (1594,0), (1596,0), (1854,0), (1946,0),
    (1906,0), (1790,0), (1584,0), (1596,0), (1434,0), (1392,0), (1378,0), (1514,0), (1326,0), (1452,0), (1648,0), (1574,0), (1518,0), (1470,0), (1500,0), (1488,0),
    (1386,0), (1654,0), (1622,0), (1728,0), (1650,0), (1762,0), (1742,0), (1522,0), (1494,0), (1752,0), (1778,0), (1674,0), (1726,0), (1844,0), (1942,0), (1968,0),
    (1928,0), (1884,0), (1918,0), (1932,0), (1860,0), (2078,0), (1986,0), (2046,0), (2096,0), (1921,0), (2097,0), (2043,0), (2059,0), (1974,0), (2000,0), (2136,0),
    (2018,0), (1981,0), (1966,0), (2007,0), (1932,0), (2006,0), (1932,0), (2130,0), (2016,0), (2140,0), (2018,0), (1982,0), (1924,0), (2092,0), (2079,0), (1878,0),
    (1923,0), (1893,0), (1819,0), (1878,0), (2057,0), (1924,0), (1774,0), (1655,0), (1625,0), (1715,0), (1864,0), (1864,0), (1849,0), (1998,0), (1954,0), (1894,0),
    (1805,0), (1880,0), (1819,0), (1835,0), (1954,0), (1970,0), (2088,0), (2015,0), (1805,0), (1850,0), (1940,0), (1925,0), (1940,0)]
  let c9 : List (ℕ × ℕ) := [(2015,998417), (2015,0), (2027,0), (2148,0), (2064,0), (2046,0), (2080,0), (2082,0), (2136,0), (2046,0), (1941,0), (2001,0), (1807,0), (1881,0), (1941,0), (1822,0),
    (1807,0), (1837,0), (1778,0), (1643,0), (1687,0), (1614,0), (1673,0), (1807,0), (1733,0), (1718,0), (1673,0), (1584,0), (1494,0), (1659,0), (1584,0), (1584,0),
    (1464,0), (1450,0), (1599,0), (1584,0), (1375,0), (1270,0), (1241,0), (1330,0), (1390,0), (1524,0), (1510,0), (1615,0), (1704,0), (1808,0), (1779,0), (1869,0),
    (1794,0), (1795,0), (1764,0), (1929,0), (2048,0), (2064,0), (2049,0), (2138,0), (1945,0), (1675,0), (1660,0), (1720,0), (1810,0), (1766,0), (1869,0), (1930,0),
    (1781,0), (1795,0), (1900,0), (2035,0), (2080,0), (2005,0), (2035,0), (1901,0), (1915,0), (2081,0), (2005,0), (2021,0), (2035,0), (1827,0), (1886,0), (1766,0),
    (1767,0), (1811,0), (1767,0), (1737,0), (1782,0), (1961,0), (2051,0), (2112,0), (1962,0), (1947,0), (1707,0), (1842,0), (2142,0), (1932,0), (1947,0), (2142,0),
    (2173,0), (2067,0), (2082,0), (1918,0), (1993,0), (2083,0), (2127,0), (2143,0), (2059,0), (2120,0), (2070,0), (1942,0), (1826,0), (1672,0), (1772,0), (1876,0),
    (1736,0), (1684,0), (1572,0), (1638,0), (1644,0), (1538,0), (1498,0), (1532,0), (1548,0), (1626,0), (1530,0), (1554,0), (1660,0), (1542,0), (1518,0), (1590,0),
    (1494,0), (1508,0), (1344,0), (1278,0), (1198,0), (1218,0), (1362,0), (1440,0), (1448,0), (1504,0), (1448,0), (1428,0), (1506,0), (1458,0), (1462,0), (1556,0),
    (1602,0), (1590,0), (1602,0), (1366,0), (1434,0), (1514,0), (1522,0), (1404,0), (1386,0), (1458,0), (1422,0), (1542,0), (1556,0), (1486,0), (1358,0), (1206,0),
    (1260,0), (1380,0), (1560,0), (1396,0), (1446,0), (1440,0), (1430,0), (1422,0), (1258,0), (1214,0), (1384,0), (1454,0), (1516,0), (1406,0), (1456,0), (1680,0),
    (1790,0), (1858,0), (1736,0), (1744,0), (1572,0), (1574,0), (1528,0), (1520,0), (1488,0), (1470,0), (1618,0), (1700,0), (1624,0), (1758,0), (1508,0), (1564,0),
    (1562,0), (1548,0), (1626,0), (1672,0), (1802,0), (1888,0), (1794,0), (1788,0), (1608,0), (1554,0), (1640,0), (1780,0), (1704,0), (1676,0), (1750,0), (1886,0),
    (1914,0), (2098,0), (2282,0), (2182,0), (2121,0), (2105,0), (2038,0), (1908,0), (1974,0), (2046,0), (2036,0), (1806,0), (1980,0), (2002,0), (1998,0), (1962,0),
    (1782,0), (1800,0), (1838,0), (1962,0), (1914,0), (1792,0), (1964,0), (1918,0), (1742,0), (1626,0), (1794,0), (1806,0), (1740,0), (1530,0), (1488,0), (1456,0),
    (1616,0), (1560,0), (1734,0), (1696,0), (1772,0), (1632,0), (1594,0), (1526,0), (1596,0), (1668,0), (1620,0), (1500,0), (1590,0), (1384,0), (1310,0), (1296,0),
    (1300,0), (1344,0), (1272,0), (1086,0), (1050,0), (1308,0), (1326,0), (1230,0), (1088,0), (1246,0), (1392,0), (1304,0), (1284,0), (1254,0), (1378,0), (1532,0),
    (1468,0), (1580,0), (1672,0), (1632,0), (1668,0), (1608,0), (1710,0), (1782,0), (1728,0), (1964,0), (1990,0), (1988,0), (2262,0), (2273,0), (2231,0), (2186,0),
    (2035,0), (2201,0), (2216,0), (2186,0), (2036,0), (2035,0), (1885,0), (2141,0), (1991,0), (1975,0), (1960,0), (2112,0), (2096,0), (2006,0), (1885,0), (1946,0),
    (1886,0), (1810,0), (1689,0), (1554,0), (1449,0), (1553,0), (1675,0), (1629,0), (1735,0), (1615,0), (1433,0), (1464,0), (1373,0), (1358,0), (1283,0), (1418,0),
    (1479,0), (1464,0), (1313,0), (1328,0), (1343,0), (1193,0), (1298,0), (1388,0), (1374,0), (1434,0), (1373,0), (1284,0), (1388,0), (1480,0), (1434,0), (1585,0),
    (1525,0), (1600,0), (1434,0), (1420,0), (1328,0), (1404,0), (1344,0), (1269,0), (1268,0), (1254,0), (1223,0), (1298,0), (1269,0), (1435,0), (1525,0), (1420,0),
    (1298,0), (1194,0), (1178,0), (1253,0), (1299,0), (1435,0), (1435,0), (1541,0), (1465,0), (1405,0), (1541,0), (1571,0), (1692,0), (1873,0), (1798,0), (2025,0),
    (1979,0), (2116,0), (1995,0), (2070,0), (2221,0), (2312,0), (2267,0), (2237,0), (2304,0), (2336,0), (2087,0), (2176,0), (2283,0), (2132,0), (2116,0), (1981,0),
    (1860,0), (1587,0), (1512,0), (1528,0), (1678,0), (1769,0), (1663,0), (1588,0), (1679,0), (1739,0), (1739,0), (1543,0), (1679,0), (1709,0), (1860,0), (1785,0),
    (1997,0), (2299,0), (2103,0), (1997,0), (1982,0), (1967,0), (2012,0), (2118,0), (1967,0), (2119,0), (2164,0), (2330,0), (2334,0), (2342,0), (2149,0), (2301,0),
    (2043,0), (2241,0), (2210,0), (2225,0), (2270,0), (2313,0), (2106,0), (2112,0), (1920,0), (1902,0), (2064,0), (1940,0), (1980,0), (2146,0), (2184,0), (2292,0),
    (2360,0), (2170,0), (2072,0), (1950,0), (2032,0), (2016,0), (2090,0), (2460,0), (2265,0), (2151,0), (2227,0), (2182,0), (2046,0), (2030,0), (2106,0), (2122,0),
    (2212,0), (2092,0), (2121,0), (2243,0), (2228,0), (2031,0), (2107,0), (1880,0), (1910,0), (2092,0), (2092,0), (2031,0), (2168,0), (2123,0), (1941,0), (2183,0),
    (2107,0), (2245,0), (2335,0), (2232,0), (2236,0), (2264,0), (2380,0), (2166,0), (2240,0), (2376,0), (2298,0), (2322,0), (2226,0), (2250,0), (2202,0), (2118,0),
    (2280,0), (2254,0), (2346,0), (2310,0), (2268,0), (2240,0), (2304,0), (2392,0), (2390,0), (2337,0), (2246,0), (2262,0), (2216,0), (2171,0), (2277,0), (2368,0),
    (2111,0), (2368,0), (2353,0), (2165,0)]
  let c10 : List (ℕ × ℕ) := [(2204,0), (2230,0), (2330,0), (2475,0), (2323,0), (2157,0), (2223,0), (2280,0), (2358,0), (2449,0), (2264,0), (2381,0), (2280,0), (2320,0), (2210,0), (2106,0),
    (2214,0), (2262,0), (2230,0), (2154,0), (2192,0), (2050,0), (2094,0), (1968,0), (1926,0), (1904,0), (2190,0), (2166,0), (2224,0), (2286,0), (2426,0), (2414,0),
    (2342,0), (2310,0), (2387,0), (2395,0), (2192,0), (2388,0), (2350,0), (2505,0), (2281,0), (2266,0), (2129,0), (2038,0), (2175,0), (2144,0)]
  let c11 : List (ℕ × ℕ) := [(1826,999400), (1916,0), (2038,0), (1947,0), (1735,0), (2023,0), (1977,0), (2008,0), (1963,0), (2084,0), (2070,0), (2023,0), (1963,0), (2115,0), (2054,0), (2192,0),
    (2084,0), (2161,0), (2192,0), (2359,0), (2318,0), (2302,0), (2262,0), (2066,0), (2130,0), (2196,0), (2158,0), (2412,0), (2210,0), (2284,0), (2322,0), (2394,0),
    (2390,0), (2470,0), (2378,0), (2256,0), (2202,0), (2134,0), (2186,0), (2278,0), (2240,0), (2146,0), (2208,0), (2186,0), (2082,0), (2100,0), (2038,0), (2154,0),
    (2312,0), (2266,0), (2184,0), (2004,0), (2066,0), (2244,0), (2172,0), (2460,0), (2473,0), (2469,0), (2347,0), (2393,0), (2469,0), (2302,0), (2164,0), (2013,0),
    (2012,0), (2027,0), (2104,0), (2165,0), (2074,0), (1997,0), (2165,0), (2135,0), (2073,0), (2227,0), (2257,0), (2256,0), (2388,0), (2382,0), (2496,0), (2480,0),
    (2379,0), (2365,0), (2181,0), (2379,0), (2426,0), (2440,0), (2352,0), (2298,0), (2384,0), (2332,0), (2460,0), (2348,0), (2356,0), (2246,0), (2256,0), (2250,0),
    (2172,0), (2292,0), (2394,0), (2466,0), (2224,0), (2304,0), (2190,0), (2342,0), (2448,0), (2412,0), (2428,0), (2586,0), (2290,0), (2367,0), (2473,0), (2413,0),
    (2306,0), (2455,0), (2448,0), (2520,0), (2478,0), (2496,0), (2340,0), (2616,0), (2410,0), (2353,0), (2398,0), (2597,0), (2322,0), (2322,0), (2384,0), (2200,0),
    (2139,0), (2048,0), (1986,0), (2078,0), (1972,0), (1986,0), (1941,0), (2048,0), (2017,0), (2140,0), (2033,0), (2063,0), (1972,0), (2094,0), (1972,0), (2018,0),
    (2171,0), (2079,0), (1834,0), (1789,0), (2034,0), (2140,0), (1957,0), (2034,0), (1850,0), (2018,0), (1973,0), (2110,0), (1973,0), (1881,0), (1774,0), (1866,0),
    (1759,0), (1697,0), (1836,0), (1728,0), (1698,0), (1576,0), (1499,0), (1652,0), (1652,0), (1545,0), (1560,0), (1637,0), (1499,0), (1592,0), (1942,0), (1852,0),
    (1713,0), (1607,0), (1729,0), (1836,0), (1867,0), (1821,0), (1806,0), (1775,0), (1714,0), (1744,0), (1592,0), (1668,0), (1561,0), (1516,0), (1469,0), (1576,0),
    (1485,0), (1500,0), (1470,0), (1393,0), (1393,0), (1439,0), (1515,0), (1653,0), (1562,0), (1562,0), (1653,0), (1699,0), (1838,0), (1883,0), (1960,0), (2082,0),
    (2098,0), (2067,0), (1975,0), (2022,0), (2190,0), (2297,0), (2435,0), (2496,0), (2481,0), (2558,0), (2466,0), (2559,0), (2558,0), (2479,0), (2612,0), (2538,0),
    (2496,0), (2622,0), (2527,0), (2541,0), (2562,0), (2558,0), (2280,0), (2146,0), (2166,0), (2130,0), (2228,0), (2206,0), (2310,0), (2346,0), (2318,0), (2190,0),
    (2194,0), (2498,0), (2554,0), (2568,0), (2576,0), (2596,0), (2579,0), (2515,0), (2361,0), (2484,0), (2484,0), (2439,0), (2285,0), (2208,0), (2224,0), (2163,0),
    (2208,0), (2332,0), (2163,0), (2132,0), (2285,0), (2439,0), (2255,0), (2133,0), (2255,0), (2516,0), (2501,0), (2531,0), (2317,0), (2333,0), (2424,0), (2471,0),
    (2409,0), (2547,0), (2456,0), (2364,0), (2532,0), (2517,0), (2533,0), (2440,0), (2334,0), (2348,0), (2364,0), (2517,0), (2556,0), (2665,0), (2395,0), (2650,0),
    (2585,0), (2488,0), (2672,0), (2472,0), (2503,0), (2504,0), (2518,0), (2488,0), (2504,0), (2319,0), (2442,0), (2489,0), (2519,0), (2335,0), (2104,0), (2074,0),
    (2105,0), (2074,0), (2197,0), (2028,0), (2228,0), (2182,0), (2212,0), (2367,0), (2305,0), (2351,0), (2489,0), (2468,0), (2682,0), (2596,0), (2505,0), (2465,0),
    (2612,0), (2530,0), (2510,0), (2722,0), (2564,0), (2552,0), (2521,0), (2475,0), (2620,0), (2669,0), (2553,0), (2644,0), (2553,0), (2397,0), (2460,0), (2378,0),
    (2554,0), (2480,0), (2566,0), (2606,0), (2691,0), (2584,0), (2431,0), (2492,0), (2538,0), (2646,0), (2416,0), (2600,0), (2646,0), (2446,0), (2278,0), (2431,0),
    (2370,0), (2354,0), (2462,0), (2293,0), (2370,0), (2216,0), (2171,0), (2077,0), (2201,0), (2155,0), (2217,0), (2463,0), (2447,0), (2417,0), (2278,0), (2356,0),
    (2201,0), (2356,0), (2371,0), (2463,0), (2310,0), (2110,0), (2155,0), (2018,0), (2063,0), (2356,0), (2587,0), (2480,0), (2402,0), (2264,0), (2342,0), (2402,0),
    (2526,0), (2342,0), (2295,0), (2295,0), (2311,0), (2311,0), (2526,0), (2542,0), (2604,0), (2512,0), (2403,0), (2327,0), (2527,0), (2481,0), (2542,0), (2520,0),
    (2448,0), (2310,0), (2318,0), (2074,0), (2090,0), (2286,0), (2214,0), (2226,0), (2314,0), (2370,0), (2370,0), (2426,0), (2320,0), (2292,0), (2408,0), (2310,0),
    (2362,0), (2316,0), (2286,0), (2418,0), (2286,0), (2486,0), (2220,0), (2176,0), (2292,0), (2276,0), (2190,0), (2182,0), (2114,0), (2344,0), (2106,0), (2060,0),
    (1996,0), (1842,0), (2042,0), (1998,0), (2172,0), (1968,0), (1812,0), (1816,0), (1862,0), (1936,0), (1806,0), (1734,0), (1622,0), (1624,0), (1496,0), (1534,0),
    (1626,0), (1790,0)]
  let c12 : List (ℕ × ℕ) := [(1858,997285), (1736,0), (1908,0), (1860,0), (1836,0), (1840,0), (1884,0), (1998,0), (2088,0), (1986,0), (2054,0), (1896,0), (2130,0), (2050,0), (1956,0), (1898,0),
    (1824,0), (1848,0), (1972,0), (1992,0), (2024,0), (2050,0), (2054,0), (2032,0), (2186,0), (2244,0), (2296,0), (2310,0), (2124,0), (1964,0), (1984,0), (2082,0),
    (2144,0), (2206,0), (2184,0), (2156,0), (2076,0), (2154,0), (2140,0), (2190,0), (2096,0), (2040,0), (2068,0), (2066,0), (2026,0), (2022,0), (1928,0), (2052,0),
    (2056,0), (1994,0), (2092,0), (2154,0), (2264,0), (2356,0), (2330,0), (2322,0), (2232,0), (2316,0), (2446,0), (2294,0), (2106,0), (2088,0), (2260,0), (2330,0),
    (2202,0), (2100,0), (2160,0), (2188,0), (2022,0), (2090,0), (2110,0), (2114,0), (2236,0), (2166,0), (2234,0), (2208,0), (2250,0), (2202,0), (2226,0), (2350,0),
    (2300,0), (2304,0), (2154,0), (2236,0), (2360,0), (2434,0), (2492,0), (2560,0), (2460,0), (2628,0), (2580,0), (2642,0), (2634,0), (2596,0), (2544,0), (2394,0),
    (2174,0), (2382,0), (2466,0), (2364,0), (2298,0), (2352,0), (2266,0), (2378,0), (2244,0), (2368,0), (2250,0), (2310,0), (2330,0), (2484,0), (2250,0), (2386,0),
    (2168,0), (2172,0), (2014,0), (1898,0), (1912,0), (1866,0), (2034,0), (2118,0), (2120,0), (2056,0), (1932,0), (1964,0), (2094,0), (2032,0), (1874,0), (1866,0),
    (1984,0), (2028,0), (2030,0), (2148,0), (2194,0), (2456,0), (2310,0), (2112,0), (2118,0), (2058,0), (2064,0), (2112,0), (2040,0), (1978,0), (1928,0), (1902,0),
    (2026,0), (2294,0), (2112,0), (2110,0), (2160,0), (2190,0), (2210,0), (2218,0), (2268,0), (2234,0), (2128,0), (2060,0), (2038,0), (2138,0), (2110,0), (2090,0),
    (1914,0), (1902,0), (1990,0), (2166,0), (2118,0), (2210,0), (2044,0), (2130,0), (2060,0), (2028,0), (2194,0), (2276,0), (2224,0), (2414,0), (2314,0), (2126,0),
    (1990,0), (2076,0), (1986,0), (1778,0), (1752,0), (1854,0), (1828,0), (1920,0), (1932,0), (2040,0), (2136,0), (2024,0), (2094,0), (2164,0), (2258,0), (2248,0),
    (2240,0), (2242,0), (2232,0), (2160,0), (2366,0), (2166,0), (2146,0), (2192,0), (2188,0), (2064,0), (2078,0), (2098,0), (2228,0), (2034,0), (2028,0), (2232,0),
    (2166,0), (2272,0), (2238,0), (1982,0), (2100,0), (2218,0), (2054,0), (1986,0), (1990,0), (1946,0), (1818,0), (2010,0), (2058,0), (2134,0), (2084,0), (2176,0),
    (2244,0), (2250,0), (2202,0), (2282,0), (2250,0), (2326,0), (2334,0), (2310,0), (2328,0), (2262,0), (2288,0), (2158,0), (2196,0), (2058,0), (2246,0), (2254,0),
    (2372,0), (2370,0), (2518,0), (2586,0), (2574,0), (2750,0), (2760,0), (2862,0), (2458,0), (2420,0), (2338,0), (2508,0), (2706,0), (2876,0), (2824,0), (2774,0),
    (2966,0), (2766,0), (2734,0), (2922,0), (2781,0), (2635,0), (2540,0), (2640,0), (3066,0), (2687,0), (2753,0), (2804,0), (2945,0), (2813,0), (2829,0), (2861,0),
    (2802,0), (2965,0), (2798,0), (2721,0), (2806,0), (2922,0), (2855,0), (2876,0), (2737,0), (2628,0), (2644,0), (2690,0), (2815,0), (2830,0), (2784,0), (2675,0),
    (2535,0), (2598,0), (2535,0), (2520,0), (2442,0), (2520,0), (2303,0), (2318,0), (2458,0), (2411,0), (2256,0), (2225,0), (2302,0), (2194,0), (2287,0), (2225,0),
    (2117,0), (2116,0), (2163,0), (2147,0), (2086,0), (2427,0), (2459,0), (2490,0), (2661,0), (2755,0), (2724,0), (2615,0), (2537,0), (2537,0), (2693,0), (2786,0),
    (2818,0), (2942,0), (2787,0), (2880,0), (2896,0), (2678,0), (2538,0), (2600,0), (2740,0), (2679,0), (2662,0), (2694,0), (2741,0), (2819,0), (2616,0), (2663,0),
    (2555,0), (2445,0), (2305,0), (2383,0), (2508,0), (2352,0), (2243,0), (2181,0), (2275,0), (2165,0), (2103,0), (2119,0), (2119,0), (2134,0), (2025,0), (2135,0),
    (2041,0), (2103,0), (2135,0), (2228,0), (2322,0), (2275,0), (2197,0), (2275,0), (2104,0), (2104,0), (2213,0), (2151,0), (1964,0), (1932,0), (1949,0), (2104,0),
    (2073,0), (1948,0), (1871,0), (1855,0), (1901,0), (2058,0), (1902,0), (2120,0), (2057,0), (2245,0), (2167,0), (2214,0), (2074,0), (2027,0), (1808,0), (1949,0),
    (1871,0), (1856,0), (1887,0), (1949,0), (1933,0), (1949,0), (1919,0), (1855,0), (2012,0), (2246,0), (2323,0), (2402,0), (2215,0), (2386,0), (2542,0), (2449,0),
    (2402,0), (2449,0), (2558,0), (2543,0), (2574,0), (2667,0), (2761,0), (2930,0), (2894,0), (2884,0), (2882,0), (2824,0), (2754,0), (2742,0), (2738,0), (2676,0),
    (2790,0), (2754,0), (2862,0), (2838,0), (2998,0), (2940,0), (2900,0), (2902,0), (3048,0), (2904,0), (2747,0), (2732,0), (2794,0), (2670,0), (2607,0), (2701,0),
    (2841,0), (2889,0)]
  let c13 : List (ℕ × ℕ) := [(2764,998295), (2482,0), (2639,0), (2655,0), (2732,0), (2905,0), (3014,0), (2873,0), (2858,0), (2889,0), (2905,0), (2709,0), (2622,0), (2842,0), (3136,0), (2609,0),
    (2655,0), (2703,0), (2718,0), (2531,0), (2500,0), (2734,0), (2702,0), (2781,0), (2750,0), (2579,0), (2578,0), (2469,0), (2500,0), (2656,0), (2751,0), (2656,0),
    (2688,0), (2532,0), (2313,0), (2501,0), (2501,0), (2485,0), (2407,0), (2564,0), (2688,0), (2751,0), (2626,0), (2689,0), (2798,0), (2736,0), (2846,0), (2704,0),
    (2658,0), (2674,0), (2689,0), (2612,0), (2564,0), (2596,0), (2642,0), (2659,0), (2580,0), (2487,0), (2596,0), (2705,0), (2847,0), (2721,0), (2800,0), (2706,0),
    (2675,0), (2956,0), (2972,0), (2832,0), (2831,0), (2894,0), (2629,0), (2628,0), (2503,0), (2488,0), (2269,0), (2362,0), (2519,0), (2785,0), (2770,0), (2770,0),
    (2613,0), (2645,0), (2535,0), (2520,0), (2301,0), (2316,0), (2254,0), (2206,0), (2348,0), (2301,0), (2332,0), (2458,0), (2395,0), (2395,0), (2363,0), (2302,0),
    (2317,0), (2144,0), (2396,0), (2301,0), (2348,0), (2505,0), (2427,0), (2568,0), (2599,0), (2474,0), (2631,0), (2646,0), (2647,0), (2474,0), (2819,0), (2959,0),
    (2866,0), (2898,0), (2866,0), (2781,0), (2760,0), (2562,0), (2538,0), (2784,0), (2784,0), (3000,0), (2834,0), (2778,0), (2758,0), (2712,0), (2712,0), (2508,0),
    (2732,0), (2652,0), (2658,0), (2766,0), (2766,0), (2994,0), (2784,0), (2902,0), (2888,0), (2788,0), (3060,0), (2994,0), (2808,0), (3252,0), (2897,0), (2806,0),
    (2728,0), (2617,0), (2712,0), (2712,0), (2352,0), (2414,0), (2336,0), (2399,0), (2446,0), (2571,0), (2462,0), (2634,0), (2431,0), (2477,0), (2462,0), (2368,0),
    (2415,0), (2525,0), (2462,0), (2572,0), (2572,0), (2478,0), (2399,0), (2259,0), (2164,0), (2165,0), (2196,0), (2102,0), (2196,0), (2117,0), (2040,0), (2274,0),
    (2275,0), (2463,0), (2212,0), (2400,0), (2275,0), (2322,0), (2385,0), (2243,0), (2260,0), (2181,0), (2291,0), (2102,0), (2103,0), (2260,0), (2196,0), (2072,0),
    (2166,0), (2228,0), (2134,0), (2088,0), (2134,0), (2291,0), (2449,0), (2338,0), (2355,0), (2354,0), (2417,0), (2151,0), (2386,0), (2260,0), (2245,0), (2307,0),
    (2261,0), (2292,0), (2402,0), (2370,0), (2199,0), (2292,0), (2276,0), (2308,0), (2214,0), (2434,0), (2371,0), (2277,0), (2182,0), (2215,0), (2229,0), (2529,0),
    (2512,0), (2372,0), (2402,0), (2450,0), (2309,0), (2419,0), (2466,0), (2403,0), (2638,0), (2859,0), (2796,0), (2545,0), (2655,0), (2560,0), (2671,0), (2608,0),
    (2686,0), (2859,0), (2797,0), (2859,0), (3017,0), (3189,0), (2986,0), (2813,0), (2797,0), (2875,0), (2766,0), (2703,0), (2672,0), (2719,0), (2734,0), (2656,0),
    (2704,0), (2515,0), (2499,0), (2499,0), (2295,0), (2326,0), (2342,0), (2374,0), (2421,0), (2295,0), (2405,0), (2421,0), (2311,0), (2280,0), (2217,0), (2075,0),
    (2091,0), (2060,0), (2185,0), (2265,0), (2170,0), (2280,0), (2232,0), (2312,0), (2296,0), (2437,0), (2564,0), (2563,0), (2626,0), (2768,0), (2517,0), (2783,0),
    (2926,0), (2831,0), (2753,0), (2831,0), (2847,0), (2722,0), (2658,0), (2659,0), (2831,0), (2753,0), (2785,0), (2926,0), (3131,0), (3084,0), (3068,0), (2832,0),
    (2990,0), (2911,0), (2801,0), (2864,0), (2770,0), (2801,0), (2723,0), (2502,0), (2518,0), (2377,0), (2502,0), (2550,0), (2739,0), (2691,0), (2645,0), (2707,0),
    (2834,0), (2691,0), (2834,0), (2818,0), (2692,0), (2850,0), (2739,0), (2850,0), (2787,0), (2771,0), (2661,0), (2976,0), (2865,0), (2740,0), (2756,0), (3039,0),
    (3040,0), (3034,0), (2886,0), (2944,0), (3030,0), (3060,0), (3036,0), (2894,0), (2746,0), (2834,0), (2796,0), (2794,0), (2640,0), (2840,0), (2886,0), (3010,0),
    (2988,0), (2916,0), (3000,0), (3090,0), (2756,0), (2854,0), (2936,0), (3162,0), (3130,0), (2822,0), (2814,0), (2890,0), (2822,0), (2988,0), (2704,0), (2526,0),
    (2286,0), (2354,0), (2772,0), (2598,0), (2502,0), (2410,0), (2544,0), (2474,0), (2470,0), (2550,0), (2606,0), (2584,0), (2732,0), (2728,0), (2646,0), (2796,0)]
  let c14 : List (ℕ × ℕ) := [(2654,998594), (2586,0), (2688,0), (2694,0), (2782,0), (2754,0), (2892,0), (2850,0), (2790,0), (2640,0), (2672,0), (2680,0), (2546,0), (2434,0), (2442,0), (2298,0),
    (2358,0), (2262,0), (2058,0), (2108,0), (2074,0), (1860,0), (1862,0), (1878,0), (2032,0), (1970,0), (1948,0), (1970,0), (2038,0), (2334,0), (2270,0), (2464,0),
    (2406,0), (2318,0), (2272,0), (2186,0), (2224,0), (2364,0), (2240,0), (2262,0), (2134,0), (2030,0), (2170,0), (2256,0), (2250,0), (2130,0), (1952,0), (1770,0),
    (1770,0), (1788,0), (1794,0), (1774,0), (1910,0), (1800,0), (1782,0), (1878,0), (2070,0), (2056,0), (1974,0), (2136,0), (2358,0), (2532,0), (2508,0), (2406,0),
    (2534,0), (2572,0), (2378,0), (2598,0), (2608,0), (2472,0), (2468,0), (2574,0), (2370,0), (2466,0), (2542,0), (2478,0), (2384,0), (2298,0), (2508,0), (2632,0),
    (2660,0), (2638,0), (2756,0), (2688,0), (2772,0), (2596,0), (2808,0), (2796,0), (2586,0), (2682,0), (2702,0), (2724,0), (2686,0), (2664,0), (2660,0), (2724,0),
    (2622,0), (2578,0), (2642,0), (2734,0), (2874,0), (2832,0), (2868,0), (2748,0), (2682,0), (2726,0), (2626,0), (2564,0), (2560,0), (2694,0), (2822,0), (2700,0),
    (2514,0), (2502,0), (2698,0), (2514,0), (2502,0), (2424,0), (2534,0), (2572,0), (2610,0), (2636,0), (2418,0), (2316,0), (2484,0), (2332,0), (2450,0), (2532,0),
    (2566,0), (2436,0), (2546,0), (2764,0), (2718,0), (2450,0), (2472,0), (2568,0), (2490,0), (2520,0), (2592,0), (2568,0), (2410,0), (2748,0), (2820,0), (3014,0),
    (2980,0), (2960,0), (2880,0), (2746,0), (2762,0), (2670,0), (2766,0), (2682,0), (2644,0), (2804,0), (2610,0), (2574,0), (2592,0), (2496,0), (2418,0), (2820,0),
    (2616,0), (2796,0), (2904,0), (2968,0), (2808,0), (2934,0), (3074,0), (3066,0), (2970,0), (2916,0), (2974,0), (2954,0), (2904,0), (2862,0), (2848,0), (2868,0),
    (2942,0), (2956,0), (2840,0), (2682,0), (2634,0), (2536,0), (2574,0), (2696,0), (2758,0), (3020,0), (2982,0), (3172,0), (3180,0), (3200,0), (2908,0), (2912,0),
    (2916,0), (2962,0), (2900,0), (2968,0), (3252,0), (3294,0), (3300,0), (3224,0), (3280,0), (3396,0), (3216,0), (3199,0), (3373,0), (3311,0), (3200,0), (2820,0),
    (3136,0), (3185,0), (3247,0), (3137,0), (3279,0), (3287,0), (3174,0), (3190,0), (3102,0), (3128,0), (3352,0), (3346,0), (3343,0), (3312,0), (3106,0), (3043,0),
    (3011,0), (3011,0), (3123,0), (3138,0), (3201,0), (3264,0), (3310,0), (3000,0), (2940,0), (2942,0), (3270,0), (3198,0), (3474,0), (3142,0), (2888,0), (2970,0),
    (3066,0), (3240,0), (3286,0), (3296,0), (3168,0), (3232,0), (3120,0), (3182,0), (3028,0), (3134,0), (3124,0), (3114,0), (3000,0), (3216,0), (3176,0), (3118,0),
    (3038,0), (3052,0), (3036,0), (2964,0), (2832,0), (2826,0), (2870,0), (3108,0), (3120,0), (2980,0), (3102,0), (2972,0), (2766,0), (2754,0), (2896,0), (2912,0),
    (3088,0), (2976,0), (3260,0), (3210,0), (3420,0), (3354,0), (3336,0), (3264,0), (3406,0), (3382,0), (3412,0), (3334,0), (3142,0), (3254,0), (3460,0), (3255,0),
    (3412,0), (3239,0), (2953,0), (2921,0), (2905,0), (2984,0), (3001,0), (2890,0), (3127,0), (3160,0), (3334,0), (3335,0), (3207,0), (3224,0), (3223,0), (3128,0),
    (3049,0), (3097,0), (3192,0), (3224,0), (3076,0), (3276,0), (3134,0), (3300,0), (3198,0), (3046,0), (3254,0), (3238,0), (3170,0), (3232,0), (3062,0), (2904,0),
    (3030,0), (2910,0), (2914,0), (2928,0), (2978,0), (3022,0), (3464,0), (3154,0), (3006,0), (3074,0), (3100,0), (3060,0), (3164,0), (3216,0), (3132,0), (3204,0),
    (3060,0), (3144,0), (3102,0), (3078,0), (2892,0), (2884,0), (2978,0), (3256,0), (3284,0), (3172,0), (3210,0), (3308,0), (3318,0), (3190,0), (3072,0), (3320,0),
    (3042,0), (2886,0), (3144,0)]
  let c15 : List (ℕ × ℕ) := [(3226,998400), (3122,0), (3178,0), (3218,0), (3204,0), (3238,0), (3342,0), (3450,0), (3448,0), (3452,0), (3416,0), (3486,0), (3324,0), (3213,0), (3150,0), (3245,0),
    (3324,0), (3357,0), (3181,0), (3309,0), (3337,0), (3206,0), (3244,0), (3308,0), (3238,0), (3458,0), (3469,0), (3389,0), (3183,0), (3262,0), (3294,0), (3071,0),
    (3039,0), (2897,0), (2785,0), (2769,0), (2689,0), (2770,0), (2833,0), (2880,0), (2897,0), (2913,0), (3310,0), (3343,0), (3215,0), (3120,0), (2866,0), (2833,0),
    (2802,0), (2611,0), (2643,0), (2881,0), (2977,0), (3121,0), (3057,0), (3216,0), (3280,0), (3041,0), (3009,0), (2835,0), (2993,0), (3233,0), (3248,0), (3217,0),
    (3074,0), (3041,0), (3010,0), (3026,0), (3074,0), (3392,0), (3425,0), (3481,0), (3511,0), (3313,0), (3330,0), (3456,0), (3409,0), (3489,0), (3412,0), (3206,0),
    (3426,0), (3366,0), (3598,0), (3400,0), (3458,0), (3266,0), (3171,0), (3044,0), (3171,0), (3282,0), (3187,0), (3331,0), (3584,0), (3428,0), (3442,0), (3283,0),
    (3284,0), (3426,0), (3427,0), (3268,0), (3363,0), (3459,0), (3459,0), (3300,0), (3284,0), (3379,0), (3220,0), (3157,0), (3268,0), (3300,0), (3412,0), (3321,0),
    (3310,0), (3438,0), (3570,0), (3470,0), (3301,0), (3317,0), (3173,0), (3285,0), (3429,0), (3269,0), (3365,0), (3365,0), (3429,0), (3446,0), (3333,0), (3509,0),
    (3286,0), (3318,0), (3318,0), (3493,0), (3366,0), (3446,0), (3286,0), (3175,0), (3111,0), (3047,0), (3159,0), (2952,0), (2729,0), (2616,0), (2601,0), (2649,0),
    (2696,0), (2793,0), (2824,0), (2777,0), (2808,0), (2554,0), (2537,0), (2649,0), (2618,0), (2681,0), (2825,0), (2936,0), (3001,0), (2968,0), (3081,0), (3049,0),
    (3000,0), (3065,0), (3049,0), (3097,0), (3160,0), (3081,0), (3225,0), (3241,0), (3448,0), (3544,0), (3353,0), (3577,0), (3464,0), (3529,0), (3513,0), (3353,0),
    (3325,0), (3410,0), (3510,0), (3616,0), (3369,0), (3393,0), (3212,0), (3214,0), (3092,0), (3298,0), (3272,0), (3304,0), (3306,0), (3254,0), (3298,0), (3290,0),
    (3216,0), (2986,0), (2976,0), (3002,0), (3060,0), (2940,0), (3130,0), (3242,0), (3328,0), (3140,0), (2956,0), (3120,0), (3350,0), (3370,0), (3206,0), (3016,0),
    (2930,0), (2790,0), (2988,0), (3060,0), (2926,0), (2930,0), (3190,0), (3420,0), (3294,0), (3072,0), (3120,0), (3020,0), (3130,0), (3090,0), (2960,0), (3070,0),
    (2934,0), (3048,0), (2882,0), (2776,0), (2682,0), (2726,0), (2754,0), (2658,0), (2754,0), (2550,0), (2730,0), (2730,0), (2760,0), (2694,0), (2976,0), (2890,0),
    (2828,0), (3028,0), (2958,0), (2672,0), (2542,0), (2576,0), (2392,0), (2460,0), (2490,0), (2430,0), (2640,0), (2672,0), (2326,0), (2214,0), (2130,0), (2276,0),
    (2514,0), (2470,0), (2478,0), (2444,0), (2548,0), (2390,0), (2688,0), (2574,0), (2754,0), (2652,0), (2574,0), (2806,0), (2904,0), (2550,0), (2478,0), (2658,0),
    (2808,0), (2792,0), (2862,0), (3082,0), (3036,0), (2810,0), (2844,0), (2734,0), (2990,0), (3120,0), (3102,0), (3322,0), (3336,0), (3120,0), (3206,0), (3094,0),
    (3116,0), (3276,0), (3120,0), (3234,0), (3106,0), (3098,0), (3262,0), (3494,0), (3390,0), (3264,0), (3114,0), (3252,0), (3154,0), (3012,0), (2768,0), (2826,0),
    (2950,0), (2796,0), (2742,0), (2700,0), (2870,0), (2886,0), (2952,0), (2730,0), (2754,0), (3000,0), (3040,0), (3054,0), (3104,0), (3192,0), (3276,0), (3202,0),
    (3378,0), (3158,0), (3034,0), (2852,0)]
  let c16 : List (ℕ × ℕ) := [(2944,998209), (2852,0), (2818,0), (2910,0), (3254,0), (3180,0), (3492,0), (3540,0), (3648,0), (3600,0), (3556,0), (3752,0), (3575,0), (3590,0), (3557,0), (3557,0),
    (3445,0), (3808,0), (3531,0), (3381,0), (3398,0), (3413,0), (3398,0), (3477,0), (3494,0), (3350,0), (3414,0), (3318,0), (3558,0), (3604,0), (3646,0), (3697,0),
    (3499,0), (3420,0), (3754,0), (3595,0), (3494,0), (3319,0), (3479,0), (3335,0), (3303,0), (3174,0), (3287,0), (3367,0), (3585,0), (3658,0), (3709,0), (3640,0),
    (3448,0), (3351,0), (3368,0), (3304,0), (3400,0), (3351,0), (3304,0), (3577,0), (3528,0), (3625,0), (3749,0), (3540,0), (3560,0), (3828,0), (3513,0), (3641,0),
    (3626,0), (3630,0), (3558,0), (3458,0), (3324,0), (3280,0), (3300,0), (3252,0), (3294,0), (3414,0), (3420,0), (3176,0), (3264,0), (2926,0), (3150,0), (3302,0),
    (3342,0), (3196,0), (3192,0), (3270,0), (3114,0), (3216,0), (3258,0), (3446,0), (3436,0), (3264,0), (3170,0), (3078,0), (3292,0), (3270,0), (3104,0), (3154,0),
    (3342,0), (3434,0), (3346,0), (3468,0), (3348,0), (3408,0), (3332,0), (3492,0), (3160,0), (3162,0), (3210,0), (3090,0), (2970,0), (3126,0), (2930,0), (3034,0),
    (2964,0), (3182,0), (3354,0), (3264,0), (3306,0), (3268,0), (3150,0), (3350,0), (3360,0), (3226,0), (3434,0), (3256,0), (3474,0), (3312,0), (3384,0), (3552,0),
    (3480,0), (3530,0), (3760,0), (3719,0), (3647,0), (3716,0), (3771,0), (3665,0), (3790,0), (3696,0), (3487,0), (3551,0), (3471,0), (3455,0), (3712,0), (3632,0),
    (3503,0), (3504,0), (3471,0), (3600,0), (3472,0), (3536,0), (3359,0), (3568,0), (3709,0), (3786,0), (3725,0), (3585,0), (3632,0), (3505,0), (3360,0), (3504,0),
    (3569,0), (3489,0), (3585,0), (3746,0), (3522,0), (3601,0), (3682,0), (3618,0), (3361,0), (3409,0), (3521,0), (3554,0), (3562,0), (3238,0), (3222,0), (3174,0),
    (3150,0), (3254,0), (3256,0), (3330,0), (3530,0), (3738,0), (3522,0), (3468,0), (3552,0), (3280,0), (3404,0), (3456,0), (3460,0), (3608,0), (3636,0), (3354,0),
    (3190,0), (3440,0), (3402,0), (3358,0), (3366,0), (3302,0), (3072,0), (3232,0), (3330,0), (3110,0), (3054,0), (3136,0), (3134,0), (3222,0), (3352,0), (3642,0),
    (3668,0), (3540,0), (3526,0), (3494,0), (3718,0), (3848,0), (3752,0), (3530,0), (3458,0), (3396,0), (3274,0), (3404,0), (3196,0), (3236,0), (3388,0), (3420,0),
    (3452,0), (3216,0), (3532,0), (3696,0), (3842,0), (3782,0), (3751,0), (3833,0), (3784,0), (3735,0), (3595,0), (3624,0), (3476,0), (3352,0), (3458,0), (3700,0),
    (3684,0), (3336,0), (3272,0), (3448,0), (3342,0), (3320,0), (3418,0), (3480,0), (3780,0), (3720,0), (3848,0), (3798,0), (3625,0), (3689,0), (3730,0), (3923,0),
    (3689,0), (3722,0), (3609,0), (3657,0), (3593,0), (3545,0), (3593,0), (3706,0), (3626,0), (3658,0), (3545,0), (3497,0), (3352,0), (3465,0), (3417,0), (3271,0),
    (3095,0), (3271,0), (3385,0), (3481,0), (3482,0), (3449,0), (3321,0), (3320,0), (3321,0), (3224,0), (3095,0), (3143,0), (3192,0), (3192,0), (3031,0), (3031,0),
    (2998,0), (2790,0), (2934,0)]
  let c17 : List (ℕ × ℕ) := [(2741,998927), (2547,0), (2548,0), (2580,0), (2660,0), (2451,0), (2499,0), (2596,0), (2370,0), (2484,0), (2499,0), (2564,0), (2467,0), (2629,0), (2725,0), (2774,0),
    (2758,0), (2612,0), (2726,0), (2774,0), (2806,0), (2871,0), (2983,0), (2952,0), (3161,0), (3161,0), (3130,0), (3080,0), (3275,0), (3081,0), (2920,0), (2968,0),
    (2984,0), (3001,0), (3129,0), (3227,0), (3146,0), (3081,0), (3178,0), (3098,0), (3194,0), (3018,0), (2968,0), (3082,0), (3066,0), (3049,0), (3034,0), (3098,0),
    (3276,0), (3114,0), (3050,0), (2889,0), (3114,0), (3163,0), (3405,0), (3341,0), (3454,0), (3292,0), (3212,0), (3308,0), (3132,0), (3099,0), (3066,0), (2841,0),
    (3035,0), (3035,0), (2937,0), (2987,0), (2889,0), (2777,0), (2502,0), (2551,0), (2470,0), (2502,0), (2599,0), (2567,0), (2503,0), (2454,0), (2405,0), (2244,0),
    (2099,0), (2116,0), (2324,0), (2438,0), (2503,0), (2697,0), (2583,0), (2697,0), (2616,0), (2454,0), (2455,0), (2422,0), (2422,0), (2390,0), (2503,0), (2503,0),
    (2536,0), (2696,0), (2762,0), (2794,0), (3101,0), (2842,0), (2924,0), (3036,0), (2843,0), (2794,0), (2730,0), (2697,0), (2859,0), (2779,0), (2778,0), (2585,0),
    (2503,0), (2488,0), (2649,0), (2520,0), (2181,0), (2343,0), (2601,0), (2504,0), (2504,0), (2472,0), (2569,0), (2633,0), (2730,0), (2699,0), (2811,0), (2908,0),
    (2779,0), (2505,0), (2537,0), (2521,0), (2423,0), (2440,0), (2570,0), (2682,0), (2569,0), (2457,0), (2715,0), (2779,0), (2699,0), (2570,0), (2456,0), (2457,0),
    (2666,0), (2732,0), (2715,0), (2634,0), (2958,0), (2909,0), (3039,0), (2958,0), (2909,0), (2764,0), (2926,0), (3168,0), (3088,0), (3104,0), (3023,0), (3120,0),
    (3249,0), (3088,0), (3136,0), (3136,0), (3088,0), (3218,0), (3104,0), (3088,0), (3185,0), (3105,0), (3120,0), (3347,0), (3461,0), (3476,0), (3477,0), (3380,0),
    (3379,0), (3348,0), (3557,0), (3542,0), (3655,0), (3461,0), (3704,0), (3800,0), (3607,0), (3882,0), (3639,0), (3526,0), (3640,0), (3316,0), (3364,0), (3316,0),
    (3381,0), (3090,0), (3381,0), (3608,0), (3575,0), (3559,0), (3640,0), (3770,0), (3947,0), (3867,0), (3560,0), (3640,0), (3447,0), (3624,0), (3544,0), (3657,0),
    (3544,0), (3528,0), (3463,0), (3544,0), (3447,0), (3479,0), (3318,0), (3285,0), (3480,0), (3447,0), (3431,0), (3513,0), (3334,0), (3512,0), (3529,0), (3788,0),
    (3577,0), (3529,0), (3593,0), (3675,0), (3562,0), (3852,0), (3850,0), (3760,0), (3752,0), (3690,0), (3640,0), (3750,0), (3812,0), (3718,0), (3566,0), (3532,0),
    (3258,0), (3182,0), (3168,0), (3394,0), (3336,0), (3476,0), (3586,0), (3588,0), (3422,0), (3774,0), (3550,0), (3686,0), (3762,0), (3738,0), (3750,0), (4008,0),
    (3996,0), (3807,0), (3871,0), (4034,0), (3920,0), (3742,0), (3807,0), (3791,0), (3759,0), (3791,0), (3856,0), (3888,0), (3775,0), (3824,0), (3678,0), (3711,0),
    (3564,0), (3679,0), (3710,0), (3941,0), (3992,0), (3876,0), (3948,0), (3936,0), (3880,0), (3996,0), (3908,0), (3940,0), (4094,0), (3874,0), (3776,0), (3777,0),
    (3825,0), (3761,0), (3865,0), (3988,0), (3936,0), (4113,0), (3826,0), (3826,0), (3769,0), (3926,0), (3936,0), (4008,0), (3892,0), (3632,0), (3520,0), (3678,0),
    (3630,0), (3798,0), (3456,0), (3576,0), (3840,0), (3888,0), (3822,0), (3762,0), (3728,0)]
  let c18 : List (ℕ × ℕ) := [(3970,997992), (3744,0), (3920,0), (3748,0), (3890,0), (4068,0), (4014,0), (3990,0), (3796,0), (3844,0), (3845,0), (3747,0), (3861,0), (3715,0), (3796,0), (3942,0),
    (3926,0), (4018,0), (3810,0), (3868,0), (3912,0), (3948,0), (3732,0), (3626,0), (3678,0), (3822,0), (3678,0), (3516,0), (3528,0), (3436,0), (3576,0), (3566,0),
    (3340,0), (3260,0), (3432,0), (3538,0), (3860,0), (4042,0), (4096,0), (3977,0), (4009,0), (3961,0), (3879,0), (3988,0), (3798,0), (3890,0), (3640,0), (3788,0),
    (3720,0), (3426,0), (3406,0), (3338,0), (3232,0), (3474,0), (3380,0), (3426,0), (3448,0), (3312,0), (3414,0), (3494,0), (3432,0), (3598,0), (3524,0), (3666,0),
    (3640,0), (3846,0), (3816,0), (3752,0), (3760,0), (3780,0), (3648,0), (3444,0), (3630,0), (3588,0), (3722,0), (3798,0), (4008,0), (4008,0), (4176,0), (3964,0),
    (3960,0), (3714,0), (3710,0), (4062,0), (4129,0), (4045,0), (3948,0), (4072,0), (3994,0), (3938,0), (3748,0), (4010,0), (4002,0), (4164,0), (4049,0), (4013,0),
    (3949,0), (4153,0), (4066,0), (4134,0), (4077,0), (4014,0), (3982,0), (3949,0), (3820,0), (3884,0), (3674,0), (3689,0), (3804,0), (3836,0), (3917,0), (3739,0),
    (3885,0), (3609,0), (3820,0), (3772,0), (3869,0), (3934,0), (3496,0), (3414,0), (3560,0), (3659,0), (3577,0), (3463,0), (3788,0), (3951,0), (4016,0), (4131,0),
    (3984,0), (4073,0), (4164,0), (4105,0), (4033,0), (3854,0), (3952,0), (3871,0), (3984,0), (3904,0), (3822,0), (3676,0), (3676,0), (3562,0), (3855,0), (3838,0),
    (3969,0), (3971,0), (3800,0), (3964,0), (3834,0), (3950,0), (3952,0), (3882,0), (3896,0), (3930,0), (3994,0), (3956,0), (3862,0), (3822,0), (3780,0), (3848,0),
    (4002,0), (3928,0), (3804,0), (3326,0), (3318,0), (3042,0), (3000,0), (2952,0), (2886,0), (2970,0), (3144,0), (3280,0), (3432,0), (3734,0), (3756,0), (3594,0),
    (3330,0), (3306,0), (3280,0), (3224,0), (3360,0), (3384,0), (3372,0), (3646,0), (3882,0), (3740,0), (3612,0), (3508,0), (3692,0), (3588,0), (3318,0), (3420,0),
    (3510,0), (3468,0), (3540,0), (3522,0), (3474,0), (3664,0), (3794,0), (3586,0), (3536,0), (3636,0), (3670,0), (3674,0), (3538,0), (3686,0), (3606,0), (3828,0),
    (4008,0), (3870,0), (3924,0), (4098,0), (3748,0), (3518,0), (3552,0), (3684,0), (3570,0), (3600,0), (3378,0), (3300,0), (3436,0), (3512,0), (3418,0), (3446,0),
    (3540,0), (3504,0), (3592,0), (3738,0), (3650,0), (4012,0), (4188,0), (4074,0), (4188,0), (3848,0), (3792,0), (3712,0), (3668,0), (3840,0), (3654,0), (3540,0),
    (3558,0), (3678,0), (3888,0), (3774,0), (3718,0), (3612,0), (3638,0), (3652,0), (3726,0), (3542,0), (3694,0), (3576,0), (3150,0), (3564,0), (3570,0), (3644,0),
    (3544,0), (3308,0), (3318,0), (3114,0), (3166,0), (2982,0), (2928,0), (3060,0), (3180,0), (3284,0), (3238,0), (3272,0), (3492,0), (3108,0)]
  let c19 : List (ℕ × ℕ) := [(3262,999702), (3086,0), (3228,0), (3162,0), (3378,0), (3586,0), (3648,0), (3488,0), (3442,0), (3290,0), (3496,0), (3566,0), (3610,0), (3764,0), (3676,0), (3666,0),
    (3692,0), (3672,0), (3664,0), (3710,0), (3486,0), (3318,0), (3240,0), (3402,0), (3480,0), (3388,0), (3476,0), (3520,0), (3650,0), (3570,0), (3840,0), (4006,0),
    (4080,0), (3968,0), (3886,0), (3750,0), (3626,0), (3708,0), (3796,0), (3782,0), (4114,0), (4014,0), (3786,0), (3534,0), (3546,0), (3318,0), (3576,0), (3644,0),
    (3622,0), (3840,0), (3794,0), (3786,0), (3754,0), (4016,0), (3888,0), (3822,0), (3960,0), (4008,0), (4020,0), (4170,0), (4000,0), (3872,0), (3768,0), (3850,0),
    (3822,0), (3828,0), (3732,0), (3468,0), (3600,0), (3720,0), (3752,0), (3880,0), (4034,0), (3990,0), (3820,0), (3936,0), (3906,0), (3782,0), (3688,0), (3848,0),
    (4042,0), (3858,0), (3822,0), (3854,0), (3634,0), (3752,0), (3624,0), (3426,0), (3150,0), (3102,0), (3076,0), (3096,0), (3246,0), (3378,0), (3432,0), (3540,0),
    (3812,0), (3996,0), (3810,0), (3786,0), (3624,0), (3624,0), (3318,0), (2974,0), (2726,0), (2812,0), (2886,0), (3014,0), (2868,0), (2722,0), (2916,0), (3120,0),
    (3060,0), (2946,0), (2988,0), (3038,0), (2970,0), (2964,0), (2880,0), (2668,0), (2702,0), (2688,0), (2566,0), (2582,0), (2662,0), (2600,0), (2602,0), (2816,0),
    (2734,0), (2868,0), (2870,0), (2742,0), (2748,0), (2850,0), (2770,0), (2790,0), (2772,0), (2708,0), (2568,0), (2860,0), (3018,0), (3020,0), (2974,0), (2696,0),
    (2736,0), (2694,0), (2800,0), (2820,0), (2762,0), (2904,0), (3246,0), (3438,0), (3616,0), (3516,0), (3594,0), (3294,0), (3186,0), (3038,0), (2932,0), (2988,0),
    (2970,0), (3176,0), (3444,0), (3496,0), (3276,0), (3468,0), (3452,0), (3378,0), (3408,0), (3504,0), (3700,0), (3654,0), (3596,0), (3744,0), (3732,0), (3618,0),
    (3526,0), (3420,0), (3566,0), (3600,0), (3400,0), (3504,0), (3230,0), (3148,0), (3456,0), (3194,0), (3330,0), (3346,0), (3386,0), (3174,0), (3042,0), (3264,0),
    (3154,0), (3152,0), (3300,0), (3178,0), (3350,0), (3430,0), (3494,0), (3528,0), (3642,0), (3658,0), (3642,0), (3470,0), (3258,0), (3388,0), (3444,0), (3398,0),
    (3544,0), (3366,0), (3362,0), (3466,0), (3632,0), (3438,0), (3252,0), (2910,0), (3192,0), (3076,0), (2982,0), (3288,0), (2876,0), (2860,0), (2748,0), (2640,0),
    (2666,0), (2652,0), (2724,0), (2820,0), (2614,0), (2732,0), (2632,0), (2520,0), (2642,0), (2626,0), (2508,0), (2594,0), (2460,0), (2358,0), (2412,0), (2446,0),
    (2382,0), (2622,0), (2598,0), (2570,0), (2580,0), (2500,0), (2424,0), (2610,0), (2298,0), (2552,0), (2554,0), (2582,0), (2572,0), (2708,0), (2712,0), (2590,0),
    (2646,0), (2432,0), (2400,0), (2430,0), (2430,0), (2368,0), (2436,0), (2538,0), (2366,0), (2284,0), (2268,0), (2358,0), (2312,0), (2338,0), (2400,0), (2294,0),
    (2148,0), (2122,0), (2022,0), (1974,0), (2100,0), (2210,0), (2280,0), (2302,0), (2388,0), (2616,0), (2660,0), (2584,0), (2474,0), (2410,0), (2630,0), (2662,0),
    (2844,0), (2862,0), (2948,0), (2956,0), (2930,0), (3100,0), (3000,0), (3020,0), (3186,0), (3112,0), (3246,0), (3234,0), (3228,0), (3332,0), (3262,0), (3338,0),
    (3262,0), (3278,0), (3292,0), (3516,0), (3432,0), (3356,0), (3466,0), (3584,0), (3774,0), (3792,0)]
  let c20 : List (ℕ × ℕ) := [(3984,998800), (3706,0), (3666,0), (3540,0), (3582,0), (3366,0), (3380,0), (3432,0), (3484,0), (3120,0), (3188,0), (3310,0), (3452,0), (3718,0), (3632,0), (3576,0),
    (3828,0), (3666,0), (3556,0), (3578,0), (4000,0), (4152,0), (4190,0), (4290,0), (4260,0), (4090,0), (4370,0), (4362,0), (4465,0), (4081,0), (4263,0), (4180,0),
    (4262,0), (4263,0), (4213,0), (3935,0), (4148,0), (4279,0), (4345,0), (4247,0), (4328,0), (4427,0), (4329,0), (4263,0), (4198,0), (4051,0), (3919,0), (3919,0),
    (3952,0), (4084,0), (4280,0), (4182,0), (4313,0), (4392,0), (4370,0), (4420,0), (4394,0), (4290,0), (4428,0), (4230,0), (4272,0), (4414,0), (4320,0), (4470,0),
    (4405,0), (4429,0), (4342,0), (4533,0), (4200,0), (4118,0), (4118,0), (4085,0), (4348,0), (4442,0), (4451,0), (4430,0), (3905,0), (4102,0), (4365,0), (4299,0),
    (4348,0), (4066,0), (4356,0), (4542,0), (4283,0), (4169,0), (4504,0), (4407,0), (4415,0), (4349,0), (4300,0), (4300,0), (4323,0), (4456,0), (4152,0), (4260,0),
    (4260,0), (4362,0), (4388,0), (4348,0), (4206,0), (4284,0), (4632,0), (4299,0), (4449,0), (4317,0), (4154,0), (4334,0), (4204,0), (4433,0), (4433,0), (4203,0),
    (4253,0), (3891,0), (3974,0), (4089,0), (3760,0), (3859,0), (3908,0), (3810,0), (3810,0), (3843,0), (3826,0), (3860,0), (3892,0), (3843,0), (3958,0), (3794,0),
    (3433,0), (3514,0), (3712,0), (3597,0), (3515,0), (3581,0), (3515,0), (3483,0), (3646,0), (3401,0), (3186,0), (3352,0), (3531,0), (3368,0), (3450,0), (3400,0),
    (3204,0), (3335,0), (3335,0), (3368,0), (3450,0), (3417,0), (3566,0), (3729,0), (3549,0), (3483,0), (3484,0), (3647,0), (3878,0), (4026,0), (3976,0), (3895,0),
    (3779,0), (3813,0), (3894,0), (3994,0), (3862,0), (3993,0), (3747,0), (3813,0), (3977,0), (4109,0), (4010,0), (4174,0), (4405,0), (4454,0), (4504,0), (4290,0),
    (4520,0), (4356,0), (4274,0), (4110,0), (4389,0), (4274,0), (4258,0), (4537,0), (4389,0), (4406,0), (4521,0), (4291,0), (4078,0), (4061,0), (4275,0), (4423,0),
    (4390,0), (4160,0), (4242,0), (4176,0), (4078,0), (4046,0), (4209,0), (4381,0), (4378,0), (4676,0), (4342,0), (4544,0), (4518,0), (4523,0), (4522,0), (4507,0),
    (4342,0), (4490,0), (4178,0), (4309,0), (4191,0), (4314,0), (4284,0), (4148,0), (4560,0), (4348,0), (4304,0), (4386,0), (4236,0), (4026,0), (4134,0), (4020,0),
    (3876,0), (3714,0), (3864,0), (3696,0), (3756,0), (3558,0), (3562,0), (3578,0), (3700,0), (3750,0), (3716,0), (3814,0), (4020,0), (3786,0), (4068,0), (4170,0),
    (4188,0), (4230,0), (4302,0), (4508,0), (4612,0), (4482,0)]
  let c21 : List (ℕ × ℕ) := [(4568,998700), (4561,0), (4280,0), (4181,0), (4279,0), (4082,0), (4165,0), (4213,0), (4099,0), (4165,0), (4181,0), (4214,0), (4445,0), (4214,0), (4133,0), (4198,0),
    (4033,0), (4001,0), (3836,0), (4017,0), (4034,0), (3919,0), (4116,0), (4017,0), (4215,0), (4068,0), (4314,0), (4231,0), (4265,0), (4150,0), (4380,0), (4677,0),
    (4414,0), (4446,0), (4397,0), (4447,0), (4423,0), (4442,0), (4606,0), (4563,0), (4398,0), (4578,0), (4481,0), (4447,0), (4447,0), (4349,0), (4398,0), (4184,0),
    (4168,0), (3739,0), (3872,0), (3739,0), (3559,0), (3871,0), (3789,0), (3789,0), (3889,0), (3838,0), (3872,0), (3674,0), (3773,0), (3922,0), (4069,0), (3971,0),
    (4054,0), (3839,0), (4087,0), (4086,0), (4186,0), (4053,0), (4120,0), (4318,0), (4400,0), (4449,0), (4516,0), (4433,0), (4384,0), (4285,0), (4351,0), (4318,0),
    (4698,0), (4368,0), (4137,0), (4318,0), (4335,0), (4451,0), (4451,0), (4238,0), (4074,0), (4116,0), (4158,0), (4168,0), (4302,0), (4146,0), (4152,0), (3912,0),
    (3858,0), (3710,0), (3658,0), (3632,0), (3820,0), (3870,0), (3818,0), (3876,0), (3940,0), (3984,0), (4062,0), (3908,0), (4164,0), (4108,0), (3930,0), (4052,0),
    (4066,0), (4140,0), (4086,0), (4220,0), (4260,0), (4116,0), (4182,0), (3880,0), (3968,0), (4228,0), (4140,0), (4296,0), (4284,0), (4362,0), (4274,0), (4500,0),
    (4606,0), (4502,0), (4308,0), (4488,0), (4512,0), (4318,0), (4476,0), (4556,0), (4414,0), (4356,0), (4454,0), (4500,0), (4258,0), (4392,0), (4146,0), (4064,0),
    (4104,0), (4060,0), (3804,0), (4070,0), (4180,0), (4202,0), (4368,0), (4260,0), (4540,0), (4700,0), (4620,0), (4692,0), (4641,0), (4572,0), (4390,0), (4308,0),
    (4440,0), (4159,0), (4325,0), (4456,0), (4507,0), (4556,0), (4564,0), (4626,0), (4474,0), (4802,0), (4545,0), (4639,0), (4557,0), (4613,0), (4662,0), (4674,0),
    (4474,0), (4472,0), (4564,0), (4626,0), (4530,0), (4374,0), (4508,0), (4536,0), (4362,0), (4324,0), (3896,0), (4002,0), (4186,0), (4050,0), (3980,0), (4252,0),
    (4268,0), (3826,0), (4116,0), (4082,0), (4122,0), (4194,0), (4054,0), (4218,0), (4272,0), (4100,0), (3828,0), (3582,0), (3976,0), (4176,0), (4086,0), (4092,0),
    (3906,0), (4080,0), (4200,0), (3956,0), (4290,0), (4468,0), (4430,0), (4278,0), (4480,0), (4554,0), (4706,0), (4714,0), (4676,0), (4692,0), (4643,0), (4511,0),
    (4627,0), (4462,0), (4676,0), (4279,0), (4420,0), (4658,0), (4771,0), (4463,0), (4313,0), (4413,0), (4346,0)]
  let c22 : List (ℕ × ℕ) := [(4297,999741), (4017,0), (4313,0), (4512,0), (4314,0), (4248,0), (4331,0), (4264,0), (4100,0), (4182,0), (4314,0), (4364,0), (4397,0), (4348,0), (4596,0), (4414,0),
    (4480,0), (4546,0), (4596,0), (4398,0), (4348,0), (4199,0), (4398,0), (4018,0), (4282,0), (4349,0), (4216,0), (4382,0), (4299,0), (4283,0), (4299,0), (4250,0),
    (4167,0), (4118,0), (4184,0), (4085,0), (4415,0), (4052,0), (4118,0), (4068,0), (4152,0), (4052,0), (4101,0), (4515,0), (4632,0), (4532,0), (4399,0), (4086,0),
    (4003,0), (4152,0), (3870,0), (3805,0), (3738,0), (3838,0), (3673,0), (3821,0), (3821,0), (3673,0), (3656,0), (3739,0), (3855,0), (3854,0), (3955,0), (4152,0),
    (4070,0), (4137,0), (4434,0), (4136,0), (4319,0), (4335,0), (4418,0), (4534,0), (4550,0), (4683,0), (4451,0), (4402,0), (4468,0), (4419,0), (4336,0), (4468,0),
    (4601,0), (4600,0), (4337,0), (4319,0), (4270,0), (4287,0), (4320,0), (4419,0), (4568,0), (4651,0), (4718,0), (4469,0), (4271,0), (4022,0), (3940,0), (3808,0),
    (3956,0), (3758,0), (3708,0), (3444,0), (3410,0), (3410,0), (3328,0), (3427,0), (3559,0), (3676,0), (3394,0), (3411,0), (3377,0), (3361,0), (3096,0), (3130,0),
    (3195,0), (2997,0), (2898,0), (3113,0), (3096,0), (3147,0), (3228,0), (3296,0), (3030,0), (3179,0), (3263,0), (3345,0), (3179,0), (3147,0), (3179,0), (3048,0),
    (3113,0), (3163,0), (3329,0), (3511,0), (3345,0), (3578,0), (3792,0), (3859,0), (3909,0), (3959,0), (3842,0), (3959,0), (4075,0), (3892,0), (3959,0), (3909,0),
    (4058,0), (4274,0), (4406,0), (4341,0), (4207,0), (4390,0), (4341,0), (4257,0), (4424,0), (4738,0), (4589,0), (4391,0), (4473,0), (4506,0), (4491,0), (4539,0),
    (4458,0), (4606,0), (4540,0), (4590,0), (4474,0), (4424,0), (4408,0), (4458,0), (4375,0), (4706,0), (4772,0), (4890,0), (4590,0), (4409,0), (4607,0), (4707,0),
    (4607,0), (4426,0), (4541,0), (4674,0), (4857,0), (4707,0), (4674,0), (4459,0), (4426,0), (4625,0), (4642,0), (4591,0), (4393,0), (4427,0), (4542,0), (4692,0),
    (4376,0), (4294,0), (4394,0), (4393,0), (4377,0), (4112,0), (4062,0), (3930,0), (3979,0), (3980,0), (3946,0), (3913,0), (3731,0), (3897,0), (4062,0), (3947,0),
    (4146,0), (4228,0), (4279,0), (4427,0), (4693,0), (4810,0), (4768,0), (4788,0), (4568,0), (4504,0), (4538,0), (4522,0), (4938,0), (4790,0), (4746,0), (4986,0),
    (4749,0), (4744,0), (4727,0), (4800,0), (4606,0), (4568,0), (4774,0), (4974,0), (4546,0), (4877,0), (4795,0), (4794,0), (4906,0), (4850,0), (4811,0)]
  let c23 : List (ℕ × ℕ) := [(4795,996467), (4845,0), (4912,0), (4828,0), (4862,0), (4746,0), (4695,0), (4597,0), (4729,0), (4597,0), (4796,0), (4912,0), (4696,0), (4564,0), (4581,0), (4613,0),
    (4216,0), (4017,0), (4281,0), (4515,0), (4614,0), (4780,0), (4482,0), (4597,0), (4482,0), (4332,0), (4615,0), (4399,0), (4183,0), (4333,0), (4332,0), (4433,0),
    (4449,0), (4415,0), (4317,0), (4217,0), (4532,0), (4599,0), (4366,0), (4035,0), (4150,0), (4068,0), (4317,0), (3952,0), (3802,0), (3919,0), (3786,0), (3786,0),
    (4068,0), (4051,0), (3969,0), (4317,0), (4318,0), (4318,0), (4483,0), (4368,0), (4218,0), (4268,0), (4318,0), (4634,0), (4600,0), (4202,0), (4534,0), (4501,0),
    (4551,0), (4701,0), (4733,0), (4635,0), (4385,0), (4534,0), (4618,0), (4701,0), (4618,0), (4801,0), (4984,0), (4684,0), (4536,0), (4369,0), (4020,0), (4071,0),
    (4070,0), (3622,0), (3721,0), (3772,0), (3921,0), (3688,0), (3822,0), (3788,0), (3822,0), (3655,0), (3755,0), (3722,0), (3606,0), (3789,0), (3772,0), (3788,0),
    (3706,0), (3756,0), (3622,0), (3706,0), (3773,0), (3805,0), (3673,0), (4121,0), (4155,0), (3922,0), (4139,0), (4354,0), (4271,0), (4338,0), (3939,0), (3790,0),
    (3673,0), (3890,0), (3873,0), (3872,0), (3840,0), (4039,0), (3907,0), (3956,0), (4322,0), (4338,0), (4472,0), (4289,0), (4439,0), (4339,0), (3956,0), (4290,0),
    (4106,0), (4090,0), (4106,0), (3957,0), (3941,0), (3940,0), (3608,0), (3525,0), (3542,0), (3591,0), (3575,0), (3592,0), (3591,0), (3243,0), (3209,0), (3442,0),
    (3409,0), (3525,0), (3792,0), (3924,0), (3958,0), (3908,0), (4024,0), (4091,0), (4108,0), (4274,0), (4175,0), (4008,0), (4008,0), (3975,0), (3992,0), (4191,0),
    (4025,0), (4225,0), (4291,0), (4258,0), (4059,0), (4142,0), (4141,0), (4325,0), (4242,0), (4225,0), (4392,0), (4358,0), (4126,0), (3976,0), (3926,0), (4026,0),
    (4076,0), (3960,0), (4076,0), (3976,0), (4109,0), (4193,0), (4376,0), (4475,0), (4293,0), (4260,0), (4492,0), (4343,0), (4443,0), (4343,0), (4459,0), (4410,0),
    (4559,0), (4410,0), (4893,0), (5075,0), (4926,0), (4643,0), (4727,0), (4818,0), (5026,0), (4985,0), (4793,0), (4827,0), (4810,0), (4926,0), (4611,0), (4527,0),
    (4578,0), (4677,0), (4511,0), (4827,0), (4628,0), (4528,0), (4278,0), (4362,0), (4511,0), (4462,0), (4495,0), (4578,0), (4462,0), (4678,0), (4495,0), (4445,0),
    (4562,0), (4362,0), (4513,0), (4795,0), (4579,0), (4511,0), (4626,0), (4888,0), (4664,0), (4380,0)]
  let c24 : List (ℕ × ℕ) := [(4378,998940), (4490,0), (4714,0), (4380,0), (4716,0), (4488,0), (4154,0), (4162,0), (4238,0), (4230,0), (4152,0), (3988,0), (4080,0), (4016,0), (4174,0), (4298,0),
    (4728,0), (4636,0), (4388,0), (4260,0), (4236,0), (4180,0), (4044,0), (4032,0), (4256,0), (4204,0), (3980,0), (4024,0), (4026,0), (4254,0), (4002,0), (4238,0),
    (4180,0), (4166,0), (4246,0), (4184,0), (4146,0), (4354,0), (4410,0), (4386,0), (4598,0), (4570,0), (4700,0), (4884,0), (5020,0), (5096,0), (4950,0), (4815,0),
    (4716,0), (4750,0), (4666,0), (4550,0), (4549,0), (4433,0), (4150,0), (4400,0), (4500,0), (4283,0), (4567,0), (4800,0), (4884,0), (4767,0), (4617,0), (4533,0),
    (4634,0), (4551,0), (4351,0), (4467,0), (4567,0), (4601,0), (4551,0), (4568,0), (4868,0), (4988,0), (5028,0), (4968,0), (4490,0), (4444,0), (4310,0), (4134,0),
    (4492,0), (4158,0), (4332,0), (4572,0), (4350,0), (4470,0), (4728,0), (4868,0), (4746,0), (4696,0), (4688,0), (4674,0), (4750,0), (4538,0), (4398,0), (4212,0),
    (3892,0), (3782,0), (3886,0), (4058,0), (4192,0), (4188,0), (4074,0), (4140,0), (4040,0), (4006,0), (4116,0), (4086,0), (4194,0), (4418,0), (4300,0), (4140,0),
    (4028,0), (3672,0), (3730,0), (3668,0), (3628,0), (3656,0), (3454,0), (3224,0), (3036,0), (2892,0), (3112,0), (3090,0), (3266,0), (3466,0), (3494,0), (3432,0),
    (3400,0), (3410,0), (3672,0), (3510,0), (3276,0), (3316,0), (2930,0), (3030,0), (3226,0), (3344,0), (3388,0), (3272,0), (3168,0), (3030,0), (3202,0), (3014,0),
    (3004,0), (2916,0), (3012,0), (2858,0), (2886,0), (2938,0), (3050,0), (3396,0), (3306,0), (3436,0), (3332,0), (3408,0), (3444,0), (3250,0), (3098,0), (3250,0),
    (3068,0), (2962,0), (2946,0), (2882,0), (3010,0), (3050,0), (3400,0), (3420,0), (3534,0), (3434,0), (3832,0), (3798,0), (3660,0), (3960,0), (3870,0), (3770,0),
    (3754,0), (3692,0), (3486,0), (3504,0), (3616,0), (3498,0), (3594,0), (3782,0), (3844,0), (3686,0), (3870,0), (3850,0), (3738,0), (3732,0), (3806,0), (3864,0),
    (4146,0), (4368,0), (4426,0), (4446,0), (4532,0), (4540,0), (4526,0), (4354,0), (4322,0), (4158,0), (3700,0), (3570,0), (3572,0), (3826,0), (3834,0), (3608,0),
    (3888,0), (3888,0), (3976,0), (4014,0), (4202,0), (4128,0), (4230,0), (4356,0), (4534,0), (4452,0), (4698,0), (4494,0), (4212,0), (4046,0), (4054,0), (4076,0),
    (4102,0), (4248,0), (4394,0), (4266,0), (4360,0), (4200,0), (4292,0), (4522,0), (4668,0), (4556,0), (4536,0), (4486,0), (4578,0), (4200,0), (4134,0), (4038,0),
    (4008,0), (3630,0), (3516,0), (3420,0), (3344,0), (3360,0), (3222,0), (3204,0), (3228,0)]
  let c25 : List (ℕ × ℕ) := [(3040,998082), (2912,0), (2944,0), (2976,0), (2946,0), (3072,0), (2892,0), (2946,0), (3158,0), (3234,0), (3258,0), (3342,0), (3310,0), (3402,0), (3336,0), (3510,0),
    (3794,0), (3634,0), (3524,0), (3612,0), (3834,0), (3876,0), (3894,0), (3684,0), (3616,0), (3786,0), (4014,0), (4170,0), (4136,0), (4180,0), (4484,0), (4762,0),
    (4494,0), (4268,0), (4162,0), (4244,0), (4150,0), (4290,0), (4262,0), (4432,0), (4376,0), (4446,0), (4470,0), (4080,0), (4170,0), (4254,0), (4552,0), (4478,0),
    (4696,0), (4836,0), (4638,0), (4550,0), (4716,0), (5248,0), (5000,0), (5128,0), (5286,0), (5134,0), (5033,0), (5141,0), (4986,0), (5218,0), (4742,0), (4524,0),
    (4144,0), (4244,0), (4456,0), (4206,0), (4316,0), (4074,0), (3870,0), (4036,0), (4052,0), (3916,0), (3876,0), (4028,0), (3910,0), (3626,0), (3816,0), (4014,0),
    (3822,0), (3624,0), (3630,0), (3556,0), (3480,0), (3314,0), (3274,0), (3162,0), (3348,0), (3236,0), (3636,0), (3442,0), (3656,0), (3682,0), (3654,0), (4140,0),
    (4244,0), (4230,0), (4240,0), (4272,0), (4232,0), (4368,0), (4350,0), (4390,0), (4368,0), (4304,0), (4180,0), (4010,0), (3876,0), (3862,0), (4064,0), (4368,0),
    (4326,0), (4414,0), (4098,0), (3950,0), (4018,0), (4104,0), (4308,0), (4200,0), (4064,0), (4194,0), (4566,0), (4698,0), (4668,0), (4824,0), (4696,0), (4908,0),
    (5160,0), (5160,0), (5276,0), (5098,0), (5126,0), (5254,0), (5090,0), (5172,0), (4996,0), (5232,0), (5118,0), (4952,0), (5296,0), (5064,0), (5000,0), (5178,0),
    (4954,0), (4734,0), (4692,0), (4490,0), (4714,0), (4568,0), (4662,0), (4476,0), (4584,0), (4536,0), (4564,0), (4580,0), (4356,0), (4488,0), (4246,0), (4088,0),
    (3888,0), (3930,0), (3924,0), (3876,0), (3834,0), (3966,0), (4050,0), (4374,0), (4710,0), (4680,0), (4554,0), (4764,0), (4756,0), (4640,0), (4744,0), (4890,0),
    (4766,0), (4606,0), (4284,0), (4224,0), (4140,0), (4310,0), (4302,0), (4270,0), (4224,0), (4044,0), (4146,0), (4064,0), (3928,0), (4242,0), (4320,0), (4128,0),
    (4184,0), (4504,0), (4464,0), (4598,0), (4642,0), (4700,0), (4710,0), (4552,0), (4436,0), (4584,0), (4348,0), (4652,0), (4594,0), (4334,0), (4360,0), (4350,0),
    (4430,0), (4110,0), (4072,0), (4190,0), (4156,0), (4650,0), (4772,0), (4860,0), (4680,0), (5328,0), (5052,0), (4818,0), (5022,0), (4960,0), (4746,0), (4466,0),
    (4416,0), (4278,0), (4210,0), (4190,0), (4284,0), (4500,0), (4290,0), (4498,0), (4694,0)]
  let c26 : List (ℕ × ℕ) := [(4690,995460), (4484,0), (4342,0), (4464,0), (4236,0), (4472,0), (4642,0), (4464,0), (4614,0), (4698,0), (4944,0), (4820,0), (4516,0), (4632,0), (4518,0), (4500,0),
    (4410,0), (4524,0), (4586,0), (4960,0), (4850,0), (4812,0), (4620,0), (4558,0), (4622,0), (4656,0), (4776,0), (5070,0), (5374,0), (5292,0), (4962,0), (4860,0),
    (5120,0), (4860,0), (4962,0), (4918,0), (4932,0), (4908,0), (4772,0), (4918,0), (4962,0), (4854,0), (5192,0), (5068,0), (5022,0), (4938,0), (4806,0), (4728,0),
    (5388,0), (5204,0), (5448,0), (5243,0), (5345,0), (5298,0), (5412,0), (5168,0), (5340,0), (5184,0), (5130,0), (5286,0), (5130,0), (5322,0), (5328,0), (5393,0),
    (5252,0), (5252,0), (5068,0), (5247,0), (5118,0), (5232,0), (4902,0), (4862,0), (4828,0), (5078,0), (5200,0), (5312,0), (4926,0), (4932,0), (4872,0), (5032,0),
    (5054,0), (5176,0), (4788,0), (4482,0), (4466,0), (4810,0), (4842,0), (4692,0), (4440,0), (4518,0), (4176,0), (4482,0), (4482,0), (4332,0), (4236,0), (4068,0),
    (3984,0), (4166,0), (4086,0), (3826,0), (3918,0), (4370,0), (4446,0), (4288,0), (4148,0), (4348,0), (4524,0), (4748,0), (4930,0), (4560,0), (4742,0), (4822,0),
    (4568,0), (4858,0), (4898,0), (4966,0), (5024,0), (4894,0), (5250,0), (5226,0), (5450,0), (5344,0), (5206,0), (5206,0), (5173,0), (4820,0), (4786,0), (4669,0),
    (4569,0), (4887,0), (4820,0), (5140,0), (4888,0), (5038,0), (5325,0), (5442,0), (5325,0), (5207,0), (5039,0), (4922,0), (5006,0), (4871,0), (4788,0), (5090,0),
    (4989,0), (4939,0), (4839,0), (4805,0), (4905,0), (5107,0), (5293,0), (5309,0), (5477,0), (5225,0), (4990,0), (4890,0), (4940,0), (4889,0), (5125,0), (5377,0),
    (5360,0), (5411,0), (5345,0), (5474,0), (5380,0), (5293,0), (5201,0), (5210,0), (4942,0), (4940,0), (4854,0), (5146,0), (5016,0), (4838,0), (5052,0), (5112,0),
    (5196,0), (5044,0), (4950,0), (4860,0), (4946,0), (5082,0), (5112,0), (5206,0), (5060,0), (4762,0), (4748,0), (5290,0), (5460,0), (5210,0), (5290,0), (5144,0),
    (4930,0), (4838,0), (4824,0), (4734,0), (5022,0), (4752,0), (4768,0), (4604,0), (4426,0), (4472,0), (4752,0)]
  let c27 : List (ℕ × ℕ) := [(4978,996013), (4766,0), (4692,0), (4692,0), (4680,0), (4548,0), (4620,0), (4582,0), (4722,0), (4508,0), (4620,0), (4516,0), (4374,0), (4160,0), (4362,0), (4254,0),
    (4294,0), (4170,0), (4368,0), (4424,0), (4356,0), (4294,0), (4140,0), (4110,0), (4298,0), (4218,0), (4144,0), (4184,0), (4032,0), (4224,0), (4080,0), (4228,0),
    (4332,0), (4368,0), (4518,0), (4410,0), (4460,0), (4720,0), (4914,0), (4908,0), (4662,0), (4718,0), (4756,0), (4532,0), (4252,0), (4296,0), (4046,0), (3786,0),
    (4120,0), (4088,0), (4414,0), (4488,0), (4242,0), (4550,0), (4818,0), (5064,0), (5160,0), (5244,0), (5082,0), (4900,0), (4748,0), (4840,0), (4940,0), (5004,0),
    (4726,0), (4862,0), (5322,0), (5166,0), (4852,0), (4914,0), (5114,0), (5232,0), (5332,0), (5070,0), (5088,0), (4808,0), (5104,0), (5358,0), (5442,0), (5532,0),
    (5430,0), (5424,0), (5426,0), (5188,0), (5022,0), (5178,0), (5100,0), (4916,0), (4884,0), (5088,0), (5158,0), (5094,0), (5400,0), (5610,0), (5414,0), (5455,0),
    (5287,0), (5522,0), (5253,0), (5069,0), (4916,0), (4967,0), (5220,0), (5220,0), (5119,0), (5355,0), (5287,0), (5069,0), (4749,0), (4883,0), (5069,0), (5069,0),
    (5271,0), (4951,0), (5153,0), (5464,0), (5601,0), (5070,0), (5069,0), (5171,0), (5137,0), (5154,0), (5170,0), (5289,0), (5289,0), (5474,0), (5323,0), (5222,0),
    (5399,0), (5466,0), (5609,0), (5256,0), (5424,0), (5121,0), (5122,0), (5514,0), (5570,0), (5408,0), (5173,0), (4902,0), (5459,0), (5290,0), (4987,0), (5206,0),
    (5409,0), (5234,0), (5070,0), (5108,0), (4998,0), (4864,0), (4782,0), (4640,0), (4686,0), (4722,0), (4540,0), (4740,0), (4688,0), (4758,0), (4876,0), (4754,0),
    (4746,0), (4614,0), (4764,0), (4948,0), (4730,0), (4914,0), (5094,0), (4906,0), (5096,0), (4812,0), (4938,0), (5088,0), (5196,0), (5458,0), (5426,0), (5713,0),
    (5411,0), (5232,0), (5364,0), (5262,0), (5430,0), (5298,0), (5220,0), (5220,0), (5044,0), (4968,0), (5084,0), (5160,0), (5094,0), (5244,0), (5512,0), (5456,0),
    (5412,0), (5388,0), (5280,0), (5494,0), (5678,0), (5329,0), (5446,0), (5533,0), (5647,0)]
  let c28 : List (ℕ × ℕ) := [(5446,996137), (5160,0), (5312,0), (5505,0), (5378,0), (5674,0), (5472,0), (5288,0), (5160,0), (4966,0), (5082,0), (5312,0), (5232,0), (5058,0), (5052,0), (5124,0),
    (4966,0), (4790,0), (5050,0), (5160,0), (5060,0), (5268,0), (5290,0), (5360,0), (5640,0), (5410,0), (5420,0), (5556,0), (5356,0), (5280,0), (5298,0), (5490,0),
    (5352,0), (5210,0), (5334,0), (5664,0), (5569,0), (5196,0), (5231,0), (5483,0), (5669,0), (5450,0), (5164,0), (5264,0), (5383,0), (5332,0), (5231,0), (5079,0),
    (5096,0), (5029,0), (4759,0), (4725,0), (4692,0), (4506,0), (4742,0), (4877,0), (4827,0), (5096,0), (5080,0), (5418,0), (5572,0), (5516,0), (5524,0), (5432,0),
    (5610,0), (5640,0), (5627,0), (5543,0), (5634,0), (5635,0), (5503,0), (5419,0), (5722,0), (5385,0), (5250,0), (5436,0), (5470,0), (5385,0), (5487,0), (5503,0),
    (5667,0), (5628,0), (5605,0), (5268,0), (5669,0), (5626,0), (5217,0), (5454,0), (5268,0), (5352,0), (5471,0), (5364,0), (5306,0), (5172,0), (5098,0), (5046,0),
    (4808,0), (4678,0), (4910,0), (4810,0), (4782,0), (5402,0), (5484,0), (5746,0), (5569,0), (5709,0), (5421,0), (5607,0), (5574,0), (5523,0), (5641,0), (5388,0),
    (5675,0), (5524,0), (5354,0), (5473,0), (5640,0), (5632,0), (5514,0), (5432,0), (5208,0), (5524,0), (5438,0), (5382,0), (5506,0), (5612,0), (5620,0), (5730,0),
    (5423,0), (5339,0), (5643,0), (5389,0), (5490,0), (5548,0), (5720,0), (5580,0), (5472,0), (5466,0), (5190,0), (5368,0), (5454,0), (5310,0), (5408,0), (5422,0),
    (4970,0), (5016,0), (4864,0), (5282,0), (5470,0), (5030,0), (5328,0), (5068,0), (4878,0), (4970,0), (4822,0), (4868,0), (5284,0), (5180,0), (5010,0), (5250,0),
    (5058,0), (4938,0), (5166,0), (5058,0), (5152,0), (4946,0), (5028,0), (5116,0), (4874,0), (5020,0), (4892,0), (4890,0), (4938,0), (4624,0), (4808,0), (4998,0),
    (4972,0), (4980,0), (4892,0), (4806,0), (4776,0), (4638,0), (4552,0), (4356,0), (4142,0), (3922,0), (3678,0), (3746,0), (4026,0), (3768,0), (3972,0)]
  let c29 : List (ℕ × ℕ) := [(4176,996939), (4044,0), (4224,0), (4246,0), (4394,0), (4200,0), (3966,0), (4320,0), (4080,0), (4144,0), (4310,0), (4236,0), (4386,0), (4174,0), (4040,0), (3978,0),
    (3706,0), (3734,0), (3690,0), (3436,0), (3270,0), (3302,0), (3388,0), (3522,0), (3578,0), (3832,0), (3954,0), (3624,0), (3842,0), (4200,0), (4264,0), (4548,0),
    (4596,0), (4610,0), (4714,0), (5000,0), (4948,0), (4820,0), (4998,0), (4924,0), (4896,0), (4782,0), (4820,0), (4822,0), (5072,0), (5148,0), (5106,0), (4932,0),
    (5032,0), (5138,0), (4912,0), (5012,0), (5070,0), (5404,0), (5654,0), (5542,0), (5634,0), (5873,0), (5634,0), (5584,0), (5331,0), (5431,0), (5551,0), (5313,0),
    (5483,0), (5297,0), (5449,0), (5415,0), (5348,0), (5500,0), (5111,0), (5128,0), (5162,0), (5365,0), (5348,0), (5331,0), (5551,0), (5777,0), (5750,0), (5467,0),
    (5416,0), (4976,0), (5044,0), (5112,0), (5028,0), (5010,0), (4977,0), (5180,0), (5010,0), (5096,0), (4807,0), (4656,0), (4960,0), (4841,0), (4859,0), (4656,0),
    (4943,0), (4842,0), (4673,0), (4588,0), (4486,0), (4165,0), (4335,0), (4148,0), (4334,0), (4351,0), (4200,0), (4486,0), (4335,0), (4352,0), (4317,0), (4623,0),
    (4284,0), (4402,0), (4488,0), (4368,0), (4369,0), (4301,0), (4539,0), (4470,0), (4606,0), (4420,0), (4844,0), (4877,0), (4860,0), (4861,0), (5080,0), (5149,0),
    (5030,0), (5352,0), (5335,0), (5114,0), (5403,0), (5386,0), (5556,0), (5267,0), (5217,0), (5048,0), (5183,0), (5556,0), (5844,0), (5759,0), (5285,0), (5201,0),
    (5115,0), (5015,0), (5031,0), (5167,0), (5065,0), (5048,0), (5489,0), (5286,0), (5404,0), (5591,0), (5608,0), (5858,0), (5781,0), (5710,0), (5608,0), (5687,0),
    (5748,0), (5792,0), (5778,0), (5766,0), (5854,0), (5787,0), (5728,0), (5625,0), (5542,0), (5592,0), (5490,0), (5271,0), (5304,0), (5321,0), (5254,0), (5118,0),
    (5033,0), (4932,0), (5085,0), (5186,0), (5440,0), (5542,0), (5678,0), (5509,0), (5678,0), (5457,0), (5526,0), (5611,0), (5627,0), (5708,0), (5971,0), (5679,0),
    (5516,0), (5784,0), (5766,0), (5786,0), (5784,0), (5912,0), (5628,0), (5815,0)]
  let c30 : List (ℕ × ℕ) := [(5730,995387), (5612,0), (5866,0), (5663,0), (5696,0), (5510,0), (5528,0), (5646,0), (5470,0), (5464,0), (5382,0), (5292,0), (5148,0), (5408,0), (5292,0), (5338,0),
    (5126,0), (5070,0), (5400,0), (5410,0), (5220,0), (5150,0), (5526,0), (5598,0), (5854,0), (5756,0), (5736,0), (5460,0), (5760,0), (5980,0), (5648,0), (5648,0),
    (5767,0), (5665,0), (5682,0), (5665,0), (5609,0), (5052,0), (5070,0), (5264,0), (5544,0), (5812,0), (5951,0), (5734,0), (5920,0), (5496,0), (5666,0), (5633,0),
    (5802,0), (5378,0), (5632,0), (5700,0), (5531,0), (5514,0), (5531,0), (5718,0), (5718,0), (5550,0), (5676,0), (5924,0), (5716,0), (5600,0), (5340,0), (5350,0),
    (5298,0), (5136,0), (5448,0), (5516,0), (5386,0), (5654,0), (5184,0), (5112,0), (5224,0), (5064,0), (4838,0), (4834,0), (5186,0), (5458,0), (5642,0), (6018,0),
    (5782,0), (5852,0), (5961,0), (5669,0), (5788,0), (5466,0), (5703,0), (5839,0), (5958,0), (5720,0), (5748,0), (5418,0), (5230,0), (5510,0), (5262,0), (5548,0),
    (5498,0), (5532,0), (5746,0), (5892,0), (5951,0), (5806,0), (5755,0), (5848,0), (5620,0), (5622,0), (5550,0), (5718,0), (5760,0), (5678,0), (5812,0), (5762,0),
    (6087,0), (5519,0), (5752,0), (5628,0), (5910,0), (5830,0), (5870,0), (5572,0), (5738,0), (5910,0), (5957,0), (5859,0), (5978,0), (5750,0), (5602,0), (5558,0),
    (5662,0), (5748,0), (5658,0), (5628,0), (5694,0), (5832,0), (5954,0), (5926,0), (5640,0), (5724,0), (5622,0), (5572,0), (5385,0), (5640,0), (5419,0), (5639,0),
    (5691,0), (5555,0), (5623,0), (5844,0), (5794,0), (5623,0), (5555,0), (5573,0), (5420,0), (5352,0), (5725,0), (5743,0), (5386,0), (5233,0), (5386,0), (4928,0),
    (4758,0), (4808,0), (4894,0), (4843,0), (4978,0), (5013,0), (5064,0), (5200,0), (5250,0), (5200,0), (5302,0), (5710,0), (5965,0), (5591,0), (5659,0), (5762,0),
    (5608,0), (5744,0), (5745,0)]
  let c31 : List (ℕ × ℕ) := [(5473,994381), (5319,0), (5252,0), (5337,0), (5269,0), (5116,0), (5286,0), (5252,0), (5422,0), (5525,0), (5796,0), (5898,0), (5695,0), (5779,0), (5729,0), (5541,0),
    (5899,0), (5644,0), (5797,0), (6001,0), (5848,0), (5874,0), (6078,0), (5899,0), (5967,0), (5594,0), (5322,0), (5304,0), (5543,0), (5594,0), (5084,0), (4777,0),
    (5033,0), (5186,0), (5152,0), (5459,0), (5441,0), (5866,0), (5986,0), (5951,0), (5680,0), (5850,0), (5799,0), (5985,0), (5885,0), (5731,0), (5697,0), (5918,0),
    (5765,0), (5726,0), (5728,0), (5952,0), (5856,0), (5718,0), (5984,0), (5728,0), (5828,0), (5436,0), (5380,0), (5246,0), (5512,0), (5330,0), (5080,0), (5210,0),
    (5092,0), (5328,0), (5298,0), (5462,0), (5178,0), (5392,0), (5430,0), (5240,0), (5190,0), (5220,0), (5458,0), (5520,0), (5268,0), (5310,0), (5084,0), (5098,0),
    (4998,0), (4854,0), (4908,0), (4628,0), (4954,0), (5070,0), (4902,0), (4844,0), (5194,0), (5250,0), (5280,0), (5780,0), (5638,0), (5874,0), (5780,0), (5566,0),
    (5364,0), (5496,0), (5682,0), (5600,0), (5398,0), (5424,0), (5718,0), (5420,0), (5506,0), (5430,0), (5424,0), (5228,0), (5028,0), (5260,0), (5420,0), (5430,0),
    (5340,0), (5034,0), (5496,0), (5512,0), (5472,0), (5616,0), (5742,0), (5814,0), (5870,0), (5806,0), (5514,0), (5736,0), (5814,0), (5690,0), (5974,0), (5774,0),
    (5938,0), (5658,0), (5412,0), (5340,0), (5100,0), (4830,0), (4788,0), (4914,0), (4980,0), (4706,0), (4632,0), (4842,0), (4476,0), (4320,0), (4402,0), (4854,0),
    (4970,0), (4836,0), (4968,0), (4726,0), (5090,0), (5044,0), (4610,0), (4422,0), (4398,0), (4632,0), (4552,0), (4400,0), (4818,0), (5034,0), (4974,0), (4720,0),
    (4862,0), (5100,0), (5134,0), (5474,0), (5406,0), (5574,0), (5656,0), (5286,0), (5268,0), (5346,0), (5094,0), (4956,0), (5268,0), (5252,0), (5184,0), (5184,0),
    (5376,0), (5302,0), (5300,0), (5938,0), (5766,0), (5970,0), (5978,0), (6156,0), (6033,0)]
  let c32 : List (ℕ × ℕ) := [(6007,998503), (5744,0), (5742,0), (5614,0), (5270,0), (5370,0), (5544,0), (5506,0), (5864,0), (5400,0), (5362,0), (5394,0), (5282,0), (5322,0), (5808,0), (5892,0),
    (6156,0), (6067,0), (5835,0), (5838,0), (5742,0), (5750,0), (5668,0), (5520,0), (5502,0), (5682,0), (5478,0), (5250,0), (5024,0), (4900,0), (4800,0), (4964,0),
    (4780,0), (4946,0), (5254,0), (5472,0), (5994,0), (6188,0), (5862,0), (5980,0), (5988,0), (6152,0), (5884,0), (6096,0), (6164,0), (6085,0), (5677,0), (5864,0),
    (5694,0), (5591,0), (5524,0), (5148,0), (4995,0), (4995,0), (4723,0), (4722,0), (4910,0), (4944,0), (4911,0), (5387,0), (5234,0), (4876,0), (4945,0), (4552,0),
    (4808,0), (5047,0), (4996,0), (5149,0), (5252,0), (5184,0), (5235,0), (5439,0), (5405,0), (5099,0), (4996,0), (4860,0), (4860,0), (4588,0), (4587,0), (4621,0),
    (4741,0), (4894,0), (4861,0), (5133,0), (5150,0), (5014,0), (4980,0), (4793,0), (4860,0), (4622,0), (4349,0), (4435,0), (4315,0), (4349,0), (4554,0), (4639,0),
    (4810,0), (4844,0), (5151,0), (5220,0), (5304,0), (5356,0), (5288,0), (5084,0), (5066,0), (4861,0), (4726,0), (4588,0), (4487,0), (4418,0), (4691,0), (4692,0),
    (4913,0), (4981,0), (5050,0), (5135,0), (4998,0), (5101,0), (4914,0), (4675,0), (4862,0), (5135,0), (5187,0), (5306,0), (5221,0), (5323,0), (5136,0), (4744,0),
    (5067,0), (4710,0), (4982,0), (4743,0), (5017,0), (5358,0), (5392,0), (5426,0), (5290,0), (5068,0), (4813,0), (4539,0), (4300,0), (4369,0), (4761,0), (4864,0),
    (4591,0), (4590,0), (4745,0), (4761,0), (4983,0), (5103,0), (5274,0), (4983,0), (4540,0), (4711,0), (4984,0), (4813,0), (4898,0), (5189,0), (5189,0), (5171,0),
    (5360,0), (5206,0), (5155,0), (5172,0), (5291,0), (5121,0), (5394,0), (5480,0), (5582,0), (5633,0), (5821,0), (5668,0), (5684,0), (6078,0), (6043,0), (5788,0),
    (5685,0), (5872,0), (5805,0), (5600,0), (5566,0), (6010,0), (5805,0), (5924,0), (5566,0), (5618,0), (5668,0), (5703,0), (5840,0), (6215,0), (6010,0)]
  let c33 : List (ℕ × ℕ) := [(5874,995468), (5772,0), (5294,0), (5413,0), (5533,0), (5737,0), (5909,0), (5857,0), (6336,0), (5994,0), (6063,0), (5960,0), (5789,0), (5722,0), (5601,0), (5739,0),
    (5994,0), (5995,0), (5722,0), (5875,0), (5978,0), (5842,0), (5756,0), (5483,0), (5739,0), (5876,0), (5859,0), (5688,0), (5586,0), (5551,0), (5825,0), (6064,0),
    (6099,0), (6132,0), (5962,0), (5911,0), (5843,0), (6030,0), (5911,0), (5707,0), (5842,0), (5878,0), (5689,0), (5365,0), (5296,0), (5382,0), (5638,0), (5741,0),
    (5895,0), (5570,0), (5912,0), (5451,0), (4869,0), (4768,0), (4801,0), (4631,0), (4904,0), (4990,0), (5246,0), (5058,0), (5195,0), (5092,0), (5127,0), (5212,0),
    (5298,0), (4887,0), (4922,0), (5076,0), (5298,0), (5588,0), (5161,0), (5111,0), (5076,0), (4956,0), (5008,0), (5161,0), (5094,0), (5144,0), (5247,0), (5282,0),
    (5076,0), (5231,0), (5572,0), (6051,0), (6068,0), (6008,0), (6408,0), (6147,0), (5983,0), (5556,0), (5522,0), (5333,0), (5607,0), (5642,0), (5915,0), (6120,0),
    (5693,0), (5915,0), (5898,0), (6155,0), (6166,0), (6312,0), (6260,0), (6104,0), (6124,0), (6120,0), (5908,0), (5838,0), (5652,0), (5768,0), (5872,0), (6158,0),
    (5962,0), (5738,0), (5760,0), (5922,0), (6190,0), (6308,0), (6256,0), (6110,0), (6076,0), (6050,0), (5788,0), (6084,0), (5838,0), (5988,0), (5672,0), (6030,0),
    (5800,0), (5558,0), (5944,0), (6008,0), (6210,0), (5820,0), (5644,0), (5798,0), (6070,0), (6300,0), (6122,0), (6420,0), (6202,0), (5868,0), (5696,0), (5662,0),
    (6141,0), (5697,0), (5662,0), (5766,0), (6004,0), (5937,0), (5868,0), (5987,0), (6005,0), (5937,0), (5509,0), (5783,0), (5595,0), (5749,0), (5868,0), (5818,0),
    (5817,0), (5903,0), (6040,0), (6057,0), (6246,0), (6143,0), (6365,0), (5989,0), (6383,0), (6194,0), (6383,0), (6229,0), (6435,0)]
  let c34 : List (ℕ × ℕ) := [(6229,996508), (6332,0), (6151,0), (5958,0), (6158,0), (6312,0), (6036,0), (6186,0), (6006,0), (5964,0), (6036,0), (6070,0), (5912,0), (5880,0), (6208,0), (6414,0),
    (6275,0), (6291,0), (6214,0), (6156,0), (6174,0), (5894,0), (5820,0), (5622,0), (5254,0), (5238,0), (5318,0), (5550,0), (5692,0), (5712,0), (5618,0), (5460,0),
    (5398,0), (5438,0), (5202,0), (5082,0), (5082,0), (5296,0), (5348,0), (5344,0), (5138,0), (5322,0), (5298,0), (5838,0), (5530,0), (5804,0), (5808,0), (5718,0),
    (5736,0), (5548,0), (5768,0), (5950,0), (6098,0), (5892,0), (6198,0), (6156,0), (6478,0), (6278,0), (6079,0), (6249,0), (6510,0), (6251,0), (6508,0), (6029,0),
    (5960,0), (5960,0), (5960,0), (6149,0), (6200,0), (6115,0), (6063,0), (6235,0), (6166,0), (5773,0), (5841,0), (5995,0), (5790,0), (6047,0), (6218,0), (6115,0),
    (6064,0), (6202,0), (6115,0), (6224,0), (5984,0), (6246,0), (6444,0), (6350,0), (6339,0), (6442,0), (6339,0), (6133,0), (6048,0), (6031,0), (5672,0), (5928,0),
    (5980,0), (6219,0), (6203,0), (6185,0), (6100,0), (6306,0), (6426,0), (6186,0), (6365,0), (6452,0), (6272,0), (6096,0), (5988,0), (5490,0), (5112,0), (5390,0),
    (5688,0), (5932,0), (5754,0), (5612,0), (5638,0), (5634,0), (5820,0), (5978,0), (5814,0), (5878,0), (6318,0), (6180,0), (6230,0), (6534,0), (6313,0), (6255,0),
    (6098,0), (6660,0), (6201,0), (6181,0), (5642,0), (5154,0), (5254,0), (5108,0), (5848,0), (5696,0), (5530,0), (6084,0), (5822,0), (5824,0), (6134,0), (6190,0),
    (6114,0), (5772,0), (6296,0), (6178,0), (6404,0), (6382,0), (6506,0), (6156,0), (6035,0), (5864,0), (5847,0), (5847,0), (6276,0), (6430,0), (6465,0), (6121,0),
    (6291,0), (6168,0), (6148,0), (5966,0), (6006,0), (5814,0), (5986,0)]
  let c35 : List (ℕ × ℕ) := [(5982,994448), (5978,0), (6034,0), (6020,0), (5614,0), (5642,0), (5784,0), (5940,0), (6058,0), (6068,0), (6102,0), (6126,0), (5850,0), (5640,0), (5392,0), (5430,0),
    (5154,0), (5510,0), (5250,0), (5956,0), (6204,0), (6188,0), (6088,0), (6144,0), (5928,0), (6032,0), (5614,0), (5652,0), (6092,0), (6120,0), (6336,0), (6292,0),
    (6302,0), (6138,0), (5788,0), (5816,0), (5910,0), (6076,0), (6068,0), (6082,0), (6294,0), (6664,0), (6262,0), (6160,0), (6126,0), (6372,0), (6600,0), (6090,0),
    (6066,0), (5978,0), (5742,0), (5826,0), (6042,0), (6090,0), (5706,0), (5740,0), (5610,0), (5786,0), (5566,0), (5394,0), (5234,0), (5374,0), (5178,0), (5228,0),
    (4954,0), (4958,0), (5178,0), (5010,0), (5116,0), (5394,0), (5660,0), (5436,0), (5826,0), (5778,0), (5796,0), (5736,0), (6088,0), (5804,0), (5956,0), (5930,0),
    (6102,0), (6448,0), (6084,0), (6050,0), (6088,0), (5654,0), (5686,0), (5822,0), (5790,0), (5952,0), (5980,0), (6300,0), (6338,0), (6076,0), (5744,0), (5640,0),
    (5262,0), (5284,0), (5336,0), (5308,0), (5366,0), (5410,0), (5580,0), (5684,0), (5560,0), (5430,0), (5558,0), (5578,0), (5636,0), (5646,0), (5590,0), (5318,0),
    (5146,0), (5616,0), (5738,0), (5676,0), (5656,0), (5534,0), (5314,0), (5196,0), (5408,0), (5326,0), (5216,0), (5278,0), (5270,0), (5298,0), (5412,0), (5406,0),
    (5176,0), (5064,0), (5264,0), (5500,0), (6032,0), (5854,0), (5790,0), (5832,0), (5834,0), (5776,0), (5582,0), (5472,0), (5524,0), (5492,0), (5694,0), (6018,0),
    (6198,0), (6118,0), (6144,0), (6102,0), (5846,0), (5958,0), (6316,0), (6756,0), (6350,0), (6254,0), (6616,0), (6493,0), (6425,0), (6310,0), (6296,0), (6418,0),
    (6248,0), (6372,0), (6250,0), (6296,0), (6370,0), (6246,0), (6308,0), (6166,0), (5766,0), (5984,0), (6000,0)]
  let c36 : List (ℕ × ℕ) := [(6352,995135), (6582,0), (6260,0), (6526,0), (6622,0), (6393,0), (6427,0), (6490,0), (6444,0), (6446,0), (6442,0), (6540,0), (6492,0), (6380,0), (6406,0), (6374,0),
    (6534,0), (6394,0), (6686,0), (6469,0), (6463,0), (6205,0), (6205,0), (6515,0), (6291,0), (6412,0), (6446,0), (6361,0), (6343,0), (6292,0), (6498,0), (6447,0),
    (6120,0), (6051,0), (6155,0), (6120,0), (5897,0), (5742,0), (5915,0), (5862,0), (5811,0), (5915,0), (6155,0), (5897,0), (6190,0), (5915,0), (5502,0), (5932,0),
    (5348,0), (5193,0), (5107,0), (5003,0), (5451,0), (5365,0), (5554,0), (5486,0), (5537,0), (5657,0), (5985,0), (6122,0), (6225,0), (6449,0), (6294,0), (6380,0),
    (6415,0), (6569,0), (6347,0), (6535,0), (6206,0), (6072,0), (6336,0), (5748,0), (5882,0), (6190,0), (6468,0), (6384,0), (6408,0), (6654,0), (6588,0), (6450,0),
    (5935,0), (5969,0), (5968,0), (5832,0), (5642,0), (5797,0), (5763,0), (5677,0), (5574,0), (5694,0), (5986,0), (5935,0), (5987,0), (5746,0), (5574,0), (5626,0),
    (5712,0), (5987,0), (5970,0), (5987,0), (5764,0), (5953,0), (6091,0), (5884,0), (5678,0), (5472,0), (5746,0), (5644,0), (5764,0), (5919,0), (6006,0), (5798,0),
    (5834,0), (6057,0), (6091,0), (5937,0), (5713,0), (6040,0), (5817,0), (5937,0), (6092,0), (6058,0), (6264,0), (6075,0), (5954,0), (6282,0), (6316,0), (6299,0),
    (6299,0), (6361,0), (6216,0), (6174,0), (6314,0), (6610,0), (6707,0), (6420,0), (6351,0), (6145,0), (6007,0), (5973,0), (5784,0), (5921,0), (5526,0), (5801,0),
    (5491,0), (5474,0), (5354,0), (5388,0), (5388,0), (5458,0), (5353,0), (5458,0), (5922,0), (5922,0), (6215,0), (6524,0), (6370,0), (6577,0), (6353,0), (6566,0),
    (6794,0), (6543,0), (6474,0), (6732,0)]
  let c37 : List (ℕ × ℕ) := [(6449,999235), (6188,0), (5838,0), (5806,0), (5984,0), (6090,0), (5914,0), (5682,0), (5948,0), (5652,0), (5616,0), (5532,0), (5652,0), (5376,0), (5154,0), (5206,0),
    (5252,0), (4972,0), (5234,0), (5170,0), (5174,0), (5340,0), (5332,0), (5210,0), (5184,0), (5200,0), (5160,0), (4716,0), (4454,0), (4492,0), (4752,0), (4656,0),
    (4866,0), (4998,0), (5208,0), (4968,0), (4952,0), (4710,0), (4668,0), (4852,0), (4400,0), (4378,0), (4542,0), (4514,0), (4830,0), (5074,0), (4854,0), (4788,0),
    (4814,0), (4644,0), (4864,0), (4682,0), (4474,0), (4544,0), (4498,0), (4512,0), (4398,0), (4418,0), (4314,0), (4366,0), (4266,0), (4340,0), (4176,0), (4462,0),
    (4712,0), (4486,0), (4544,0), (4576,0), (4748,0), (4596,0), (4300,0), (4416,0), (4580,0), (4318,0), (4280,0), (4132,0), (4208,0), (4444,0), (4088,0), (4270,0),
    (4058,0), (3960,0), (3654,0), (3756,0), (3576,0), (3718,0), (3702,0), (3828,0), (3668,0), (3624,0), (3768,0), (3780,0), (3736,0), (4122,0), (4110,0), (4122,0),
    (3720,0), (3792,0), (3800,0), (3816,0), (3688,0), (3674,0), (3430,0), (3518,0), (3514,0), (3684,0), (3674,0), (4042,0), (4298,0), (4266,0), (4470,0), (4926,0),
    (5028,0), (5290,0), (4872,0), (4994,0), (5010,0), (4936,0), (4898,0), (5010,0), (4942,0), (4838,0), (5046,0), (5106,0), (5208,0), (5026,0), (4860,0), (4944,0),
    (5048,0), (4900,0), (4412,0), (4542,0), (4474,0), (4692,0), (4890,0), (4734,0), (4604,0), (4686,0), (4570,0), (4638,0), (4526,0), (4552,0), (4104,0), (3948,0),
    (4076,0), (4270,0), (4142,0), (4044,0), (3958,0), (3948,0), (4008,0), (4232,0), (4218,0), (3984,0), (3816,0), (3912,0), (3598,0), (3360,0), (3254,0), (3132,0),
    (3150,0), (3084,0), (2874,0), (2872,0), (2874,0), (3024,0), (3078,0), (3314,0), (2988,0), (3106,0), (3132,0), (3134,0), (3214,0), (3104,0), (3222,0), (3340,0),
    (3110,0), (3528,0), (3376,0), (3272,0), (3298,0), (3294,0), (3240,0), (3252,0), (2990,0), (3196,0), (3164,0), (3436,0), (3542,0), (3502,0), (3444,0), (3620,0),
    (3510,0), (3502,0), (3614,0), (3630,0), (3646,0), (3720,0), (3788,0), (4066,0), (3656,0), (3850,0), (3822,0), (3720,0), (3800,0), (3586,0), (3800,0), (3906,0),
    (3640,0), (3416,0), (3438,0), (3424,0), (3612,0), (3344,0), (3786,0), (3634,0), (3410,0), (3540,0), (3090,0), (3162,0), (3292,0), (3290,0), (3336,0), (3066,0),
    (2964,0), (3066,0), (2974,0), (2934,0), (2952,0), (3074,0), (2946,0), (3010,0), (2844,0), (2822,0), (2524,0), (2670,0), (2840,0), (2674,0), (2736,0), (2946,0),
    (3192,0), (2966,0)]
  let c38 : List (ℕ × ℕ) := [(3096,999750), (3124,0), (3102,0), (3158,0), (3094,0), (3036,0), (3272,0), (3412,0), (3240,0), (3236,0), (3310,0), (3312,0), (3422,0), (3738,0), (3774,0), (3790,0),
    (3906,0), (4080,0), (4322,0), (4060,0), (3948,0), (3852,0), (3788,0), (4002,0), (3768,0), (3792,0), (3598,0), (3770,0), (3912,0), (3870,0), (3756,0), (3886,0),
    (4260,0), (4728,0), (4682,0), (4518,0), (4800,0), (4776,0), (4600,0), (4674,0), (4962,0), (5088,0), (5238,0), (5204,0), (5484,0), (5230,0), (5222,0), (5110,0),
    (4838,0), (4876,0), (4848,0), (4782,0), (4514,0), (4654,0), (4706,0), (4860,0), (4950,0), (5100,0), (5224,0), (5586,0), (5402,0), (5512,0), (5538,0), (5330,0),
    (5548,0), (5496,0), (5588,0), (5476,0), (5286,0), (5298,0), (5192,0), (5064,0), (5506,0), (5606,0), (5842,0), (5810,0), (5802,0), (5538,0), (5040,0), (4762,0),
    (5040,0), (5240,0), (4996,0), (4914,0), (4794,0), (4866,0), (5256,0), (5082,0), (4880,0), (4792,0), (4874,0), (5010,0), (4824,0), (4720,0), (5148,0), (5078,0),
    (5104,0), (5226,0), (5340,0), (5004,0), (5090,0), (5106,0), (5170,0), (5240,0), (5220,0), (5112,0), (5128,0), (5354,0), (5406,0), (5332,0), (5408,0), (5470,0),
    (5690,0), (5740,0), (5670,0), (5850,0), (5994,0), (6218,0), (6222,0), (6220,0), (6432,0), (6518,0), (6358,0), (6360,0), (6728,0), (6904,0), (6808,0), (6822,0),
    (6490,0), (6172,0), (5966,0), (5902,0), (5852,0), (5814,0), (5902,0), (6054,0), (6228,0), (6242,0), (5868,0), (5928,0), (5848,0), (6074,0), (6082,0), (6068,0),
    (6040,0), (6116,0), (6232,0), (5778,0), (5490,0), (5882,0), (5874,0), (5650,0), (5418,0), (5730,0), (5918,0), (6240,0), (6240,0), (6034,0), (6336,0), (6054,0),
    (6216,0), (6564,0), (6548,0), (6286,0), (6252,0), (6180,0), (6080,0), (6528,0), (6510,0), (6184,0), (6096,0), (6072,0), (5972,0), (5950,0), (6020,0), (5866,0),
    (5814,0), (5396,0), (5502,0), (5400,0), (5542,0), (5336,0), (5160,0), (5484,0), (5772,0), (5694,0), (5832,0), (5662,0), (5672,0), (5538,0), (5766,0)]
  let c39 : List (ℕ × ℕ) := [(6016,995350), (5846,0), (5932,0), (5678,0), (5820,0), (5844,0), (5740,0), (5460,0), (5516,0), (5740,0), (5694,0), (5820,0), (5556,0), (5712,0), (5610,0), (5760,0),
    (6270,0), (6080,0), (6148,0), (6174,0), (6204,0), (6432,0), (6068,0), (6256,0), (6066,0), (5978,0), (6036,0), (6208,0), (6306,0), (5850,0), (5352,0), (5268,0),
    (5462,0), (5550,0), (5560,0), (5660,0), (5404,0), (5238,0), (5070,0), (5148,0), (5208,0), (5496,0), (5574,0), (5430,0), (5622,0), (5748,0), (5792,0), (5992,0),
    (6146,0), (6052,0), (6410,0), (6670,0), (6332,0), (5976,0), (5922,0), (6048,0), (6012,0), (6222,0), (6148,0), (6038,0), (6214,0), (6060,0), (5802,0), (5610,0),
    (5628,0), (5810,0), (5632,0), (5876,0), (5820,0), (5632,0), (5756,0), (5784,0), (5878,0), (5684,0), (5544,0), (5500,0), (5724,0), (5978,0), (5748,0), (5472,0),
    (5430,0), (5548,0), (5852,0), (5662,0), (5516,0), (5314,0), (5748,0), (5988,0), (5936,0), (5694,0), (5614,0), (5648,0), (5674,0), (5490,0), (5048,0), (5160,0),
    (5256,0), (5172,0), (5242,0), (5300,0), (5368,0), (5292,0), (5490,0), (5250,0), (5390,0), (5226,0), (5094,0), (5152,0), (5414,0), (5442,0), (5320,0), (5310,0),
    (5114,0), (5028,0), (5002,0), (4844,0), (4792,0), (4638,0), (4650,0), (4854,0), (4706,0), (4864,0), (4890,0), (4706,0), (4612,0), (4818,0), (4866,0), (5010,0),
    (5220,0), (5286,0), (5378,0), (5034,0), (4746,0), (4884,0), (5170,0), (5150,0), (4876,0), (5120,0), (4692,0), (4762,0), (4968,0), (4832,0), (4882,0), (4760,0),
    (5016,0), (4870,0), (4944,0), (4910,0), (4764,0), (5074,0), (5168,0), (5188,0), (5136,0), (5294,0), (5286,0), (5206,0), (5114,0), (4858,0), (5082,0), (5210,0),
    (5218,0), (5126,0), (5404,0), (5652,0), (5634,0), (5484,0), (5696,0), (5830,0), (5642,0), (5622,0), (5796,0), (5854,0), (5952,0), (5504,0), (5536,0), (5466,0),
    (5390,0), (5562,0), (5586,0), (5956,0), (5604,0)]
  let c40 : List (ℕ × ℕ) := [(5366,996384), (5298,0), (5196,0), (5080,0), (5112,0), (4800,0), (4670,0), (4704,0), (4764,0), (4696,0), (4764,0), (4716,0), (4676,0), (4840,0), (4640,0), (4852,0),
    (4706,0), (4852,0), (4904,0), (4878,0), (5058,0), (4920,0), (5302,0), (5618,0), (5554,0), (5688,0), (5798,0), (5620,0), (5870,0), (5512,0), (5700,0), (5648,0),
    (5770,0), (5790,0), (5778,0), (5546,0), (5350,0), (5700,0), (5610,0), (5504,0), (5556,0), (5676,0), (5512,0), (5442,0), (5426,0), (5250,0), (5188,0), (5262,0),
    (5252,0), (5166,0), (5080,0), (5250,0), (5432,0), (5470,0), (5274,0), (5574,0), (5670,0), (5540,0), (5446,0), (5448,0), (5360,0), (5152,0), (4968,0), (4926,0),
    (4904,0), (4932,0), (5200,0), (5214,0), (4950,0), (4824,0), (5040,0), (4872,0), (4710,0), (4854,0), (4746,0), (4854,0), (4782,0), (4500,0), (4572,0), (4662,0),
    (4550,0), (4558,0), (4692,0), (4598,0), (4626,0), (4426,0), (4560,0), (4236,0), (4440,0), (4208,0), (3970,0), (4112,0), (4014,0), (4206,0), (3952,0), (4148,0),
    (3844,0), (3876,0), (4172,0), (4050,0), (4030,0), (4002,0), (3954,0), (4004,0), (4038,0), (4032,0), (4032,0), (3928,0), (4272,0), (4074,0), (4022,0), (3868,0),
    (3692,0), (4204,0), (4158,0), (3806,0), (3766,0), (3908,0), (4102,0), (3960,0), (4290,0), (4256,0), (4248,0), (4626,0), (4788,0), (4902,0), (4936,0), (4878,0),
    (4700,0), (4744,0), (4620,0), (4242,0), (4166,0), (4294,0), (4236,0), (4200,0), (4308,0), (4652,0), (4752,0), (4536,0), (4596,0), (4660,0), (4616,0), (4890,0),
    (4762,0), (4770,0), (4818,0), (5034,0), (5100,0), (5000,0), (4824,0), (4972,0), (4934,0), (4896,0), (4632,0), (4798,0), (4874,0), (5038,0), (4890,0), (4752,0),
    (4890,0), (4656,0), (4830,0), (4692,0), (4550,0), (4738,0), (4758,0), (4796,0), (4948,0), (4868,0), (4980,0), (4848,0), (4750,0), (4572,0), (4464,0), (4406,0),
    (4312,0), (4346,0), (4174,0), (4206,0), (4284,0), (4338,0), (4514,0), (4698,0), (4642,0), (4508,0), (4338,0), (3964,0), (3776,0), (3822,0), (4030,0), (4062,0),
    (4014,0), (3804,0), (4100,0), (4158,0), (4074,0), (3880,0), (3870,0), (3876,0), (3780,0), (3948,0), (3950,0), (3756,0), (3768,0), (3598,0), (3684,0), (3728,0),
    (3810,0), (3936,0), (4134,0), (3862,0), (3920,0), (3868,0)]
  let c41 : List (ℕ × ℕ) := [(3896,997651), (3996,0), (3984,0), (4150,0), (4254,0), (4482,0), (4358,0), (4812,0), (5068,0), (4902,0), (5000,0), (4806,0), (4998,0), (5182,0), (4922,0), (5188,0),
    (4778,0), (5032,0), (4752,0), (4928,0), (5208,0), (5232,0), (5314,0), (5276,0), (5224,0), (5258,0), (5212,0), (5426,0), (5712,0), (5460,0), (5748,0), (5848,0),
    (5726,0), (5476,0), (6044,0), (5800,0), (5594,0), (5566,0), (5718,0), (5742,0), (5984,0), (5970,0), (5982,0), (5962,0), (6050,0), (6378,0), (6390,0), (6634,0),
    (6750,0), (6944,0), (6976,0), (7068,0), (6930,0), (6812,0), (6790,0), (7044,0), (7214,0), (7080,0), (7149,0), (6785,0), (6871,0), (7028,0), (7028,0), (7081,0),
    (7063,0), (7093,0), (7224,0), (7011,0), (6768,0), (6508,0), (6630,0), (6577,0), (6508,0), (6092,0), (5936,0), (6109,0), (5849,0), (5606,0), (5485,0), (5675,0),
    (5797,0), (5954,0), (5571,0), (5711,0), (5953,0), (6006,0), (5641,0), (5919,0), (5798,0), (5433,0), (5537,0), (5416,0), (5885,0), (5728,0), (5833,0), (6093,0),
    (5989,0), (6110,0), (6059,0), (6110,0), (6180,0), (6146,0), (6336,0), (6493,0), (6667,0), (6753,0), (6563,0), (6336,0), (6285,0), (6494,0), (6285,0), (6198,0),
    (6406,0), (6442,0), (6494,0), (6458,0), (6633,0), (6372,0), (6477,0), (6355,0), (6372,0), (6581,0), (6425,0), (6112,0), (5783,0), (5244,0), (5244,0), (5088,0),
    (5053,0), (5436,0), (5400,0), (5158,0), (5140,0), (5210,0), (4966,0), (5297,0), (5331,0), (5419,0), (5435,0), (5263,0), (4984,0), (5123,0), (4516,0), (4585,0),
    (4272,0), (4516,0), (4880,0), (4776,0), (4915,0), (4898,0), (4950,0), (5141,0), (5332,0), (5315,0), (5071,0), (5281,0), (5158,0), (4881,0), (4725,0), (4794,0),
    (4672,0), (4481,0), (4360,0), (4516,0), (4725,0), (4899,0), (5211,0), (5402,0), (5645,0), (5385,0), (5628,0), (5663,0), (5664,0), (5506,0), (5802,0)]
  let c42 : List (ℕ × ℕ) := [(5542,997379), (6063,0), (6323,0), (6081,0), (5889,0), (5664,0), (5820,0), (6150,0), (5941,0), (6133,0), (5994,0), (5924,0), (5699,0), (5542,0), (5699,0), (5456,0),
    (5577,0), (5577,0), (5473,0), (5508,0), (5491,0), (5299,0), (5074,0), (5334,0), (5144,0), (4969,0), (4918,0), (4969,0), (4935,0), (4657,0), (4883,0), (4987,0),
    (4657,0), (4727,0), (4917,0), (5283,0), (5109,0), (4900,0), (5057,0), (4988,0), (4675,0), (4744,0), (4727,0), (4970,0), (5179,0), (5074,0), (5283,0), (5440,0),
    (5040,0), (4918,0), (5145,0), (4779,0), (4832,0), (4762,0), (4953,0), (5006,0), (4988,0), (5110,0), (5231,0), (5301,0), (5336,0), (5145,0), (5405,0), (5528,0),
    (5440,0), (5562,0), (5684,0), (5389,0), (5006,0), (5162,0), (5441,0), (4954,0), (5024,0), (5041,0), (5214,0), (5476,0), (5441,0), (5441,0), (5545,0), (5633,0),
    (5545,0), (5511,0), (5459,0), (5111,0), (5163,0), (4972,0), (5111,0), (5076,0), (5268,0), (5372,0), (5563,0), (5477,0), (5946,0), (5911,0), (6016,0), (5893,0),
    (5947,0), (5911,0), (5529,0), (5755,0), (6120,0), (6103,0), (5616,0), (5756,0), (5425,0), (5303,0), (5529,0), (5356,0), (5390,0), (5478,0), (5373,0), (5390,0),
    (5287,0), (5303,0), (5460,0), (5634,0), (5861,0), (5808,0), (5721,0), (5965,0), (5947,0), (5861,0), (5530,0), (5600,0), (5426,0), (5495,0), (5426,0), (5270,0),
    (5478,0), (5322,0), (5496,0), (5426,0), (5148,0), (5374,0), (5392,0), (5670,0), (5705,0), (5513,0), (5844,0), (5844,0), (5827,0), (5792,0), (5775,0), (5775,0),
    (5635,0), (5514,0), (5427,0), (5079,0), (5010,0), (5149,0), (5375,0), (5271,0), (5549,0), (5966,0), (5949,0), (5619,0), (5671,0), (5758,0), (5724,0), (5775,0),
    (6037,0), (6088,0), (6124,0), (6263,0), (5619,0), (5498,0), (5724,0), (5619,0), (5759,0), (5880,0), (5794,0), (5793,0), (6020,0), (5881,0), (5567,0), (5568,0),
    (5429,0), (5480,0), (5151,0), (5202,0), (5081,0), (4802,0), (4802,0)]
  let c43 : List (ℕ × ℕ) := [(4925,999721), (5046,0), (4924,0), (4959,0), (5272,0), (5168,0), (5116,0), (4768,0), (4785,0), (4803,0), (4925,0), (4716,0), (4802,0), (4977,0), (4681,0), (4890,0),
    (5012,0), (5343,0), (5342,0), (5412,0), (5569,0), (5656,0), (5900,0), (6039,0), (5900,0), (5865,0), (5569,0), (5430,0), (5326,0), (5482,0), (4960,0), (5239,0),
    (5343,0), (5152,0), (5552,0), (5674,0), (5552,0), (5709,0), (5761,0), (5657,0), (5762,0), (5831,0), (5587,0), (5518,0), (5970,0), (5692,0), (5466,0), (5135,0),
    (5257,0), (5257,0), (5100,0), (4927,0), (4909,0), (4891,0), (4840,0), (4648,0), (4509,0), (4839,0), (4753,0), (4891,0), (5136,0), (5135,0), (4910,0), (4787,0),
    (5084,0), (5397,0), (5449,0), (5571,0), (5554,0), (5432,0), (5832,0), (6128,0), (6042,0), (6024,0), (6303,0), (5728,0), (5763,0), (5815,0), (6338,0), (6529,0),
    (6443,0), (6495,0), (6372,0), (6495,0), (6600,0), (6686,0), (6478,0), (6321,0), (6094,0), (5938,0), (6095,0), (6095,0), (5625,0), (5833,0), (5782,0), (5851,0),
    (5817,0), (5921,0), (5886,0), (5816,0), (5974,0), (6130,0), (6252,0), (6322,0), (6357,0), (6444,0), (6148,0), (6252,0), (6357,0), (6323,0), (6061,0), (6078,0),
    (6253,0), (6079,0), (6218,0), (6026,0), (5905,0), (5591,0), (5801,0), (6183,0), (6480,0), (6288,0), (6375,0), (6132,0), (6410,0), (6184,0), (6254,0), (6062,0),
    (5835,0), (5819,0), (5888,0), (6132,0), (6271,0), (5906,0), (5853,0), (5645,0), (5383,0), (5418,0), (5592,0), (5436,0), (5313,0), (5349,0), (5087,0), (5087,0),
    (4948,0), (5088,0), (4791,0), (4617,0), (4879,0), (5139,0), (5506,0), (5488,0), (5698,0), (5732,0), (5732,0), (5803,0), (5732,0), (5611,0), (5663,0), (5471,0),
    (5907,0), (6168,0), (5890,0), (5280,0), (4949,0), (4879,0), (5071,0), (5140,0), (5211,0), (5210,0), (5315,0), (5245,0), (5315,0), (5211,0), (4827,0), (4357,0),
    (4479,0), (4200,0), (3869,0), (3764,0)]
  let c44 : List (ℕ × ℕ) := [(3433,995270), (3677,0), (3834,0), (3695,0), (3677,0), (3887,0), (3938,0), (3852,0), (4061,0), (3991,0), (4026,0), (3765,0), (3904,0), (3834,0), (3991,0), (4200,0),
    (4253,0), (4131,0), (4479,0), (4549,0), (4636,0), (4288,0), (4497,0), (4636,0), (4532,0), (4741,0), (4654,0), (4567,0), (4514,0), (4916,0), (4741,0), (4811,0),
    (4811,0), (4549,0), (4811,0), (4881,0), (4829,0), (4881,0), (4828,0), (4881,0), (4655,0), (4898,0), (5073,0), (5142,0), (5369,0), (5527,0), (5787,0), (6015,0),
    (6241,0), (6328,0), (6468,0), (6450,0), (6294,0), (5963,0), (6049,0), (5893,0), (5980,0), (6137,0), (5893,0), (5946,0), (6328,0), (6190,0), (6225,0), (5928,0),
    (5719,0), (5667,0), (5527,0), (5684,0), (5632,0), (5231,0), (5074,0), (5179,0), (5004,0), (5127,0), (5336,0), (5109,0), (5074,0), (4813,0), (4865,0), (5005,0),
    (5144,0), (4970,0), (5005,0), (4813,0), (5022,0), (5110,0), (4935,0), (4883,0), (4953,0), (5249,0), (5319,0), (5232,0), (5319,0), (5180,0), (5249,0), (5302,0),
    (5563,0), (5616,0), (5738,0), (5668,0), (5634,0), (5093,0), (5267,0), (5319,0), (4989,0), (4779,0), (4692,0), (4622,0), (4883,0), (4832,0), (4919,0), (4901,0),
    (4988,0), (5198,0), (5477,0), (5408,0), (5111,0), (5546,0), (5530,0), (5826,0), (6140,0), (5739,0), (5914,0), (6192,0), (6245,0), (6054,0), (5948,0), (5879,0),
    (5705,0), (5722,0), (5512,0), (5252,0), (5216,0), (5460,0), (5408,0), (5252,0), (5338,0), (5775,0), (5740,0), (5495,0), (5670,0), (5688,0), (5845,0), (5914,0),
    (5427,0), (5653,0), (6089,0), (6263,0), (5933,0), (5513,0), (5828,0), (5741,0), (5740,0), (5689,0), (5601,0), (5688,0), (5880,0), (5985,0), (5741,0), (5776,0),
    (5950,0), (5899,0), (5409,0), (5532,0), (5671,0), (5602,0), (5689,0), (5584,0), (5584,0), (5480,0), (5340,0), (5253,0), (5096,0), (5008,0), (4974,0), (5428,0),
    (5514,0), (5899,0), (5445,0), (5655,0), (5515,0), (5271,0), (5131,0), (5062,0), (4921,0), (4940,0), (4747,0), (4730,0), (4852,0), (5149,0)]
  let c45 : List (ℕ × ℕ) := [(5219,995625), (4939,0), (4922,0), (5045,0), (5079,0), (5289,0), (4835,0), (4870,0), (4730,0), (4695,0), (4626,0), (4835,0), (5097,0), (4713,0), (4748,0), (4853,0),
    (4678,0), (4364,0), (4609,0), (4730,0), (4469,0), (4940,0), (4871,0), (4992,0), (4731,0), (4452,0), (4452,0), (4608,0), (4539,0), (4714,0), (4783,0), (4871,0),
    (5133,0), (5167,0), (5342,0), (5762,0), (5866,0), (5377,0), (5046,0), (5377,0), (5412,0), (5151,0), (5465,0), (5622,0), (5464,0), (5396,0), (5587,0), (5500,0),
    (5709,0), (5570,0), (5483,0), (5447,0), (5850,0), (5954,0), (6303,0), (6339,0), (6216,0), (6129,0), (5955,0), (6251,0), (6199,0), (6147,0), (6286,0), (6095,0),
    (6199,0), (6077,0), (6549,0), (6514,0), (6514,0), (6636,0), (6566,0), (6881,0), (7457,0), (7457,0), (7335,0), (7178,0), (7388,0), (7528,0), (7300,0), (7021,0),
    (6952,0), (6811,0), (6934,0), (7127,0), (7143,0), (7074,0), (6882,0), (6323,0), (6568,0), (6882,0), (6987,0), (7039,0), (6935,0), (7284,0), (7040,0), (6970,0),
    (7110,0), (7022,0), (7023,0), (6952,0), (6848,0), (6971,0), (7459,0), (7355,0), (7477,0), (7635,0), (6831,0), (6708,0), (6797,0), (6848,0), (6657,0), (6656,0),
    (6430,0), (6447,0), (6674,0), (6814,0), (6395,0), (6377,0), (6518,0), (6342,0), (6413,0), (6133,0), (6133,0), (6255,0), (6186,0), (6098,0), (6029,0), (5958,0),
    (6011,0), (6134,0), (6430,0), (6274,0), (6483,0), (6780,0), (7008,0), (6745,0), (6746,0), (7217,0), (7235,0), (7287,0), (7043,0), (7201,0), (7410,0), (6938,0),
    (7253,0), (7480,0), (7736,0), (7487,0), (7323,0), (7448,0), (7536,0), (7346,0), (7200,0), (7018,0), (7068,0), (6944,0), (6996,0), (6810,0), (6928,0), (7110,0)]
  let c46 : List (ℕ × ℕ) := [(7110,996704), (6932,0), (6822,0), (6202,0), (6464,0), (6600,0), (6490,0), (6422,0), (6838,0), (7134,0), (7220,0), (7248,0), (7110,0), (7528,0), (7374,0), (7358,0),
    (7360,0), (7622,0), (7366,0), (7464,0), (7472,0), (7548,0), (7725,0), (7536,0), (7417,0), (7362,0), (7338,0), (7424,0), (7546,0), (7358,0), (7450,0), (7322,0),
    (7212,0), (7150,0), (6876,0), (6900,0), (6986,0), (7458,0), (7296,0), (7156,0), (7466,0), (7254,0), (7468,0), (7280,0), (7020,0), (7138,0), (6882,0), (6882,0),
    (7320,0), (7338,0), (7260,0), (7112,0), (6724,0), (6164,0), (6220,0), (5972,0), (5824,0), (5616,0), (5526,0), (5544,0), (5414,0), (5662,0), (5648,0), (5356,0),
    (5514,0), (5664,0), (5732,0), (5938,0), (5672,0), (5956,0), (6024,0), (5876,0), (5788,0), (5792,0), (5460,0), (5514,0), (5434,0), (5270,0), (5544,0), (5680,0),
    (5456,0), (5422,0), (5408,0), (5680,0), (5712,0), (5558,0), (5850,0), (5584,0), (5418,0), (5594,0), (5458,0), (5390,0), (5182,0), (4838,0), (4498,0), (4964,0),
    (5040,0), (5236,0), (5060,0), (4962,0), (5032,0), (4898,0), (5158,0), (5288,0), (5604,0), (5296,0), (5324,0), (5170,0), (5322,0), (5354,0), (5206,0), (4878,0),
    (4658,0), (4404,0), (4344,0), (4174,0), (4200,0), (4106,0), (4156,0), (4268,0), (4138,0), (4172,0), (4162,0), (4466,0), (4378,0), (4136,0), (3964,0), (4064,0),
    (3846,0), (4042,0), (4038,0), (4112,0), (4092,0), (3798,0), (3850,0), (4284,0), (4464,0), (4370,0), (4680,0), (4684,0), (4602,0), (4808,0), (4872,0), (4830,0),
    (4750,0), (4706,0), (4492,0), (4766,0), (4750,0), (4686,0), (4338,0), (4400,0), (4282,0), (4436,0), (4248,0), (4362,0), (4434,0), (4470,0), (4500,0), (4668,0),
    (5226,0), (4732,0), (4940,0), (4962,0), (4836,0), (4822,0), (4770,0), (4788,0), (4724,0), (4732,0), (4830,0), (4998,0), (5148,0), (5100,0), (5228,0), (5352,0),
    (5082,0)]
  let c47 : List (ℕ × ℕ) := [(5206,996226), (4914,0), (4976,0), (4984,0), (5030,0), (4998,0), (5284,0), (5756,0), (5704,0), (5750,0), (5778,0), (5958,0), (5820,0), (5922,0), (5848,0), (6042,0),
    (6000,0), (5826,0), (5682,0), (5684,0), (5790,0), (5994,0), (6102,0), (6168,0), (6142,0), (6350,0), (6330,0), (6480,0), (6562,0), (6306,0), (6236,0), (6456,0),
    (6208,0), (5732,0), (6040,0), (5958,0), (5826,0), (5744,0), (5590,0), (5766,0), (5520,0), (5678,0), (5758,0), (5778,0), (5630,0), (5524,0), (5600,0), (5970,0),
    (5872,0), (5754,0), (5886,0), (6038,0), (6178,0), (6302,0), (6150,0), (6348,0), (6244,0), (6146,0), (6354,0), (6484,0), (6636,0), (6260,0), (5874,0), (5796,0),
    (5544,0), (5466,0), (5608,0), (5390,0), (5242,0), (5070,0), (5328,0), (4902,0), (4848,0), (4788,0), (4670,0), (5032,0), (5108,0), (4854,0), (4674,0), (4620,0),
    (4842,0), (4678,0), (4542,0), (4584,0), (4844,0), (4536,0), (4438,0), (4260,0), (4386,0), (4826,0), (4830,0), (5184,0), (5124,0), (5148,0), (5080,0), (5142,0),
    (5376,0), (5286,0), (5274,0), (5234,0), (5172,0), (5100,0), (5200,0), (5370,0), (5144,0), (5202,0), (5068,0), (4622,0), (5050,0), (5034,0), (5186,0), (4984,0),
    (4964,0), (5214,0), (5056,0), (5070,0), (4856,0), (5046,0), (5410,0), (5382,0), (5432,0), (5556,0), (5730,0), (6028,0), (6092,0), (5850,0), (6124,0), (5898,0),
    (6030,0), (6066,0), (6384,0), (6560,0), (6496,0), (6372,0), (6290,0), (6304,0), (6128,0), (6348,0), (6240,0), (6532,0), (6788,0), (6334,0), (6260,0), (6304,0),
    (6104,0), (5848,0), (5690,0), (5260,0), (5310,0), (5304,0), (5208,0), (5192,0), (5038,0), (5088,0), (5148,0), (5112,0), (4854,0), (4914,0), (4662,0), (4472,0),
    (4350,0), (4482,0), (4518,0), (4878,0), (4678,0), (4766,0), (4978,0), (4646,0), (4366,0), (4320,0), (4178,0), (4218,0), (4338,0), (4396,0), (4370,0), (4194,0),
    (4294,0), (4082,0), (4230,0), (4110,0), (4230,0), (4548,0), (5010,0), (5086,0)]
  let c48 : List (ℕ × ℕ) := [(5222,998702), (5454,0), (5284,0), (5694,0), (5798,0), (5862,0), (5628,0), (5832,0), (5916,0), (5752,0), (5828,0), (5866,0), (5918,0), (5928,0), (5590,0), (5430,0),
    (5252,0), (5566,0), (5694,0), (5642,0), (5524,0), (5400,0), (5324,0), (5626,0), (5720,0), (5664,0), (5892,0), (6058,0), (5832,0), (6228,0), (5732,0), (5670,0),
    (5820,0), (5586,0), (5302,0), (5388,0), (5388,0), (5426,0), (5184,0), (5356,0), (5424,0), (5390,0), (5250,0), (5224,0), (5166,0), (5244,0), (5228,0), (5388,0),
    (5020,0), (5312,0), (5280,0), (5112,0), (4948,0), (4934,0), (4920,0), (5244,0), (5496,0), (5404,0), (5090,0), (4912,0), (5418,0), (5352,0), (5384,0), (5344,0),
    (5696,0), (5680,0), (5736,0), (5712,0), (5772,0), (5996,0), (5770,0), (5732,0), (5892,0), (6178,0), (5826,0), (6150,0), (5772,0), (5702,0), (5640,0), (5380,0),
    (5528,0), (5688,0), (5580,0), (5896,0), (6006,0), (5858,0), (6034,0), (5772,0), (6084,0), (6236,0), (6358,0), (6258,0), (6564,0), (6560,0), (6526,0), (6132,0),
    (6128,0), (5968,0), (5874,0), (5610,0), (5936,0), (5964,0), (6166,0), (6080,0), (6114,0), (6028,0), (5814,0), (6060,0), (6134,0), (6190,0), (6354,0), (6360,0),
    (6210,0), (5940,0), (5852,0), (5806,0), (5940,0), (6624,0), (6536,0), (6678,0), (6820,0), (6890,0), (7102,0), (7394,0), (7296,0), (7534,0), (7838,0), (7941,0),
    (7826,0), (7603,0), (7588,0), (7472,0), (7528,0), (7482,0), (7280,0), (7120,0), (7382,0), (7206,0), (7332,0), (7372,0), (7430,0), (7228,0), (7478,0), (7392,0),
    (7116,0), (7132,0), (7344,0), (7154,0), (6982,0), (6888,0), (6984,0), (6930,0), (6720,0), (6486,0), (6222,0), (6248,0), (6340,0), (6164,0), (6312,0), (6726,0),
    (6592,0), (6720,0), (6716,0), (6552,0)]
  let c49 : List (ℕ × ℕ) := [(6514,998682), (6638,0), (6928,0), (7008,0), (7166,0), (7594,0), (7656,0), (7236,0), (7380,0), (7698,0), (7704,0), (7988,0), (7848,0), (7637,0), (7637,0), (7497,0),
    (7707,0), (7813,0), (7269,0), (7409,0), (7532,0), (7532,0), (7585,0), (7252,0), (7269,0), (7251,0), (7427,0), (7586,0), (7761,0), (7304,0), (7322,0), (7235,0),
    (7533,0), (7691,0), (7805,0), (7900,0), (7830,0), (7680,0), (7982,0), (7900,0), (7764,0), (7724,0), (7678,0), (7628,0), (7972,0), (7512,0), (7118,0), (7552,0),
    (7386,0), (7196,0), (7018,0), (7142,0), (6798,0), (6292,0), (6344,0), (6192,0), (6162,0), (6570,0), (6370,0), (6548,0), (6720,0), (6552,0), (6648,0), (6670,0),
    (6534,0), (6174,0), (6216,0), (6366,0), (6612,0), (6776,0), (6774,0), (7020,0), (7038,0), (7152,0), (6942,0), (7044,0), (6844,0), (6980,0), (7116,0), (6786,0),
    (6594,0), (6370,0), (6456,0), (6384,0), (6572,0), (6292,0), (6338,0), (6252,0), (6370,0), (6810,0), (6732,0), (6698,0), (6546,0), (6732,0), (6844,0), (7010,0),
    (7186,0), (7182,0), (7208,0), (7090,0), (7142,0), (7026,0), (7212,0), (7272,0), (7380,0), (7170,0), (6468,0), (6700,0), (6770,0), (6834,0), (6976,0), (6908,0),
    (6984,0), (6886,0), (6852,0), (6968,0), (7006,0), (7356,0), (7238,0), (7170,0), (7306,0), (7130,0), (7120,0), (7496,0), (6960,0), (7014,0), (7050,0), (6834,0),
    (6412,0), (6410,0), (6888,0), (7084,0), (7110,0), (7088,0), (6894,0), (6808,0), (7092,0), (7610,0), (7294,0), (7572,0), (7892,0)]
  let c50 : List (ℕ × ℕ) := [(8113,994515), (7857,0), (7787,0), (7734,0), (7928,0), (7823,0), (7904,0), (8109,0), (7788,0), (7752,0), (7436,0), (7436,0), (7454,0), (7577,0), (7507,0), (7102,0),
    (7067,0), (6927,0), (7015,0), (7102,0), (7015,0), (6839,0), (6909,0), (6875,0), (6698,0), (7226,0), (7560,0), (7649,0), (7419,0), (7631,0), (7315,0), (7560,0),
    (7789,0), (7456,0), (7596,0), (7262,0), (7842,0), (7825,0), (7877,0), (7878,0), (7632,0), (7719,0), (7843,0), (7474,0), (7667,0), (7772,0), (7703,0), (7685,0),
    (7544,0), (7210,0), (7052,0), (7105,0), (7052,0), (7193,0), (7123,0), (7509,0), (7106,0), (7210,0), (7035,0), (7141,0), (7264,0), (7633,0), (7949,0), (7458,0),
    (7387,0), (7651,0), (7511,0), (7580,0), (7511,0), (7212,0), (7669,0), (7774,0), (7318,0), (7599,0), (8088,0), (8024,0), (7810,0), (7793,0), (7670,0), (7845,0),
    (7866,0), (7692,0), (8058,0), (8030,0), (7920,0), (7842,0), (7468,0), (7430,0), (7272,0), (7110,0), (7360,0), (7230,0), (7572,0), (7566,0), (7950,0), (8040,0),
    (7992,0), (8102,0), (8049,0), (7917,0), (7883,0), (7671,0), (7162,0), (7161,0), (7355,0), (7249,0), (7215,0), (6845,0), (7249,0), (7021,0), (6986,0), (7074,0),
    (7249,0), (7268,0), (6793,0), (6863,0), (7109,0), (7303,0), (6969,0), (6951,0), (6986,0), (6811,0), (6810,0), (6705,0), (6635,0), (6793,0), (7022,0), (7040,0),
    (6793,0), (6653,0), (7092,0), (7375,0), (6776,0), (7022,0)]
  let c51 : List (ℕ × ℕ) := [(6776,992632), (6513,0), (6353,0), (6372,0), (6565,0), (6196,0), (6019,0), (6125,0), (6530,0), (6531,0), (7040,0), (7393,0), (7498,0), (7693,0), (7780,0), (7710,0),
    (7675,0), (7498,0), (7605,0), (7446,0), (7235,0), (7411,0), (7588,0), (7745,0), (7588,0), (7534,0), (7746,0), (7764,0), (7376,0), (7201,0), (7324,0), (7024,0),
    (7130,0), (6691,0), (6584,0), (6761,0), (6655,0), (6655,0), (6796,0), (6761,0), (6655,0), (6814,0), (6744,0), (6814,0), (6814,0), (7148,0), (7413,0), (6990,0),
    (6744,0), (6797,0), (6762,0), (6603,0), (6814,0), (6410,0), (6797,0), (7061,0), (7501,0), (7889,0), (7625,0), (7572,0), (7537,0), (7221,0), (7008,0), (7168,0),
    (7097,0), (6868,0), (7027,0), (7255,0), (7151,0), (7044,0), (6675,0), (6833,0), (6798,0), (6711,0), (6815,0), (7309,0), (7239,0), (6887,0), (6904,0), (7080,0),
    (6957,0), (7186,0), (7222,0), (7221,0), (7275,0), (6993,0), (6675,0), (6782,0), (6676,0), (6658,0), (6781,0), (6782,0), (6993,0), (6694,0), (6958,0), (6694,0),
    (6870,0), (6870,0), (7258,0), (7116,0), (7505,0), (7663,0), (7857,0), (7998,0), (7839,0), (7576,0), (7557,0), (7717,0), (7840,0), (7875,0), (7346,0), (7312,0),
    (7523,0), (7593,0), (8193,0), (8104,0), (8105,0), (7911,0), (8049,0), (8302,0), (8052,0), (7494,0), (7670,0), (7870,0), (7730,0), (7788,0), (8112,0), (8259,0),
    (8088,0), (8282,0), (8053,0), (7700,0), (7789,0), (7595,0), (7860,0), (8000,0), (8283,0)]
  let c52 : List (ℕ × ℕ) := [(8018,994775), (7842,0), (7807,0), (7966,0), (7842,0), (7719,0), (7878,0), (7825,0), (7772,0), (8072,0), (8240,0), (8151,0), (8019,0), (7861,0), (8107,0), (8090,0),
    (7861,0), (8055,0), (7755,0), (7650,0), (7844,0), (7914,0), (7607,0), (7450,0), (7208,0), (7468,0), (7908,0), (7890,0), (7940,0), (7752,0), (7888,0), (7760,0),
    (7890,0), (7950,0), (8392,0), (8029,0), (7881,0), (7774,0), (8004,0), (8092,0), (7757,0), (7792,0), (7651,0), (7987,0), (8047,0), (7838,0), (7812,0), (7588,0),
    (7916,0), (7720,0), (7524,0), (7346,0), (7506,0), (7414,0), (6966,0), (6980,0), (6490,0), (6728,0), (7030,0), (6492,0), (6248,0), (6060,0), (6048,0), (6214,0),
    (6090,0), (6386,0), (6492,0), (6520,0), (6276,0), (6656,0), (6790,0), (6876,0), (6740,0), (6448,0), (6414,0), (6086,0), (5922,0), (5772,0), (5538,0), (5268,0),
    (5446,0), (5648,0), (6042,0), (6144,0), (6130,0), (5912,0), (5904,0), (6018,0), (5970,0), (5658,0), (5590,0), (5292,0), (5420,0), (5748,0), (6042,0), (5830,0),
    (6090,0), (5958,0), (5700,0), (5540,0), (5398,0), (5472,0), (5588,0), (5412,0), (5212,0), (5126,0), (5202,0), (5254,0), (5244,0), (5364,0), (5358,0), (5418,0),
    (5312,0), (5652,0), (5446,0), (5306,0), (5494,0), (5402,0), (5268,0), (5506,0), (5384,0), (5574,0), (5362,0), (5456,0), (5440,0), (5702,0), (5950,0), (5546,0),
    (5422,0), (5138,0), (4906,0), (4898,0), (4722,0), (4770,0), (4780,0), (4824,0), (4986,0), (5306,0), (5290,0), (6000,0), (5882,0), (5970,0), (5628,0), (6148,0),
    (6282,0), (6378,0), (6054,0), (5922,0), (6030,0), (5814,0), (5744,0), (5752,0), (5600,0)]
  let c53 : List (ℕ × ℕ) := [(5776,999108), (5828,0), (5424,0), (5202,0), (5218,0), (5118,0), (5064,0), (5048,0), (4762,0), (4694,0), (4966,0), (4890,0), (4676,0), (4944,0), (4846,0), (4688,0),
    (4972,0), (5304,0), (5478,0), (5790,0), (5946,0), (5634,0), (5406,0), (5402,0), (5494,0), (5336,0), (5184,0), (5380,0), (5394,0), (5684,0), (5748,0), (5404,0),
    (5280,0), (5424,0), (5244,0), (5268,0), (5298,0), (5366,0), (5184,0), (5362,0), (5330,0), (5508,0), (5566,0), (5520,0), (5838,0), (5706,0), (5966,0), (6160,0),
    (6096,0), (5930,0), (6222,0), (6202,0), (6438,0), (6170,0), (6102,0), (5884,0), (6176,0), (6160,0), (5784,0), (5472,0), (5670,0), (5868,0), (5792,0), (5814,0),
    (5758,0), (5720,0), (6112,0), (6078,0), (6030,0), (6188,0), (6052,0), (6480,0), (6872,0), (6948,0), (6858,0), (6868,0), (6602,0), (6744,0), (6474,0), (6444,0),
    (6282,0), (6514,0), (6182,0), (6522,0), (6612,0), (6498,0), (6372,0), (6510,0), (6450,0), (6604,0), (6516,0), (6536,0), (6484,0), (6314,0), (6216,0), (6508,0),
    (6402,0), (6564,0), (6830,0), (6912,0), (6960,0), (6688,0), (6756,0), (6516,0), (6674,0), (6570,0), (6084,0), (5970,0), (5922,0), (6352,0), (6200,0), (6280,0),
    (6188,0), (6592,0), (6590,0), (6546,0), (6606,0), (6700,0), (6438,0), (6858,0), (6830,0), (6232,0), (6296,0), (6216,0), (5958,0), (5782,0), (5958,0), (5852,0),
    (5736,0), (6198,0), (5974,0), (5952,0), (5844,0), (5750,0), (5886,0), (5730,0), (5650,0), (5744,0), (5514,0), (5458,0), (5648,0), (6066,0), (6216,0), (6198,0),
    (6196,0), (6150,0), (6086,0), (5964,0), (6358,0), (6108,0), (6038,0), (5890,0), (5990,0), (5920,0), (5780,0), (5664,0), (5668,0), (5822,0), (5808,0), (5520,0),
    (5712,0), (5776,0), (5966,0), (5928,0), (5892,0), (6148,0), (6098,0), (5892,0)]
  let c54 : List (ℕ × ℕ) := [(5932,996340), (5888,0), (5712,0), (5326,0), (5328,0), (5354,0), (5400,0), (5712,0), (5838,0), (5800,0), (5706,0), (5712,0), (5732,0), (5722,0), (5840,0), (6088,0),
    (5898,0), (5862,0), (5730,0), (5850,0), (5738,0), (5310,0), (5554,0), (5864,0), (5746,0), (5604,0), (5666,0), (5698,0), (5486,0), (6084,0), (6082,0), (6158,0),
    (6592,0), (7070,0), (7020,0), (7066,0), (6948,0), (7062,0), (6512,0), (6508,0), (6824,0), (6538,0), (6420,0), (6260,0), (6232,0), (6254,0), (6214,0), (6320,0),
    (6252,0), (6274,0), (5940,0), (6162,0), (5760,0), (5744,0), (5586,0), (5758,0), (6090,0), (6102,0), (6318,0), (6326,0), (6274,0), (6444,0), (6590,0), (6600,0),
    (6172,0), (5928,0), (6122,0), (6124,0), (6260,0), (6150,0), (6042,0), (5854,0), (5868,0), (5766,0), (5586,0), (5936,0), (6004,0), (6158,0), (6330,0), (6426,0),
    (6606,0), (6048,0), (6178,0), (5948,0), (5752,0), (6252,0), (5910,0), (6216,0), (6200,0), (6142,0), (6234,0), (6498,0), (6296,0), (6820,0), (6782,0), (6868,0),
    (6980,0), (6532,0), (6570,0), (6234,0), (6156,0), (5912,0), (6130,0), (6200,0), (6012,0), (6328,0), (6120,0), (5886,0), (5840,0), (6222,0), (6184,0), (6080,0),
    (6166,0), (6248,0), (6292,0), (6458,0), (6394,0), (6408,0), (6368,0), (6580,0), (6474,0), (6732,0), (6498,0), (6548,0), (6870,0), (6988,0), (7292,0), (7338,0),
    (7600,0), (7350,0), (7184,0), (7192,0), (7224,0), (7686,0), (7364,0), (7170,0), (7236,0), (7228,0), (7578,0), (7518,0), (7656,0), (7310,0), (7386,0), (7492,0),
    (7688,0), (7828,0), (7476,0), (7554,0), (7274,0), (7482,0), (7498,0), (7332,0), (7296,0), (6992,0), (6976,0), (6774,0)]
  let c55 : List (ℕ × ℕ) := [(6186,992865), (6594,0), (6450,0), (6746,0), (6742,0), (6872,0), (6820,0), (7070,0), (7236,0), (7114,0), (7328,0), (7392,0), (7236,0), (7194,0), (7350,0), (7962,0),
    (7836,0), (7752,0), (7932,0), (7888,0), (7698,0), (7460,0), (7798,0), (8052,0), (8190,0), (8700,0), (8250,0), (8226,0), (8121,0), (8247,0), (8130,0), (8174,0),
    (8236,0), (8186,0), (8202,0), (8272,0), (8238,0), (8520,0), (8366,0), (8230,0), (8622,0), (8360,0), (8457,0), (8413,0), (8574,0), (8015,0), (7662,0), (7733,0),
    (7821,0), (7538,0), (7662,0), (7945,0), (7998,0), (8158,0), (7963,0), (8175,0), (8105,0), (8388,0), (8211,0), (8477,0), (8441,0), (8548,0), (8459,0), (7999,0),
    (8247,0), (8283,0), (8410,0), (8597,0), (8407,0), (8407,0), (8247,0), (7894,0), (7717,0), (7699,0), (7434,0), (7876,0), (7947,0), (7699,0), (8018,0), (8089,0),
    (8177,0), (8180,0), (8318,0), (8544,0), (8466,0), (8567,0), (7877,0), (7895,0), (7611,0), (7931,0), (7965,0), (8391,0), (8320,0), (8338,0), (8338,0), (8355,0),
    (7984,0), (7683,0), (7471,0), (7949,0), (8073,0), (7860,0), (8002,0), (7932,0), (7984,0), (7737,0), (7684,0), (7365,0), (7524,0), (7401,0), (7277,0), (7011,0),
    (6958,0), (6587,0), (6374,0), (6657,0), (6622,0), (6746,0), (6799,0), (6853,0), (7241,0), (7720,0), (8004,0), (7826,0), (7668,0), (7561,0), (7348,0)]
  let c56 : List (ℕ × ℕ) := [(7490,999881), (7526,0), (7721,0), (7827,0), (7650,0), (7402,0), (7349,0), (7225,0), (7190,0), (7455,0), (7491,0), (7845,0), (7491,0), (7881,0), (7509,0), (7314,0),
    (7544,0), (7633,0), (7262,0), (7474,0), (7102,0), (7137,0), (6695,0), (7208,0), (7191,0), (7244,0), (7509,0), (7298,0), (7155,0), (6802,0), (7297,0), (7386,0),
    (7421,0), (7386,0), (7280,0), (7245,0), (7067,0), (7032,0), (7103,0), (7068,0), (7245,0), (7174,0), (6820,0), (7014,0), (7157,0), (7511,0), (7741,0), (8202,0),
    (7900,0), (8131,0), (8167,0), (7565,0), (8078,0), (7671,0), (7883,0), (7919,0), (7760,0), (7742,0), (7742,0), (7334,0), (7388,0), (7370,0), (7778,0), (7601,0),
    (7476,0), (7796,0), (8061,0), (8044,0), (7849,0), (8080,0), (8274,0), (8469,0), (8098,0), (8540,0), (8470,0), (8629,0), (8505,0), (8452,0), (8311,0), (8434,0),
    (8151,0), (8120,0), (7986,0), (7990,0), (7824,0), (7760,0), (7948,0), (8178,0), (8010,0), (8238,0), (7952,0), (7848,0), (7552,0), (7224,0), (7226,0), (7188,0),
    (7090,0), (7106,0), (6840,0), (6984,0), (7002,0), (7180,0), (7370,0), (7128,0), (7192,0), (7482,0), (7472,0), (7360,0), (7454,0), (7432,0), (7658,0), (7530,0),
    (7620,0), (7824,0), (7872,0), (7536,0), (7084,0), (7416,0), (7350,0), (7514,0), (7534,0), (7380,0), (7416,0), (7548,0), (7332,0), (7494,0), (7836,0), (7698,0),
    (7578,0), (7374,0), (7128,0), (7586,0)]
  let c57 : List (ℕ × ℕ) := [(7510,133125), (7430,0), (7150,0), (6644,0), (6790,0), (6992,0), (6810,0), (6876,0), (7012,0), (6762,0), (7064,0), (7134,0), (7350,0), (7258,0), (6962,0), (6730,0),
    (6678,0), (6938,0), (6930,0), (105,0)]

  have h0 : List.foldl step (((2657, 384, 399595600000000, 399598800000000, 7884952942898, 7884954448404, true)), (0, 0)) c0 = (((54425, 5538, 5572357297645116, 5573907403434846, 10904578879976, 10904580387482, true)), (947594, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 51768)) := by dsimp only [c0]; decide +kernel
  have h1 : List.foldl step (((54425, 5538, 5572357297645116, 5573907403434846, 10904578879976, 10904580387482, true)), (947594, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 51768)) c1 = (((219938, 19610, 19659841506501603, 19663080983714594, 12301100960152, 12301102468658, true)), (782081, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 217281)) := by dsimp only [c1]; decide +kernel
  have h2 : List.foldl step (((219938, 19610, 19659841506501603, 19663080983714594, 12301100960152, 12301102468658, true)), (782081, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 217281)) c2 = (((502260, 41710, 41773774277535084, 41778489981012353, 13126873139419, 13126874648425, true)), (499759, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 499603)) := by dsimp only [c2]; decide +kernel
  have h3 : List.foldl step (((502260, 41710, 41773774277535084, 41778489981012353, 13126873139419, 13126874648425, true)), (499759, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 499603)) c3 = (((939348, 74141, 74221308900671484, 74227549873413990, 13752941278934, 13752942788440, true)), (62671, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 936691)) := by dsimp only [c3]; decide +kernel
  have h4 : List.foldl step (((939348, 74141, 74221308900671484, 74227549873413990, 13752941278934, 13752942788440, true)), (62671, LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) 999362 >>> 936691)) c4 = (((1002019, 78651, 78767274168277150, 78773684757358022, 13817527471052, 13817528980558, true)), (0, 0)) := by dsimp only [c4]; decide +kernel
  have h5 : List.foldl step (((1002019, 78651, 78767274168277150, 78773684757358022, 13817527471052, 13817528980558, true)), (0, 0)) c5 = (((1579740, 119740, 119852261293558657, 119860032082637059, 14272770829149, 14272772339155, true)), (420780, LeanLab.Verifications.Top50.Bits.wpm (1002019 + 1) 998501 >>> 577721)) := by dsimp only [c5]; decide +kernel
  have h6 : List.foldl step (((1579740, 119740, 119852261293558657, 119860032082637059, 14272770829149, 14272772339155, true)), (420780, LeanLab.Verifications.Top50.Bits.wpm (1002019 + 1) 998501 >>> 577721)) c6 = (((2000520, 148973, 149082132499050249, 149090680118057378, 14508917654528, 14508919164534, true)), (0, 0)) := by dsimp only [c6]; decide +kernel
  have h7 : List.foldl step (((2000520, 148973, 149082132499050249, 149090680118057378, 14508917654528, 14508919164534, true)), (0, 0)) c7 = (((2800633, 203404, 203562535083107640, 203572347624243709, 14845356015560, 14845357526066, true)), (199118, LeanLab.Verifications.Top50.Bits.wpm (2000520 + 1) 999231 >>> 800113)) := by dsimp only [c7]; decide +kernel
  have h8 : List.foldl step (((2800633, 203404, 203562535083107640, 203572347624243709, 14845356015560, 14845357526066, true)), (199118, LeanLab.Verifications.Top50.Bits.wpm (2000520 + 1) 999231 >>> 800113)) c8 = (((2999751, 216796, 216943775478898217, 216953875582336560, 14914039837700, 14914041348206, true)), (0, 0)) := by dsimp only [c8]; decide +kernel
  have h9 : List.foldl step (((2999751, 216796, 216943775478898217, 216953875582336560, 14914039837700, 14914041348206, true)), (0, 0)) c9 = (((3894976, 276283, 276426415407714893, 276437582180146385, 15175198043418, 15175199553924, true)), (103192, LeanLab.Verifications.Top50.Bits.wpm (2999751 + 1) 998417 >>> 895225)) := by dsimp only [c9]; decide +kernel
  have h10 : List.foldl step (((3894976, 276283, 276426415407714893, 276437582180146385, 15175198043418, 15175199553924, true)), (103192, LeanLab.Verifications.Top50.Bits.wpm (2999751 + 1) 998417 >>> 895225)) c10 = (((3998168, 283020, 283220452762645460, 283231747824773846, 15201346764320, 15201348274826, true)), (0, 0)) := by dsimp only [c10]; decide +kernel
  have h11 : List.foldl step (((3998168, 283020, 283220452762645460, 283231747824773846, 15201346764320, 15201348274826, true)), (0, 0)) c11 = (((4997568, 348352, 348468079044480848, 348480453126991740, 15424461946347, 15424463457353, true)), (0, 0)) := by dsimp only [c11]; decide +kernel
  have h12 : List.foldl step (((4997568, 348352, 348468079044480848, 348480453126991740, 15424461946347, 15424463457353, true)), (0, 0)) c12 = (((5994853, 412528, 412733459463679462, 412746720110531405, 15606411819963, 15606413330969, true)), (0, 0)) := by dsimp only [c12]; decide +kernel
  have h13 : List.foldl step (((5994853, 412528, 412733459463679462, 412746720110531405, 15606411819963, 15606413330969, true)), (0, 0)) c13 = (((6993148, 476200, 476377985640051371, 476392073771767693, 15760441362314, 15760442873320, true)), (0, 0)) := by dsimp only [c13]; decide +kernel
  have h14 : List.foldl step (((6993148, 476200, 476377985640051371, 476392073771767693, 15760441362314, 15760442873320, true)), (0, 0)) c14 = (((7991742, 539267, 539465289770643949, 539480144713198967, 15893919266883, 15893920777889, true)), (0, 0)) := by dsimp only [c14]; decide +kernel
  have h15 : List.foldl step (((7991742, 539267, 539465289770643949, 539480144713198967, 15893919266883, 15893920777889, true)), (0, 0)) c15 = (((8990142, 601866, 602045024319880420, 602060605505841988, 16011639195672, 16011640707178, true)), (0, 0)) := by dsimp only [c15]; decide +kernel
  have h16 : List.foldl step (((8990142, 601866, 602045024319880420, 602060605505841988, 16011639195672, 16011640707178, true)), (0, 0)) c16 = (((9988351, 663871, 664179369151988089, 664195658664800553, 16116930065952, 16116931577458, true)), (0, 0)) := by dsimp only [c16]; decide +kernel
  have h17 : List.foldl step (((9988351, 663871, 664179369151988089, 664195658664800553, 16116930065952, 16116931577458, true)), (0, 0)) c17 = (((10987278, 725743, 725973293701450985, 725990183293044479, 16212248610010, 16212250121516, true)), (0, 0)) := by dsimp only [c17]; decide +kernel
  have h18 : List.foldl step (((10987278, 725743, 725973293701450985, 725990183293044479, 16212248610010, 16212250121516, true)), (0, 0)) c18 = (((11985270, 787173, 787363730459294174, 787381237584367414, 16299188947750, 16299190459256, true)), (0, 0)) := by dsimp only [c18]; decide +kernel
  have h19 : List.foldl step (((11985270, 787173, 787363730459294174, 787381237584367414, 16299188947750, 16299190459256, true)), (0, 0)) c19 = (((12984972, 848313, 848545449821610803, 848563453487986242, 16379303240424, 16379304751930, true)), (0, 0)) := by dsimp only [c19]; decide +kernel
  have h20 : List.foldl step (((12984972, 848313, 848545449821610803, 848563453487986242, 16379303240424, 16379304751930, true)), (0, 0)) c20 = (((13983772, 909112, 909385051034611092, 909403622746786387, 16453408063979, 16453409575485, true)), (0, 0)) := by dsimp only [c20]; decide +kernel
  have h21 : List.foldl step (((13983772, 909112, 909385051034611092, 909403622746786387, 16453408063979, 16453409575485, true)), (0, 0)) c21 = (((14982472, 969643, 969954828778991571, 969973947136425913, 16522391524622, 16522393036128, true)), (0, 0)) := by dsimp only [c21]; decide +kernel
  have h22 : List.foldl step (((14982472, 969643, 969954828778991571, 969973947136425913, 16522391524622, 16522393036128, true)), (0, 0)) c22 = (((15982213, 1030044, 1030343332881031511, 1030362955844851066, 16586986924503, 16586988436009, true)), (0, 0)) := by dsimp only [c22]; decide +kernel
  have h23 : List.foldl step (((15982213, 1030044, 1030343332881031511, 1030362955844851066, 16586986924503, 16586988436009, true)), (0, 0)) c23 = (((16978680, 1090044, 1090307721855953240, 1090327820400294643, 16647468991070, 16647470503076, true)), (0, 0)) := by dsimp only [c23]; decide +kernel
  have h24 : List.foldl step (((16978680, 1090044, 1090307721855953240, 1090327820400294643, 16647468991070, 16647470503076, true)), (0, 0)) c24 = (((17977620, 1150015, 1150209038189350646, 1150229562664900926, 16704638202706, 16704639714712, true)), (0, 0)) := by dsimp only [c24]; decide +kernel
  have h25 : List.foldl step (((17977620, 1150015, 1150209038189350646, 1150229562664900926, 16704638202706, 16704639714712, true)), (0, 0)) c25 = (((18975702, 1209580, 1209860118794413074, 1209881068352922624, 16758669870367, 16758671382373, true)), (0, 0)) := by dsimp only [c25]; decide +kernel
  have h26 : List.foldl step (((18975702, 1209580, 1209860118794413074, 1209881068352922624, 16758669870367, 16758671382373, true)), (0, 0)) c26 = (((19971162, 1268885, 1269168169728000369, 1269189571668811580, 16809799884739, 16809801396745, true)), (0, 0)) := by dsimp only [c26]; decide +kernel
  have h27 : List.foldl step (((19971162, 1268885, 1269168169728000369, 1269189571668811580, 16809799884739, 16809801396745, true)), (0, 0)) c27 = (((20967175, 1327993, 1328333357663387268, 1328355193104742934, 16858468671299, 16858470183305, true)), (0, 0)) := by dsimp only [c27]; decide +kernel
  have h28 : List.foldl step (((20967175, 1327993, 1328333357663387268, 1328355193104742934, 16858468671299, 16858470183305, true)), (0, 0)) c28 = (((21963312, 1387104, 1387339330419004040, 1387361598364668622, 16904883976663, 16904885488669, true)), (0, 0)) := by dsimp only [c28]; decide +kernel
  have h29 : List.foldl step (((21963312, 1387104, 1387339330419004040, 1387361598364668622, 16904883976663, 16904885488669, true)), (0, 0)) c29 = (((22960251, 1445882, 1446234497760607811, 1446257162687661655, 16949275055165, 16949276567171, true)), (0, 0)) := by dsimp only [c29]; decide +kernel
  have h30 : List.foldl step (((22960251, 1445882, 1446234497760607811, 1446257162687661655, 16949275055165, 16949276567171, true)), (0, 0)) c30 = (((23955638, 1504506, 1504887570473210313, 1504910651355697905, 16991714254948, 16991715766954, true)), (0, 0)) := by dsimp only [c30]; decide +kernel
  have h31 : List.foldl step (((23955638, 1504506, 1504887570473210313, 1504910651355697905, 16991714254948, 16991715766954, true)), (0, 0)) c31 = (((24950019, 1562977, 1563338308794796147, 1563361774811221856, 17032385135343, 17032386647349, true)), (0, 0)) := by dsimp only [c31]; decide +kernel
  have h32 : List.foldl step (((24950019, 1562977, 1563338308794796147, 1563361774811221856, 17032385135343, 17032386647349, true)), (0, 0)) c32 = (((25948522, 1621509, 1621893872516925854, 1621917699318600105, 17071625203698, 17071626715704, true)), (0, 0)) := by dsimp only [c32]; decide +kernel
  have h33 : List.foldl step (((25948522, 1621509, 1621893872516925854, 1621917699318600105, 17071625203698, 17071626715704, true)), (0, 0)) c33 = (((26943990, 1679763, 1680140155502906977, 1680164359872768081, 17109270817704, 17109272329710, true)), (0, 0)) := by dsimp only [c33]; decide +kernel
  have h34 : List.foldl step (((26943990, 1679763, 1680140155502906977, 1680164359872768081, 17109270817704, 17109272329710, true)), (0, 0)) c34 = (((27940498, 1737972, 1738321422962744214, 1738346003081062152, 17145587726923, 17145589238929, true)), (0, 0)) := by dsimp only [c34]; decide +kernel
  have h35 : List.foldl step (((27940498, 1737972, 1738321422962744214, 1738346003081062152, 17145587726923, 17145589238929, true)), (0, 0)) c35 = (((28934946, 1795912, 1796261882210233789, 1796286814200808871, 17180560615034, 17180562127040, true)), (0, 0)) := by dsimp only [c35]; decide +kernel
  have h36 : List.foldl step (((28934946, 1795912, 1796261882210233789, 1796286814200808871, 17180560615034, 17180562127040, true)), (0, 0)) c36 = (((29930081, 1853734, 1854126432621584519, 1854151717978650089, 17214374568327, 17214376080333, true)), (0, 0)) := by dsimp only [c36]; decide +kernel
  have h37 : List.foldl step (((29930081, 1853734, 1854126432621584519, 1854151717978650089, 17214374568327, 17214376080333, true)), (0, 0)) c37 = (((30929316, 1911945, 1912117135779244300, 1912142664027105088, 17247215000775, 17247216512781, true)), (0, 0)) := by dsimp only [c37]; decide +kernel
  have h38 : List.foldl step (((30929316, 1911945, 1912117135779244300, 1912142664027105088, 17247215000775, 17247216512781, true)), (0, 0)) c38 = (((31929066, 1969695, 1970029047713052418, 1970054868396596182, 17279027263615, 17279028775621, true)), (0, 0)) := by dsimp only [c38]; decide +kernel
  have h39 : List.foldl step (((31929066, 1969695, 1970029047713052418, 1970054868396596182, 17279027263615, 17279028775621, true)), (0, 0)) c39 = (((32924416, 2027258, 2027581903847882666, 2027608013689777198, 17309724985832, 17309726497838, true)), (0, 0)) := by dsimp only [c39]; decide +kernel
  have h40 : List.foldl step (((32924416, 2027258, 2027581903847882666, 2027608013689777198, 17309724985832, 17309726497838, true)), (0, 0)) c40 = (((33920800, 2084870, 2085093996139517940, 2085120345785427538, 17339538947015, 17339540459521, true)), (0, 0)) := by dsimp only [c40]; decide +kernel
  have h41 : List.foldl step (((33920800, 2084870, 2085093996139517940, 2085120345785427538, 17339538947015, 17339540459521, true)), (0, 0)) c41 = (((34918451, 2142069, 2142581630363296286, 2142608264548222141, 17368525922917, 17368527435423, true)), (0, 0)) := by dsimp only [c41]; decide +kernel
  have h42 : List.foldl step (((34918451, 2142069, 2142581630363296286, 2142608264548222141, 17368525922917, 17368527435423, true)), (0, 0)) c42 = (((35915830, 2199400, 2199959150672625845, 2199986045002439325, 17396688696844, 17396690209350, true)), (0, 0)) := by dsimp only [c42]; decide +kernel
  have h43 : List.foldl step (((35915830, 2199400, 2199959150672625845, 2199986045002439325, 17396688696844, 17396690209350, true)), (0, 0)) c43 = (((36915551, 2256724, 2257379552618662393, 2257406706077508974, 17424143450045, 17424144962551, true)), (0, 0)) := by dsimp only [c43]; decide +kernel
  have h44 : List.foldl step (((36915551, 2256724, 2257379552618662393, 2257406706077508974, 17424143450045, 17424144962551, true)), (0, 0)) c44 = (((37910821, 2313892, 2314455728067860312, 2314483118939799258, 17450747137311, 17450748649817, true)), (0, 0)) := by dsimp only [c44]; decide +kernel
  have h45 : List.foldl step (((37910821, 2313892, 2314455728067860312, 2314483118939799258, 17450747137311, 17450748649817, true)), (0, 0)) c45 = (((38906446, 2371059, 2371466366352930676, 2371494032300821897, 17476670495301, 17476672007807, true)), (0, 0)) := by dsimp only [c45]; decide +kernel
  have h46 : List.foldl step (((38906446, 2371059, 2371466366352930676, 2371494032300821897, 17476670495301, 17476672007807, true)), (0, 0)) c46 = (((39903150, 2428164, 2428455254941190385, 2428483168538094553, 17501965819611, 17501967332117, true)), (0, 0)) := by dsimp only [c46]; decide +kernel
  have h47 : List.foldl step (((39903150, 2428164, 2428455254941190385, 2428483168538094553, 17501965819611, 17501967332117, true)), (0, 0)) c47 = (((40899376, 2485045, 2485335608532614583, 2485363748020486287, 17526625357671, 17526626870177, true)), (0, 0)) := by dsimp only [c47]; decide +kernel
  have h48 : List.foldl step (((40899376, 2485045, 2485335608532614583, 2485363748020486287, 17526625357671, 17526626870177, true)), (0, 0)) c48 = (((41898078, 2541904, 2542278013124239946, 2542306399583735321, 17550750506216, 17550752018722, true)), (0, 0)) := by dsimp only [c48]; decide +kernel
  have h49 : List.foldl step (((41898078, 2541904, 2542278013124239946, 2542306399583735321, 17550750506216, 17550752018722, true)), (0, 0)) c49 = (((42896760, 2598692, 2599141958019720768, 2599170621057270777, 17574306850069, 17574308362575, true)), (0, 0)) := by dsimp only [c49]; decide +kernel
  have h50 : List.foldl step (((42896760, 2598692, 2599141958019720768, 2599170621057270777, 17574306850069, 17574308362575, true)), (0, 0)) c50 = (((43891275, 2655158, 2655693813803689383, 2655722757507487976, 17597226104638, 17597227617144, true)), (0, 0)) := by dsimp only [c50]; decide +kernel
  have h51 : List.foldl step (((43891275, 2655158, 2655693813803689383, 2655722757507487976, 17597226104638, 17597227617144, true)), (0, 0)) c51 = (((44883907, 2711591, 2712066035303816270, 2712095246433960671, 17619589863253, 17619591375759, true)), (0, 0)) := by dsimp only [c51]; decide +kernel
  have h52 : List.foldl step (((44883907, 2711591, 2712066035303816270, 2712095246433960671, 17619589863253, 17619591375759, true)), (0, 0)) c52 = (((45878682, 2768171, 2768489039568971848, 2768518491379919932, 17641511116193, 17641512628699, true)), (0, 0)) := by dsimp only [c52]; decide +kernel
  have h53 : List.foldl step (((45878682, 2768171, 2768489039568971848, 2768518491379919932, 17641511116193, 17641512628699, true)), (0, 0)) c53 = (((46877790, 2824754, 2825088075652177129, 2825117739441956552, 17663054553971, 17663056066477, true)), (0, 0)) := by dsimp only [c53]; decide +kernel
  have h54 : List.foldl step (((46877790, 2824754, 2825088075652177129, 2825117739441956552, 17663054553971, 17663056066477, true)), (0, 0)) c54 = (((47874130, 2881079, 2881462317595571336, 2881492203063272923, 17684085826450, 17684087338956, true)), (0, 0)) := by dsimp only [c54]; decide +kernel
  have h55 : List.foldl step (((47874130, 2881079, 2881462317595571336, 2881492203063272923, 17684085826450, 17684087338956, true)), (0, 0)) c55 = (((48866995, 2937031, 2937573931597763364, 2937604079486597640, 17704612771137, 17704614283643, true)), (0, 0)) := by dsimp only [c55]; decide +kernel
  have h56 : List.foldl step (((48866995, 2937031, 2937573931597763364, 2937604079486597640, 17704612771137, 17704614283643, true)), (0, 0)) c56 = (((49866876, 2993589, 2994017026029767213, 2994047423899043285, 17724867526090, 17724869038596, true)), (0, 0)) := by dsimp only [c56]; decide +kernel
  have h57 : List.foldl step (((49866876, 2993589, 2994017026029767213, 2994047423899043285, 17724867526090, 17724869038596, true)), (0, 0)) c57 = (((50000001, 3001134, 3001527065044770089, 3001557493269522655, 17727533576785, 17727535089291, true)), (0, 0)) := by dsimp only [c57]; decide +kernel

  let allp : List (ℕ × ℕ) := c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20 ++ (c21 ++ (c22 ++ (c23 ++ (c24 ++ (c25 ++ (c26 ++ (c27 ++ (c28 ++ (c29 ++ (c30 ++ (c31 ++ (c32 ++ (c33 ++ (c34 ++ (c35 ++ (c36 ++ (c37 ++ (c38 ++ (c39 ++ (c40 ++ (c41 ++ (c42 ++ (c43 ++ (c44 ++ (c45 ++ (c46 ++ (c47 ++ (c48 ++ (c49 ++ (c50 ++ (c51 ++ (c52 ++ (c53 ++ (c54 ++ (c55 ++ (c56 ++ (c57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hfold_full : List.foldl step (((2657, 384, 399595600000000, 399598800000000, 7884952942898, 7884954448404, true)), (0, 0)) allp = (((50000001, 3001134, 3001527065044770089, 3001557493269522655, 17727533576785, 17727535089291, true)), (0, 0)) := by
    dsimp only [allp]
    rw [List.foldl_append, h0, List.foldl_append, h1, List.foldl_append, h2, List.foldl_append, h3, List.foldl_append, h4, List.foldl_append, h5, List.foldl_append, h6, List.foldl_append, h7, List.foldl_append, h8, List.foldl_append, h9, List.foldl_append, h10, List.foldl_append, h11, List.foldl_append, h12, List.foldl_append, h13, List.foldl_append, h14, List.foldl_append, h15, List.foldl_append, h16, List.foldl_append, h17, List.foldl_append, h18, List.foldl_append, h19, List.foldl_append, h20, List.foldl_append, h21, List.foldl_append, h22, List.foldl_append, h23, List.foldl_append, h24, List.foldl_append, h25, List.foldl_append, h26, List.foldl_append, h27, List.foldl_append, h28, List.foldl_append, h29, List.foldl_append, h30, List.foldl_append, h31, List.foldl_append, h32, List.foldl_append, h33, List.foldl_append, h34, List.foldl_append, h35, List.foldl_append, h36, List.foldl_append, h37, List.foldl_append, h38, List.foldl_append, h39, List.foldl_append, h40, List.foldl_append, h41, List.foldl_append, h42, List.foldl_append, h43, List.foldl_append, h44, List.foldl_append, h45, List.foldl_append, h46, List.foldl_append, h47, List.foldl_append, h48, List.foldl_append, h49, List.foldl_append, h50, List.foldl_append, h51, List.foldl_append, h52, List.foldl_append, h53, List.foldl_append, h54, List.foldl_append, h55, List.foldl_append, h56, h57]
  have hfold : (List.foldl step (((2657, 384, 399595600000000, 399598800000000, 7884952942898, 7884954448404, true)), (0, 0)) allp).1 = (50000001, 3001134, 3001527065044770089, 3001557493269522655, 17727533576785, 17727535089291, true) := by
    exact congrArg (fun st : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)) => st.1) hfold_full
  have hinitL : (399595600000000 : ℝ) ≤ liPV (2657 : ℝ) * 1000000000000 := by
    have h := liPV_2657_bounds_q8w3.1
    have h2 : (399.5956 : ℝ) * 1000000000000 = 399595600000000 := by norm_num
    nlinarith [h, h2]
  have hinitU : liPV (2657 : ℝ) * 1000000000000 ≤ (399598800000000 : ℝ) := by
    have h := liPV_2657_bounds_q8w3.2
    have h2 : (399.5988 : ℝ) * 1000000000000 = 399598800000000 := by norm_num
    nlinarith [h, h2]
  have hlla0 : (7884952942898 : ℝ) / 1000000000000 ≤ Real.log ((2657 : ℕ) : ℝ) := by
    have h := hloglo 2657 (by norm_num) (by norm_num)
    have hv : loglo 2657 = 7884952942898 := by
      dsimp only [loglo]
      decide +kernel
    rw [hv] at h
    exact h
  have hlha0 : Real.log ((2657 : ℕ) : ℝ) ≤ (7884954448404 : ℝ) / 1000000000000 := by
    have h := hloghi 2657 (by norm_num) (by norm_num)
    have hv : loghi 2657 = 7884954448404 := by
      dsimp only [loghi]
      decide +kernel
    rw [hv] at h
    exact h
  have hfoldok : (List.foldl step
      (((2657, 384, 399595600000000, 399598800000000, 7884952942898, 7884954448404, true), (0, 0))) allp).1.2.2.2.2.2.2 = true := by
    have h := congrArg (fun st : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) => st.2.2.2.2.2.2) hfold
    simpa using h
  have hbm0 : (0 : ℕ) = LeanLab.Verifications.Top50.Bits.wpm (2657 + 1) (0 : ℕ) := by
    rw [wpm_zero_q8w3]
  have hsound := fold_sound_q8w3 loglo loghi hloglo hloghi hloglopos hloghipos step hstep allp
    2657 384 399595600000000 399598800000000 7884952942898 7884954448404 0 0 true rfl
    (by norm_num) hbm0 (by norm_num) primeCounting_2657_q8w3.symm hinitL hinitU hlla0 hlha0
    (by norm_num) (by norm_num) (by intro n hn hlt; exfalso; omega) hfoldok
  rw [hfold] at hsound
  dsimp only at hsound
  obtain ⟨_, _, _, _, _, _, _, _, hfacts_all⟩ := hsound
  intro x hx1 hx2
  norm_num at hx2
  have hxpos : 0 < x := by linarith
  set n := ⌊x⌋₊ with hn
  have hn2657 : 2657 ≤ n := by
    rw [hn]
    exact Nat.le_floor (by linarith : (2657 : ℝ) ≤ x)
  have hn2657R : (2657 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2657
  have hnle : n < 50000001 := by
    have h0 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
    have h1 : ((⌊x⌋₊ : ℕ) : ℝ) < 50000001 := by linarith
    have h2 : ⌊x⌋₊ < 50000001 := by exact_mod_cast h1
    rwa [← hn] at h2
  have hnx : (n : ℝ) ≤ x := by
    rw [hn]; exact Nat.floor_le hxpos.le
  have hxn : x < (n : ℝ) + 1 := by
    rw [hn]; exact Nat.lt_floor_add_one x
  have hpcx : primeCount x = primeCount (n : ℝ) := by
    rw [primeCount_eq x, primeCount_natCast_q8w3 n]
  have hnfact := hfacts_all n hn2657 hnle
  have hn_low : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := hnfact.1
  have hn_up : (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < 2.523 := hnfact.2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hx2r : (2 : ℝ) ≤ x := by linarith
  have hlin : 0 < liPV x - primeCount x := by
    have hmono := LeanLab.BS2022GRH.BrentRangeS63.liPV_mono (n : ℝ) x hn2 hnx
    rw [hpcx]
    linarith
  have hdiff_le : liPV x - primeCount x ≤ liPV ((n : ℝ) + 1) - primeCount (n : ℝ) := by
    have hmono := LeanLab.BS2022GRH.BrentRangeS63.liPV_mono x ((n : ℝ) + 1) hx2r hxn.le
    rw [hpcx]
    linarith
  have hlogsqrt_pos : 0 < Real.log x / Real.sqrt x :=
    div_pos (Real.log_pos (by linarith)) (Real.sqrt_pos.mpr hxpos)
  have hanti : Real.log x / Real.sqrt x ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) :=
    Real.log_div_sqrt_antitoneOn
      (by linarith [exp_two_le_2657_q8w3, hn2657R] : Real.exp 2 ≤ (n : ℝ))
      (by linarith [exp_two_le_2657_q8w3] : Real.exp 2 ≤ x)
      hnx
  have hn_up_nn : 0 ≤ liPV ((n : ℝ) + 1) - primeCount (n : ℝ) := by
    have hmono := LeanLab.BS2022GRH.BrentRangeS63.liPV_mono (n : ℝ) ((n : ℝ) + 1) hn2 (by linarith)
    linarith
  have hprod_le1 : (liPV x - primeCount x) * (Real.log x / Real.sqrt x) ≤
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log x / Real.sqrt x) :=
    mul_le_mul_of_nonneg_right hdiff_le hlogsqrt_pos.le
  have hprod_le2 : (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log x / Real.sqrt x) ≤
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hanti hn_up_nn
  have heq1 : (liPV x - primeCount x) * Real.log x / Real.sqrt x =
      (liPV x - primeCount x) * (Real.log x / Real.sqrt x) := by
    rw [div_eq_mul_inv]; ring
  have heq2 : (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) =
      (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    rw [div_eq_mul_inv]; ring
  constructor
  · rw [heq1]
    exact mul_pos hlin hlogsqrt_pos
  · rw [heq1]
    calc (liPV x - primeCount x) * (Real.log x / Real.sqrt x)
        ≤ (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log x / Real.sqrt x) := hprod_le1
      _ ≤ (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := hprod_le2
      _ = (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := heq2.symm
      _ < 2.523 := hn_up


/-- LEAF: Schoenfeld 1976 p. 340, (6.20) with 2.523 replaced by 2.444. MEDIUM.
`0 < {li x - π x} log x / √x < 2.444` for `2659 ≤ x < 3169`. S70: now proved in
`SchoenfeldFiniteS70` from its LEAF `table_6_20_low_int`, the table at the integers. -/
theorem display_6_20_low : ∀ x : ℝ, 2659 ≤ x → x < 3169 →
    0 < (liPV x - primeCount x) * log x / √x ∧
      (liPV x - primeCount x) * log x / √x < 2.444 := by
  exact LeanLab.BS2022GRH.SchoenfeldFiniteS70.display_6_20_low_of_leaf

/-- PROVED in S114, was a LEAF: Schoenfeld 1976 p. 340, "A direct calculation shows that (6.18) holds for
2,657 ≤ x < 2,659". MEDIUM. S70: now proved in `SchoenfeldFiniteS70` from its single
numerical LEAF, the enclosure `399.59 ≤ li 2657 ≤ 399.61`; S114: that enclosure is PROVED,
`SchoenfeldWireS114.direct_2657_S114`. -/
theorem direct_2657 : ∀ x : ℝ, 2657 ≤ x → x < 2659 →
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  exact LeanLab.BS2022GRH.SchoenfeldWireS114.direct_2657_S114

/-! ### Proved glue -/

/-- `a ≤ log x` once `exp a ≤ c ≤ x`. -/
lemma le_log_of_exp_le {a c x : ℝ} (h : exp a ≤ c) (hx : c ≤ x) : a ≤ log x := by
  have hc : 0 < c := lt_of_lt_of_le (exp_pos a) h
  rw [le_log_iff_exp_le (by linarith)]; linarith

lemma exp_eight_lt : exp 8 < 2981 := by
  have h : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  calc exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
    _ < 2981 := by norm_num

/-- `exp (8 - t) ≤ exp 8 / (1 + t)`. -/
lemma exp_sub_le (t : ℝ) (ht : 0 ≤ t) : exp (8 - t) ≤ exp 8 / (1 + t) := by
  rw [exp_sub, div_le_div_iff_of_pos_left (exp_pos 8) (exp_pos t) (by linarith)]
  linarith [add_one_le_exp t]

lemma log_ge_797 {x : ℝ} (hx : 3169 ≤ x) : 7.97 ≤ log x := by
  refine le_log_of_exp_le (c := 3169) ?_ hx
  have h := exp_sub_le 0.03 (by norm_num)
  have e : (8 : ℝ) - 0.03 = 7.97 := by norm_num
  rw [e] at h
  have := exp_eight_lt
  calc exp 7.97 ≤ exp 8 / (1 + 0.03) := h
    _ ≤ 2981 / (1 + 0.03) := by gcongr
    _ ≤ 3169 := by norm_num

lemma log_ge_784 {x : ℝ} (hx : 2659 ≤ x) : 7.84 ≤ log x := by
  refine le_log_of_exp_le (c := 2659) ?_ hx
  have h := exp_sub_le 0.16 (by norm_num)
  have e : (8 : ℝ) - 0.16 = 7.84 := by norm_num
  rw [e] at h
  have := exp_eight_lt
  calc exp 7.84 ≤ exp 8 / (1 + 0.16) := h
    _ ≤ 2981 / (1 + 0.16) := by gcongr
    _ ≤ 2659 := by norm_num

lemma log_ge_17 {x : ℝ} (hx : 5 * 10 ^ 7 ≤ x) : 17 ≤ log x := by
  refine le_log_of_exp_le (c := 5 * 10 ^ 7) ?_ hx
  have h : exp 17 = exp 1 ^ 17 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  calc exp 1 ^ 17 ≤ (2.7182818286 : ℝ) ^ 17 := by gcongr
    _ ≤ 5 * 10 ^ 7 := by norm_num

/-- From a table bound `0 < d log x / √x < c` with `8 π c ≤ log² x`, (6.18) follows. -/
lemma of_table {x c d : ℝ} (hx : 1 < x) (h0 : 0 < d * log x / √x) (h1 : d * log x / √x < c)
    (hc : c * (8 * 3.1416) ≤ log x ^ 2) : |-d| < √x * log x / (8 * π) := by
  have hl : 0 < log x := log_pos hx
  have hs : 0 < √x := sqrt_pos.mpr (by linarith)
  have hpi : π < 3.1416 := pi_lt_d4
  have hpi0 : 0 < π := pi_pos
  have hd : 0 < d := by
    by_contra hneg; rw [not_lt] at hneg
    have : d * log x / √x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg hl.le) hs.le
    linarith
  rw [abs_neg, abs_of_pos hd, lt_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ hs] at h1
  have hc0 : 0 < c := by
    have : 0 < d * log x := mul_pos hd hl
    nlinarith
  -- d log x < c √x, so d log x * 8π < c √x * 8 * 3.1416 ≤ √x log² x
  have h2 : d * log x * (8 * π) < c * √x * (8 * 3.1416) := by
    have : d * log x * (8 * π) ≤ d * log x * (8 * 3.1416) := by
      have : 0 < d * log x := mul_pos hd hl
      nlinarith
    nlinarith
  have h3 : c * √x * (8 * 3.1416) ≤ √x * log x * log x := by nlinarith
  have h4 : d * (8 * π) * log x < √x * log x * log x := by nlinarith
  exact lt_of_mul_lt_mul_right h4 hl.le

/-- (6.18) on `3169 ≤ x ≤ 5·10⁷`, from (6.20). -/
theorem range_3169 (x : ℝ) (h1 : 3169 ≤ x) (h2 : x ≤ 5 * 10 ^ 7) :
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  obtain ⟨a, b⟩ := display_6_20 x h1 h2
  have hl := log_ge_797 h1
  have e : primeCount x - liPV x = -(liPV x - primeCount x) := by ring
  rw [e]
  exact of_table (by linarith) a b (by nlinarith)

/-- (6.18) on `2659 ≤ x < 3169`, from the 2.444 form of (6.20). -/
theorem range_2659 (x : ℝ) (h1 : 2659 ≤ x) (h2 : x < 3169) :
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  obtain ⟨a, b⟩ := display_6_20_low x h1 h2
  have hl := log_ge_784 h1
  have e : primeCount x - liPV x = -(liPV x - primeCount x) := by ring
  rw [e]
  exact of_table (by linarith) a b (by nlinarith)

/-- (6.18) on `5·10⁷ ≤ x ≤ 49·10⁸`, from the Brent range: `4613.5 < √x log x / (8π)`. -/
theorem range_brent (x : ℝ) (h1 : 5 * 10 ^ 7 ≤ x) (h2 : x ≤ 49 * 10 ^ 8) :
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  have hb := brent_range x h1 h2
  have hl := log_ge_17 h1
  have hs : 7071 ≤ √x := by
    rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hpi : π < 3.1416 := pi_lt_d4
  have hpi0 : 0 < π := pi_pos
  rw [lt_div_iff₀ (by positivity)]
  have : 7071 * 17 ≤ √x * log x := by nlinarith
  nlinarith

/-- The display after (6.19b): for `x ≥ ξ > 1`,
`π x - li x = (θ x - x)/log x + ∫_ξ^x (θ y - y)/(y log² y) dy - ξ'`,
from (6.19a) and [10, (7.6)]. -/
theorem display_after_6_19b (ξ x : ℝ) (hξ : 1 < ξ) (hx : ξ ≤ x) :
    primeCount x - liPV x = (Chebyshev.theta x - x) / log x
      + (∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2)) - xiPrime ξ := by
  have hA := display_6_19a ξ x hξ hx
  have hB := rs62_7_6 ξ x hξ hx
  have hsub : uIcc ξ x ⊆ Ioi 1 := by
    intro y hy; rw [uIcc_of_le hx] at hy; exact lt_of_lt_of_le hξ hy.1
  have hcont : ContinuousOn (fun y : ℝ => 1 / (y * log y ^ 2)) (uIcc ξ x) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_id.mul ((continuousOn_log.mono (fun y hy => by
        have := hsub hy; simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_gt
          (lt_trans one_pos this))).pow 2)
    · intro y hy
      have h1 : 1 < y := hsub hy
      have : 0 < log y := log_pos h1
      positivity
  have hI1 : IntervalIntegrable (fun y => Chebyshev.theta y / (y * log y ^ 2)) volume ξ x := by
    have hm : IntervalIntegrable Chebyshev.theta volume ξ x :=
      Chebyshev.theta_mono.intervalIntegrable
    have := hm.mul_continuousOn hcont
    refine this.congr (fun y _ => ?_)
    simp [div_eq_mul_inv]
  have hc2 : ContinuousOn (fun y : ℝ => 1 / log y ^ 2) (uIcc ξ x) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_log.mono (fun y hy => by
        have := hsub hy; simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_gt
          (lt_trans one_pos this))).pow 2
    · intro y hy
      have : 0 < log y := log_pos (hsub hy)
      positivity
  have hI2 : IntervalIntegrable (fun y : ℝ => 1 / log y ^ 2) volume ξ x :=
    hc2.intervalIntegrable
  have hdiff : (∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2)) =
      (∫ y in ξ..x, Chebyshev.theta y / (y * log y ^ 2)) - ∫ y in ξ..x, 1 / log y ^ 2 := by
    rw [← integral_sub hI1 hI2]
    refine integral_congr (fun y hy => ?_)
    have h1 : 1 < y := hsub hy
    have hy0 : y ≠ 0 := by linarith
    have hl : log y ≠ 0 := (log_pos h1).ne'
    field_simp
  rw [hdiff]
  unfold xiPrime
  have hl : log ξ ≠ 0 := (log_pos hξ).ne'
  have hlx : log x ≠ 0 := (log_pos (lt_of_lt_of_le hξ hx)).ne'
  have e1 : (Chebyshev.theta x - x) / log x = Chebyshev.theta x / log x - x / log x := by
    rw [sub_div]
  have e2 : (ξ - Chebyshev.theta ξ) / log ξ = ξ / log ξ - Chebyshev.theta ξ / log ξ := by
    rw [sub_div]
  rw [e1, e2]
  linarith

/-- `∫_ξ^x 1/(8π√y) dy = (√x - √ξ)/(4π)` for `0 < ξ ≤ x`. -/
lemma integral_inv_sqrt {ξ x : ℝ} (hξ : 0 < ξ) (hx : ξ ≤ x) :
    ∫ y in ξ..x, 1 / (8 * π * √y) = (√x - √ξ) / (4 * π) := by
  have hpi : 0 < π := pi_pos
  have key : ∀ y ∈ uIcc ξ x, HasDerivAt (fun y => √y / (4 * π)) (1 / (8 * π * √y)) y := by
    intro y hy
    rw [uIcc_of_le hx] at hy
    have hy0 : 0 < y := lt_of_lt_of_le hξ hy.1
    have h := (hasDerivAt_sqrt hy0.ne').div_const (4 * π)
    convert h using 1
    have : 0 < √y := sqrt_pos.mpr hy0
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt key]
  · ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.mul continuous_sqrt.continuousOn
    · intro y hy
      rw [uIcc_of_le hx] at hy
      have : 0 < √y := sqrt_pos.mpr (lt_of_lt_of_le hξ hy.1)
      positivity

/-- (6.18) for `x ≥ 23·10⁸` under RH: the estimate after (6.19b) with (6.1), (6.3)
and `ξ = 10⁸`, where `|ξ'| < 89 < √ξ / (4π)`. -/
theorem range_large (hRH : RiemannHypothesis) (x : ℝ) (hx : 23 * 10 ^ 8 ≤ x) :
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = 10 ^ 8 := ⟨_, rfl⟩
  have hξ1 : 1 < ξ := by norm_num [hξdef]
  have hξx : ξ ≤ x := by rw [hξdef]; linarith
  have hpi : 0 < π := pi_pos
  have hpi4 : π < 3.1416 := pi_lt_d4
  have hx1 : 1 < x := by linarith
  have hl : 0 < log x := log_pos hx1
  have hsx : 0 < √x := sqrt_pos.mpr (by linarith)
  rw [display_after_6_19b ξ x hξ1 hξx]
  -- first term
  have hT1 : |(Chebyshev.theta x - x) / log x| < √x * (log x - 2) / (8 * π) := by
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl]
    have := thm10_61 hRH x hx
    calc |Chebyshev.theta x - x| < √x * (log x - 2) * log x / (8 * π) := this
      _ = √x * (log x - 2) / (8 * π) * log x := by ring
  -- integral term
  have hT2 : |∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2)| ≤ (√x - √ξ) / (4 * π) := by
    rw [← integral_inv_sqrt (by linarith) hξx, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hξx ?_ ?_
    · filter_upwards with y hy
      have hy599 : 599 ≤ y := by
        have : ξ < y := hy.1
        rw [hξdef] at this; linarith
      have hy1 : 1 < y := by linarith
      have hly : 0 < log y := log_pos hy1
      have hsy : 0 < √y := sqrt_pos.mpr (by linarith)
      have hb := thm10_63 hRH y hy599
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < y * log y ^ 2),
        div_le_iff₀ (by positivity)]
      have hyy : y / √y = √y := div_sqrt
      have : 1 / (8 * π * √y) * (y * log y ^ 2) = √y * log y ^ 2 / (8 * π) := by
        calc 1 / (8 * π * √y) * (y * log y ^ 2) = (y / √y) * log y ^ 2 / (8 * π) := by ring
          _ = √y * log y ^ 2 / (8 * π) := by rw [hyy]
      rw [this]; exact hb.le
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact continuousOn_const.mul continuous_sqrt.continuousOn
      · intro y hy
        rw [uIcc_of_le hξx] at hy
        have : 0 < √y := sqrt_pos.mpr (by linarith [hy.1])
        positivity
  have hT3 : |xiPrime ξ| < 89 := by rw [hξdef]; exact xiPrime_1e8
  have hsξ : √ξ = 10 ^ 4 := by
    rw [hξdef, show (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  rw [hsξ] at hT2
  have habs := abs_sub (((Chebyshev.theta x - x) / log x)
    + ∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2)) (xiPrime ξ)
  have habs2 := abs_add_le (((Chebyshev.theta x - x) / log x))
    (∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2))
  have hgoal : √x * (log x - 2) / (8 * π) + (√x - 10 ^ 4) / (4 * π) + 89 ≤
      √x * log x / (8 * π) := by
    have e : √x * (log x - 2) / (8 * π) + (√x - 10 ^ 4) / (4 * π) + 89 =
        √x * log x / (8 * π) - (10 ^ 4 / (4 * π) - 89) := by
      field_simp; ring
    rw [e]
    have : 89 ≤ 10 ^ 4 / (4 * π) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  calc _ ≤ _ := habs
    _ ≤ |(Chebyshev.theta x - x) / log x|
        + |∫ y in ξ..x, (Chebyshev.theta y - y) / (y * log y ^ 2)| + |xiPrime ξ| := by
          linarith
    _ < √x * (log x - 2) / (8 * π) + (√x - 10 ^ 4) / (4 * π) + 89 := by linarith
    _ ≤ _ := hgoal

/-- **Schoenfeld 1976 Corollary 1, display (6.18)**, assembled from the leaves above:
the statement `PaperInputs148.Lemma1J`. CONDITIONAL ON the cited leaves of this file. -/
theorem cor1_6_18 : PaperInputs148.Lemma1J := by
  intro hRH x hx
  refine le_of_lt ?_
  by_cases h1 : x < 2659
  · exact direct_2657 x hx h1
  by_cases h2 : x < 3169
  · exact range_2659 x (by linarith) h2
  by_cases h3 : x ≤ 5 * 10 ^ 7
  · exact range_3169 x (by linarith) h3
  by_cases h4 : x ≤ 49 * 10 ^ 8
  · exact range_brent x (by linarith) h4
  exact range_large hRH x (by linarith)

end

end LeanLab.BS2022GRH.SchoenfeldCor1S63

#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.rs62_7_6
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.display_after_6_19b
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.integral_inv_sqrt
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.range_large
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.range_brent
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.range_3169
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.range_2659
#print axioms LeanLab.BS2022GRH.SchoenfeldCor1S63.cor1_6_18
