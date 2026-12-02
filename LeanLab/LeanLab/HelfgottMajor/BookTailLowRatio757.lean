import LeanLab.HelfgottMajor.BookTailRates757
import LeanLab.HelfgottMajor.BookT143Range

/-!
The Gaussian part of the corrected scalar comparison in Helfgott Major arcs page 42,
display 4.40, using the envelope in book Part IV display 16.34.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real Set S16LargeSide S16LargeNumeric

/-- At ratio at most one, the Gaussian term pays the integral and boundary budget. -/
theorem large_scalar_gauss_of_low_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : T ≤ (π * δ) ^ 2) (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) *
        (log ((q : ℝ) * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) /
          (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  let p := (π * δ) ^ 2
  have hp : 0 < p := by dsimp [p]; positivity
  let r := T / p
  have hr0 : 0 < r := div_pos hT0 hp
  have hr1 : r ≤ 1 := (div_le_one hp).2 hr
  have hTr : 144 ≤ T * r := by
    have hs : 16 * π ^ 2 * p ≤ T ^ 2 := by
      calc
        _ = (4 * π ^ 2 * |δ|) ^ 2 := by
          dsimp only [p]
          rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]
          ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans hT) 2
    have hp144 : 144 * p ≤ 16 * π ^ 2 * p := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
    have hdiv := (le_div_iff₀ hp).2 (hp144.trans hs)
    change 144 ≤ T * (T / p)
    rwa [show T * (T / p) = T ^ 2 / p by ring]
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 2 ≤ L := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    have he : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      calc
        _ ≤ (3 : ℝ) * 3 := mul_le_mul (by linarith [exp_one_lt_d9])
          (by linarith [exp_one_lt_d9]) (exp_pos _).le (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ T := by linarith [pi_lt_four]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hw : r / 5 ≤ arccos (1 / BookE.ups r) / 2 := by
    have hs : √(1 + r ^ 2) ≤ 1.5 := by
      apply sqrt_le_iff.2
      refine ⟨by norm_num, ?_⟩
      linarith [pow_le_pow_left₀ hr0.le hr1 2]
    have hs2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
    have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
      unfold BookE.ups
      exact sq_sqrt (by positivity)
    have hu1 : 1 ≤ BookE.ups r := (S16EnvProof.ups_gt_one hr0).le
    have hu1sq : 1 ≤ BookE.ups r ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu1 2
    have hident : r ^ 2 = 4 * BookE.ups r ^ 2 * (BookE.ups r ^ 2 - 1) := by
      rw [hu2]
      nlinarith only [hs2]
    have hangle : r / 2.5 ≤ arccos (1 / BookE.ups r) := by
      refine le_trans ?_ (Real.sin_le (arccos_nonneg _))
      rw [Real.sin_arccos, Real.le_sqrt' (by positivity),
        show (r / 2.5) ^ 2 = r ^ 2 / 2.5 ^ 2 by ring,
        show (1 / BookE.ups r) ^ 2 = 1 / BookE.ups r ^ 2 by ring, hident]
      generalize BookE.ups r ^ 2 = U at *
      have hU0 : 0 < U := by linarith
      have hUm : U ≤ 1.25 := by linarith
      rw [show 1 - 1 / U = (U - 1) / U by field_simp, div_le_div_iff₀ (by norm_num) hU0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1sq)
        (show 0 ≤ 2.5 ^ 2 - 4 * U ^ 2 by
          linarith [pow_le_pow_left₀ hU0.le hUm 2])]
    calc
      _ = (r / 2.5) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hangle (by norm_num)
  have hiT : 1 / T ≤ r / 144 := by
    apply (div_le_iff₀ hT0).2
    calc
      _ ≤ T * r / 144 := by linarith
      _ = _ := by ring
  have hinv : 0.19 * r ≤ rateInv δ T := by
    change 0.19 * r ≤ arccos (1 / BookE.ups r) / 2 - _
    have hs : 1 / (2 * T) = (1 / T) / 2 := by ring
    split_ifs
    · rw [hs]
      linarith
    · linarith
  have hm : 0.19 * r ≤ rateMain q δ T := by
    have hqT : 1 / (T * L) ≤ (1 / T) / 2 := by
      rw [show (1 / T) / 2 = 1 / (T * 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hL hT0.le)
    have hw' : 0.2 * r ≤ arccos (1 / BookE.ups r) / 2 := by linarith
    change _ ≤ arccos (1 / BookE.ups r) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) - 1 / (T * L)
    have hs : 1 / (2 * T) = (1 / T) / 2 := by ring
    split_ifs
    · rw [hs]
      linarith
    · linarith
  have hRm : 0 < rateMain q δ T := (by positivity : 0 < 0.19 * r).trans_le hm
  have hRi : 0 < rateInv δ T := (by positivity : 0 < 0.19 * r).trans_le hinv
  have hMain : L / (2 * π * rateMain q δ T) ≤ 0.88 * (L / r) := by
    have hrecip : 1 / (2 * π * rateMain q δ T) ≤ 0.88 / r := by
      rw [div_le_div_iff₀ (by positivity) hr0]
      have hden : 6 * (0.19 * r) ≤ 2 * π * rateMain q δ T :=
        mul_le_mul (by linarith [pi_gt_three]) hm (by positivity) (by positivity)
      linarith
    calc
      _ = L * (1 / (2 * π * rateMain q δ T)) := by ring
      _ ≤ L * (0.88 / r) := mul_le_mul_of_nonneg_left hrecip hL0.le
      _ = _ := by ring
  have hLdiv : L ≤ L / r :=
    (le_div_iff₀ hr0).mpr (mul_le_of_le_one_right hL0.le hr1)
  have hInv : 1 / (4 * T * rateInv δ T) ≤ 0.01 * (L / r) := by
    have hden : 100 ≤ 4 * T * rateInv δ T := by
      have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * T)
      nlinarith only [hm, hTr]
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hden
    linarith
  have hBracket : L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B ≤
      5.09 * (L / r) := by
    change 2 * B ≤ 4.2 * L at hB
    linarith
  have hE : 0.114 * r ≤ BookE.E r := by
    have ht : (0.42706 : ℝ) ≤ arctan 0.45508 :=
      BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])
    have hs := BookT143Range.E_at (b := 1) (sL := 1.41421) (sU := 1.41422)
      (XL := 0.45508) (uU := 1.09869) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ht
    have h := BookL1523.lemma_15_23 (show r ∈ Ioi (0 : ℝ) from hr0)
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) hr1
    change BookE.E 1 / 1 ≤ BookE.E r / r at h
    apply (le_div_iff₀ hr0).mp
    rw [div_one] at h
    linarith
  have hframe : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ 1.33 := by
    have hcoef : 1 + 5.6 / T ≤ 1.056 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
        (by norm_num : (0 : ℝ) < 100) hT100
      linarith
    have hs : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    have hm : min 1 (√T / (2 * π * |δ|)) ≤ 0.5 := by
      apply (min_le_right _ _).trans
      rw [div_le_iff₀ (by positivity)]
      have hh := sqrt_le_sqrt hr
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at hh
      simpa only [show (0.5 : ℝ) * (2 * π * |δ|) = π * |δ| by ring] using hh
    have hpos : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    exact (mul_le_mul hcoef (mul_le_mul hs hm hpos (by norm_num)) (by positivity)
      (by norm_num)).trans (by norm_num)
  have hExp : exp (-BookE.E r * T) ≤ 0.38 * exp (-0.1065 * r * T) := by
    rw [show -BookE.E r * T = -0.1065 * r * T + -((BookE.E r - 0.1065 * r) * T) by ring, exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have ha : 1.08 ≤ (BookE.E r - 0.1065 * r) * T := by
      nlinarith only [hTr, mul_le_mul_of_nonneg_right hE hT0.le]
    refine (exp_le_exp.2 (show -((BookE.E r - 0.1065 * r) * T) ≤ -1.08 by linarith)).trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.08 by norm_num)]
  have hEnv : bookEnv δ T ≤ (1.33 * 0.38) * exp (-0.1065 * r * T) := by
    unfold bookEnv
    have h := mul_le_mul hframe hExp (exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1.33)
    exact h.trans_eq (by ring)
  have hGauss :
      3 * (L / r) * exp (-0.1065 * r * T) ≤
        4.226 * (exp (-(0.1065 / p) * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / p) * T ^ 2)) / (2 * (0.1065 / p) * T))) := by
    have e1 : -(0.1065 / p) * T ^ 2 = -0.1065 * r * T := by dsimp [r]; ring
    have e2 : 2 * (0.1065 / p) * T = 0.213 * r := by dsimp [r]; ring
    have e3 : 2 * (0.1065 / p) * T ^ 2 = 0.213 * (T * r) := by dsimp [r]; ring
    have hj : 0.96 ≤ 1 - 1 / (0.213 * (T * r)) := by
      have hden : 30 ≤ 0.213 * (T * r) := by linarith
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 30) hden
      linarith
    have hk : (3 : ℝ) ≤ 4.226 / (2 * π) * (0.96 / 0.213) := by
      rw [show 4.226 / (2 * π) * (0.96 / 0.213) =
        (4.226 * (0.96 / 0.213)) / (2 * π) by ring, le_div_iff₀ (by positivity)]
      linarith [pi_lt_d2]
    rw [e1, e2, e3]
    calc
      _ = 3 * ((L / r) * exp (-0.1065 * r * T)) := by ring
      _ ≤ (4.226 / (2 * π) * (0.96 / 0.213)) * ((L / r) * exp (-0.1065 * r * T)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 4.226 * (exp (-0.1065 * r * T) * (L / (2 * π)) * (0.96 / (0.213 * r))) := by ring
      _ ≤ _ := by
        have hf := div_le_div_of_nonneg_right hj (show 0 ≤ 0.213 * r by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by norm_num)
  calc
    _ = bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (5.09 * (L / r)) := mul_le_mul_of_nonneg_left hBracket (S16LargeCount.bookEnv_nonneg δ hT0)
    _ ≤ ((1.33 * 0.38) * exp (-0.1065 * r * T)) * (5.09 * (L / r)) :=
      mul_le_mul_of_nonneg_right hEnv (by positivity)
    _ ≤ 3 * (L / r) * exp (-0.1065 * r * T) := by
      calc
        _ = (1.33 * 0.38 * 5.09) * ((L / r) * exp (-0.1065 * r * T)) := by ring
        _ ≤ 3 * ((L / r) * exp (-0.1065 * r * T)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    _ ≤ _ := hGauss

end LeanLab.HelfgottMajor.BookTail757
