/-
P0059 arXiv 1407.7902v1, pages 6 and 7, displays 2.32 and 2.47.
A count for the bottom of the endpoint tail.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointZeroCertificate834
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task834

open Real Set Finset Task259 Task399
open private StripZero from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
open private hasDerivAt_countMain from LeanLab.KadiriLumley2014.ZeroBounds259

/-- Page 6 display 2.32. The number of positive zeros in the first
part of the endpoint tail is at most seven hundred million.
CONDITIONAL ON the Rosser count. -/
theorem endpoint_near_count_le (hCount : RosserCountBound) :
    inclusiveCount 30800000000 - zeroCount 30610000000 ≤ 700000000 := by
  let a : ℝ := 30610000000
  let b : ℝ := 30800000000
  have hπ : (3.14 : ℝ) ≤ π := Real.pi_gt_d2.le
  have hE (k : ℕ) : (2.718 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hE22 : (2.718 : ℝ) ^ 22 ≤ Real.exp 22 := hE 22
  have hE25 : b ≤ Real.exp 25 :=
    (by norm_num [b] : b ≤ (2.718 : ℝ) ^ 25).trans (hE 25)
  have hLogR (t : ℝ) (ht : a ≤ t) (ht' : t ≤ b) : countRemainder t ≤ 18 := by
    have ht0 : 0 < t := by dsimp [a] at ht; linarith
    have hlog : Real.log t ≤ 25 := (Real.log_le_iff_le_exp ht0).mpr (ht'.trans hE25)
    have hpos : 0 < Real.log t := Real.log_pos (by dsimp [a] at ht; linarith)
    have hloglog := Real.log_le_sub_one_of_pos hpos
    unfold countRemainder
    linarith
  have hlog : Real.log (b / (2 * π)) ≤ 22.5 := by
    refine (Real.log_le_iff_le_exp (by dsimp [b]; positivity)).mpr ?_
    have he : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
    have hscale : b / (2 * π) ≤ b / (2 * 3.14) := by
      exact div_le_div_of_nonneg_left (by dsimp [b]; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hπ (by positivity))
    calc
      _ ≤ b / (2 * 3.14) := hscale
      _ ≤ (2.718 : ℝ) ^ 22 * 1.5 := by norm_num [b]
      _ ≤ Real.exp 22 * Real.exp 0.5 := mul_le_mul hE22 he (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hMain : countMain b - countMain a ≤ 684000000 := by
    have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := by dsimp [a] at ht; linarith [ht.1]
    have hD (t : ℝ) (ht : t ∈ Icc a b) :
        ‖1 / (2 * π) * Real.log (t / (2 * π))‖ ≤ (3.6 : ℝ) := by
      have ht0 := hpos t ht
      have h1 : 1 ≤ t / (2 * π) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp [a] at ht
        linarith [ht.1, Real.pi_lt_four]
      have hLog := (Real.log_le_log (by positivity : 0 < t / (2 * π))
        (div_le_div_of_nonneg_right ht.2 (by positivity))).trans hlog
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h1))]
      have hRec : 1 / (2 * π) ≤ 1 / (2 * 3.14) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hπ (by positivity))
      exact (mul_le_mul hRec hLog (Real.log_nonneg h1) (by positivity)).trans (by norm_num)
    have hab : a ≤ b := by norm_num [a, b]
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_countMain (hpos t ht)).hasDerivWithinAt) hD ha hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have h' := (le_abs_self (countMain b - countMain a)).trans h
    norm_num [a, b] at h' ⊢
    linarith only [h']
  have hCa := (abs_le.mp (hCount a (by norm_num [a]))).1
  have hCb := (abs_le.mp (inclusive_rosser_bound hCount (T := b) (by norm_num [b]))).2
  change inclusiveCount b - zeroCount a ≤ _
  linarith [hLogR a le_rfl (by norm_num [a, b]), hLogR b (by norm_num [a, b]) le_rfl]

/-- Page 7 display 2.47. The contribution of the bottom part of the
endpoint tail to the positive reciprocal-power sum is bounded by its count.
CONDITIONAL ON the Rosser count. -/
theorem endpoint_near_power_le (m : ℕ) (hCount : RosserCountBound)
    (s : Finset StripZero)
    (hs : ∀ z ∈ s, (30610000000 : ℝ) < z.1.im ∧ z.1.im ≤ 30800000000) :
    ∑ z ∈ s, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / z.1.im ^ (m + 1) ≤
      700000000 / (30610000000 : ℝ) ^ (m + 1) := by
  let f (z : StripZero) := if 0 < z.1.im then (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) *
    (if z.1.im ≤ 30800000000 then 1 else 0) else 0
  let g (z : StripZero) := if 0 < z.1.im then (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) *
    (if z.1.im < 30610000000 then 1 else 0) else 0
  have hf : Summable f := inclusiveCount_summable 30800000000
  have hg : Summable g := zeroCount_summable 30610000000
  have hsum : ∑ z ∈ s, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) ≤ 700000000 := by
    have hnot (z : StripZero) : 0 ≤ f z - g z := by
      by_cases hp : 0 < z.1.im
      · have hmon (hz : z.1.im < 30610000000) : z.1.im ≤ 30800000000 :=
          hz.le.trans (by norm_num)
        by_cases hhi : z.1.im ≤ 30800000000
        · by_cases hlo : z.1.im < 30610000000
          · simp [f, g, hp, hhi, hlo]
          · simp [f, g, hp, hhi, hlo]
        · have hlo : ¬ z.1.im < 30610000000 := fun hh => hhi (hmon hh)
          simp [f, g, hp, hhi, hlo]
      · simp [f, g, hp]
    calc
      _ = ∑ z ∈ s, (f z - g z) := Finset.sum_congr rfl fun z hz => by
        have hz0 : 0 < z.1.im := by linarith [(hs z hz).1]
        simp [f, g, hz0, (hs z hz).2, not_lt_of_ge (hs z hz).1.le]
      _ ≤ ∑' z, (f z - g z) := (hf.sub hg).sum_le_tsum s (fun z _ => hnot z)
      _ = inclusiveCount 30800000000 - zeroCount 30610000000 := hf.tsum_sub hg
      _ ≤ _ := endpoint_near_count_le hCount
  calc
    _ ≤ ∑ z ∈ s, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) /
        (30610000000 : ℝ) ^ (m + 1) := by
      apply Finset.sum_le_sum
      intro z hz
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by norm_num) (hs z hz).1.le _
    _ = (∑ z ∈ s, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ)) /
        (30610000000 : ℝ) ^ (m + 1) := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hsum (by positivity)

end LeanLab.KadiriLumley2014.Task834
