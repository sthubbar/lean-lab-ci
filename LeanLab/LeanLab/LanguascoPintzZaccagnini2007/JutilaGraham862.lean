import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129
import LeanLab.LanguascoPintzZaccagnini2007.GrahamMoments850

/-!
The upper cutoff in Jutila page 49 after removing the term at one.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

noncomputable section

/-- Clipping the upper weight cutoff changes the numerator by a multiple of the Möbius divisor
sum. For indices at least two that sum is zero. -/
theorem jutA_clip_upper862 (z₁ z₂ u : ℝ) (hz : 0 < z₁) (hzu : z₁ < u) (huz : u ≤ z₂)
    (n : ℕ) (hn : 2 ≤ n) (hnu : (n : ℝ) ≤ u) :
    Real.log (z₂ / z₁) * jutA1129 z₁ z₂ n = Real.log (u / z₁) * jutA1129 z₁ u n := by
  have hu : 0 < u := hz.trans hzu
  have hz₂ : 0 < z₂ := hu.trans_le huz
  have hlog₂ : 0 < Real.log (z₂ / z₁) := Real.log_pos ((one_lt_div hz).mpr (hzu.trans_le huz))
  have hlogu : 0 < Real.log (u / z₁) := Real.log_pos ((one_lt_div hz).mpr hzu)
  have hsum : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    have h : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply, ite_eq_right (by omega)]
    exact_mod_cast h
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      Real.log (z₂ / z₁) * jutLam1129 z₁ z₂ d - Real.log (u / z₁) * jutLam1129 z₁ u d =
        Real.log (z₂ / u) * (ArithmeticFunction.moebius d : ℝ) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hdu : (d : ℝ) ≤ u := (show (d : ℝ) ≤ n by exact_mod_cast Nat.divisor_le hd).trans hnu
    by_cases hdz : (d : ℝ) < z₁
    · simp only [jutLam1129, ite_eq_left hdz]
      rw [Real.log_div hz₂.ne' hz.ne', Real.log_div hu.ne' hz.ne', Real.log_div hz₂.ne' hu.ne']
      ring
    · simp only [jutLam1129, ite_eq_right hdz, ite_eq_left hdu, ite_eq_left (hdu.trans huz)]
      rw [show Real.log (z₂ / z₁) * ((ArithmeticFunction.moebius d : ℝ) *
          (Real.log (z₂ / d) / Real.log (z₂ / z₁))) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (z₂ / d) by field_simp,
        show Real.log (u / z₁) * ((ArithmeticFunction.moebius d : ℝ) *
          (Real.log (u / d) / Real.log (u / z₁))) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) by field_simp]
      rw [Real.log_div hz₂.ne' hd0.ne', Real.log_div hu.ne' hd0.ne', Real.log_div hz₂.ne' hu.ne']
      ring
  apply sub_eq_zero.mp
  unfold jutA1129
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_zero]

/-- Jutila page 49, Lemma 4. A bound for cutoffs no higher than the summation limit supplies the
other range after clipping. Conditional on the large range bound from Graham. -/
theorem jut_graham_upper_of_large_range862
    (hlarge : ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ, z₂ ≤ m →
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := hlarge
  refine ⟨C, hC, fun z₁ z₂ hz₁ h12 m => ?_⟩
  by_cases h₂m : z₂ ≤ (m : ℝ)
  · exact hbound z₁ z₂ hz₁ h12 m h₂m
  let L := Real.log (z₂ / z₁)
  have hz : 0 < z₁ := by linarith
  have hL : 0 < L := Real.log_pos ((one_lt_div hz).mpr h12)
  change ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤ C * m * (1 / L + 1 / L ^ 2)
  by_cases hm₁ : (m : ℝ) ≤ z₁
  · have hn (n : ℕ) (hn : n ∈ Finset.Icc 2 m) : jutA1129 z₁ z₂ n ^ 2 = 0 := by
      obtain ⟨hn2, hnm⟩ := Finset.mem_Icc.mp hn
      have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
      rw [jutA_small1129 z₁ z₂ hz h12 n (hnm'.trans hm₁), ite_eq_right (by omega)]
      norm_num
    rw [Finset.sum_eq_zero hn]
    positivity
  let U := Real.log ((m : ℝ) / z₁)
  have hmz : z₁ < (m : ℝ) := lt_of_not_ge hm₁
  have hU : 0 < U := Real.log_pos ((one_lt_div hz).mpr hmz)
  have hUL : U ≤ L := Real.log_le_log (div_pos (hz.trans hmz) hz)
    (div_le_div_of_nonneg_right (le_of_not_ge h₂m) hz.le)
  have hscale (n : ℕ) (hn : n ∈ Finset.Icc 2 m) :
      jutA1129 z₁ z₂ n ^ 2 = (U / L) ^ 2 * jutA1129 z₁ m n ^ 2 := by
    obtain ⟨hn2, hnm⟩ := Finset.mem_Icc.mp hn
    have he : L * jutA1129 z₁ z₂ n = U * jutA1129 z₁ m n :=
      jutA_clip_upper862 z₁ z₂ m hz hmz (le_of_not_ge h₂m) n hn2 (by exact_mod_cast hnm)
    have he' : jutA1129 z₁ z₂ n = (U / L) * jutA1129 z₁ m n := by
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hL.ne').mpr (by simpa only [mul_comm] using he)
    rw [he', mul_pow]
  calc
    _ = (U / L) ^ 2 * ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ m n ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hscale
    _ ≤ (U / L) ^ 2 * (C * m * (1 / U + 1 / U ^ 2)) :=
      mul_le_mul_of_nonneg_left (hbound z₁ m hz₁ hmz m le_rfl) (sq_nonneg _)
    _ = C * m / L ^ 2 * (U + 1) := by field_simp
    _ ≤ C * m / L ^ 2 * (L + 1) := mul_le_mul_of_nonneg_left (add_le_add hUL le_rfl) (by positivity)
    _ = _ := by field_simp

/-- Graham pages 84 and 93. Three applications of the truncated Möbius correlation bound yield
Jutila's mean square upper estimate. The correlation estimate is the cited hypothesis. -/
theorem jut_graham_upper_of_correlations862
    (hcor :
      let S (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z / d)) 0
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (N : ℕ), 1 < u → u ≤ v → v ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, S u n * S v n) - N * Real.log u| ≤ C * N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  apply jut_graham_upper_of_large_range862
  let S (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors,
    (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z / d)) 0
  obtain ⟨C, hC, h⟩ := hcor
  refine ⟨4 * C + 1, by positivity, ?_⟩
  intro z₁ z₂ hz₁ h12 m hm
  let L := Real.log (z₂ / z₁)
  have h₁ : 0 < z₁ := by linarith
  have h₂ : 0 < z₂ := h₁.trans h12
  have hL : 0 < L := Real.log_pos ((one_lt_div h₁).mpr h12)
  have hterm (d : ℕ) (hd : 0 < d) : L * jutLam1129 z₁ z₂ d =
      (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z₂ / d)) 0 -
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z₁ / d)) 0 := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    by_cases hz : (d : ℝ) < z₁
    · have h₁d := Real.log_nonneg ((one_le_div hd').2 hz.le)
      have h₂d := Real.log_nonneg ((one_le_div hd').2 (hz.le.trans h12.le))
      rw [jutLam1129, ite_eq_left hz, max_eq_left h₁d, max_eq_left h₂d]
      dsimp [L]
      rw [Real.log_div h₂.ne' h₁.ne', Real.log_div h₂.ne' hd'.ne', Real.log_div h₁.ne' hd'.ne']
      ring
    · have h₁d := Real.log_nonpos (div_pos h₁ hd').le ((div_le_one hd').2 (le_of_not_gt hz))
      by_cases hd₂ : (d : ℝ) ≤ z₂
      · have h₂d := Real.log_nonneg ((one_le_div hd').2 hd₂)
        rw [jutLam1129, ite_eq_right hz, ite_eq_left hd₂, max_eq_left h₂d, max_eq_right h₁d, mul_zero, sub_zero]
        change L * ((ArithmeticFunction.moebius d : ℝ) * (Real.log (z₂ / d) / L)) = _
        field_simp
      · have h₂d := Real.log_nonpos (div_pos h₂ hd').le ((div_le_one hd').2 (le_of_not_ge hd₂))
        rw [jutLam1129, ite_eq_right hz, ite_eq_right hd₂, max_eq_right h₁d, max_eq_right h₂d]
        ring
  have hweight (n : ℕ) : L * jutA1129 z₁ z₂ n = S z₂ n - S z₁ n := by
    unfold jutA1129 S
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d hd => hterm d (Nat.pos_of_mem_divisors hd)
  have h11 := (abs_le.mp (h z₁ z₁ m hz₁ le_rfl (h12.le.trans hm))).2
  have h12low := (abs_le.mp (h z₁ z₂ m hz₁ h12.le hm)).1
  have h22 := (abs_le.mp (h z₂ z₂ m (hz₁.trans h12) le_rfl hm)).2
  have hexpand : ∑ n ∈ Finset.Icc 1 m, (S z₂ n - S z₁ n) ^ 2 =
      (∑ n ∈ Finset.Icc 1 m, S z₁ n * S z₁ n) +
        (∑ n ∈ Finset.Icc 1 m, S z₂ n * S z₂ n) -
          2 * (∑ n ∈ Finset.Icc 1 m, S z₁ n * S z₂ n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hscale : (∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2) * L ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 m, (S z₂ n - S z₁ n) ^ 2 := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ n ∈ Finset.Icc 2 m, (S z₂ n - S z₁ n) ^ 2 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_comm, ← mul_pow, hweight]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
        intro n _ _
        positivity
  have hLdiff : Real.log z₂ - Real.log z₁ ≤ L := by
    exact le_of_eq (Real.log_div h₂.ne' h₁.ne').symm
  change _ ≤ (4 * C + 1) * m * (1 / L + 1 / L ^ 2)
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 m, (S z₂ n - S z₁ n) ^ 2) / L ^ 2 :=
      (le_div_iff₀ (by positivity)).2 hscale
    _ ≤ _ := by
      rw [hexpand, add_comm (4 * C) 1]
      exact graham_square_bound_of_moments_task850 (m : ℝ) (Real.log z₁) (Real.log z₂) L _ _ _ C
        (Nat.cast_nonneg m) hL hC hLdiff (by linarith only [h11])
        (by linarith only [h12low]) (by linarith only [h22])

open Filter
open scoped Topology

/-- Graham page 84. Continuity at positive cutoffs supplies the endpoint correlations needed
by the mean square reduction. Conditional on the printed correlation estimate. -/
theorem jut_graham_upper_of_printed_correlations862
    (hcor :
      let S (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z / d)) 0
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (N : ℕ), 1 < u → u < v → v < N →
        |(∑ n ∈ Finset.Icc 1 N, S u n * S v n) - N * Real.log u| ≤ C * N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  apply jut_graham_upper_of_correlations862
  let S (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors,
    (ArithmeticFunction.moebius d : ℝ) * max (Real.log (z / d)) 0
  obtain ⟨C, hC, hopen⟩ := hcor
  refine ⟨C, hC, fun u v N hu huv hv => ?_⟩
  let u₀ := (2 + (N : ℝ)) / 3
  let v₀ := (1 + 2 * (N : ℝ)) / 3
  let a (t : ℝ) := (1 - t) * u + t * u₀
  let b (t : ℝ) := (1 - t) * v + t * v₀
  let F (t : ℝ) := |(∑ n ∈ Finset.Icc 1 N, S (a t) n * S (b t) n) - N * Real.log (a t)|
  have ha : a 0 = u := by simp [a]
  have hb : b 0 = v := by simp [b]
  have hS (w : ℝ) (hw : 0 < w) (n : ℕ) : ContinuousAt (fun z => S z n) w := by
    unfold ContinuousAt S
    apply tendsto_finsetSum
    intro d hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hlog := (continuousAt_id.div_const (d : ℝ)).log (div_ne_zero hw.ne' hd'.ne')
    exact (continuousAt_const.mul (hlog.max continuousAt_const)).tendsto
  have hac : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have hbc : ContinuousAt b 0 := by dsimp [b]; fun_prop
  have hF : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.abs
    apply ContinuousAt.sub
    · unfold ContinuousAt
      apply tendsto_finsetSum
      intro n _
      exact (((hS (a 0) (by rw [ha]; linarith) n).comp hac).mul
        ((hS (b 0) (by rw [hb]; linarith) n).comp hbc)).tendsto
    · exact continuousAt_const.mul (hac.log (by rw [ha]; linarith))
  have hFbound : F 0 ≤ C * N := by
    apply le_of_tendsto (x := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (hx := nhdsWithin_Ioi_neBot le_rfl) (hF.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    change 0 < t at ht
    change t < 1 at ht1
    apply hopen (a t) (b t) N
    · have hu₀ : 1 < u₀ := by dsimp [u₀]; linarith
      dsimp [a]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hu.le), mul_pos ht (sub_pos.mpr hu₀)]
    · have huv₀ : u₀ < v₀ := by dsimp [u₀, v₀]; linarith
      dsimp [a, b]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr huv), mul_pos ht (sub_pos.mpr huv₀)]
    · have hv₀ : v₀ < N := by dsimp [v₀]; linarith
      dsimp [b]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hv), mul_pos ht (sub_pos.mpr hv₀)]
  simpa only [F, ha, hb] using hFbound

end

end LeanLab.LPZ2007
