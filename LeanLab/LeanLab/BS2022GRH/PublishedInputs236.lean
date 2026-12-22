/- AI wrote the Lean code for CODEX task236.
Published input for the Theorem 7 slice sieve. Goldbach is open. -/
import LeanLab.BS2022GRH.DecompC169a

namespace LeanLab.BS2022GRH.PublishedInputs236
open Real Finset ChenThresholdGRH DecompC169a

private lemma twin_log_lower_q7m4 (n : ℕ) (hn : 2 < n) :
    -(2 * (1 / ((n : ℝ) - 1) ^ 2)) ≤ LeanLab.ChenExplicit.aT n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
  have hx4 : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  unfold LeanLab.ChenExplicit.aT
  split_ifs with hp
  · have hg : 0 < LeanLab.ChenExplicit.gT n := LeanLab.ChenExplicit.gT_pos hn
    have h := one_sub_inv_le_log_of_pos hg
    have hi : (LeanLab.ChenExplicit.gT n)⁻¹ ≤ 1 + 2 * (1 / ((n : ℝ) - 1) ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ hg]
      unfold LeanLab.ChenExplicit.gT
      nlinarith
    linarith
  · linarith

private lemma reciprocal_square_tail_q7m4 (k : ℕ) (hk : 2 < k) :
    (∑' n : ℕ, 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) ≤ 1 / ((k : ℝ) - 2) := by
  have hkR : (2 : ℝ) < k := by exact_mod_cast hk
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro B
  have hb : (∑ n ∈ range B, 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) ≤
      1 / ((k : ℝ) - 2) - 1 / ((B : ℝ) + k - 2) := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [sum_range_succ]
      push_cast at *
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have he : 1 / ((B : ℝ) + k - 1) ^ 2 ≤
          1 / ((B : ℝ) + k - 2) - 1 / ((B : ℝ) + 1 + k - 2) := by
        rw [div_sub_div _ _ (by linarith) (by linarith)]
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith
  have hnon : 0 ≤ 1 / ((B : ℝ) + k - 2) := by
    apply div_nonneg zero_le_one
    have := Nat.cast_nonneg (α := ℝ) B
    linarith
  linarith

private lemma finite_twin_product_le_q7m4 (k : ℕ) (hk : 2 < k) :
    (∏ p ∈ (range k).filter (fun p => p.Prime ∧ 2 < p), LeanLab.ChenExplicit.gT p) ≤
      LeanLab.ChenExplicit.twinC * Real.exp (2 / ((k : ℝ) - 2)) := by
  have hs : Summable (fun n : ℕ => 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) :=
    (summable_nat_add_iff k).mpr LeanLab.ChenExplicit.summable_inv_sub_one_sq
  have ht : -(2 / ((k : ℝ) - 2)) ≤ ∑' n : ℕ, LeanLab.ChenExplicit.aT (n + k) := by
    have h := (hs.mul_left (-2)).tsum_le_tsum
      (fun n => by simpa only [neg_mul] using twin_log_lower_q7m4 (n + k) (by omega))
      ((summable_nat_add_iff k).mpr LeanLab.ChenExplicit.summable_aT)
    rw [hs.tsum_mul_left] at h
    have hb := reciprocal_square_tail_q7m4 k hk
    calc
      -(2 / ((k : ℝ) - 2)) = -2 * (1 / ((k : ℝ) - 2)) := by ring
      _ ≤ -2 * (∑' n : ℕ, 1 / (((n + k : ℕ) : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonpos_left hb (by norm_num)
      _ ≤ _ := h
  have he := Real.exp_le_exp.mpr ht
  have hhead : Real.exp (∑ n ∈ range k, LeanLab.ChenExplicit.aT n) =
      ∏ p ∈ (range k).filter (fun p => p.Prime ∧ 2 < p), LeanLab.ChenExplicit.gT p := by
    unfold LeanLab.ChenExplicit.aT
    rw [← sum_filter, Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    exact Real.exp_log (LeanLab.ChenExplicit.gT_pos (mem_filter.mp hp).2.2)
  rw [LeanLab.ChenExplicit.twinC_eq_exp, ← LeanLab.ChenExplicit.summable_aT.sum_add_tsum_nat_add k,
    Real.exp_add, hhead]
  have hp : 0 ≤ ∏ p ∈ (range k).filter (fun p => p.Prime ∧ 2 < p), LeanLab.ChenExplicit.gT p :=
    prod_nonneg (fun p hp => (LeanLab.ChenExplicit.gT_pos (mem_filter.mp hp).2.2).le)
  have hm := mul_le_mul_of_nonneg_left he hp
  have hm' := mul_le_mul_of_nonneg_right hm (exp_pos (2 / ((k : ℝ) - 2))).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm'
  exact hm'

private lemma finite_twin_product_linear_q7m4 (x : ℝ) (hx : 16 ≤ x) :
    (∏ p ∈ (range ⌈x⌉₊).filter (fun p => p.Prime ∧ 2 < p), LeanLab.ChenExplicit.gT p) ≤
      LeanLab.ChenExplicit.twinC * (1 + 8 / x) := by
  have hk := Nat.le_ceil x
  have hk2 : 2 < ⌈x⌉₊ := by
    have : (2 : ℝ) < ⌈x⌉₊ := by linarith
    exact_mod_cast this
  have he : 2 / ((⌈x⌉₊ : ℝ) - 2) ≤ 4 / x := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h4 : (4 : ℝ) / x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hb := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 4 / x by positivity) h4
  have hb' : 1 / (1 - 4 / x) ≤ 1 + 8 / x := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - 4 / x)).mpr
    apply (mul_le_mul_iff_left₀ (show 0 < x ^ 2 by positivity)).mp
    field_simp
    nlinarith
  exact (finite_twin_product_le_q7m4 _ hk2).trans
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he).trans (hb.trans hb'))
      LeanLab.ChenExplicit.twinC_pos.le)

set_option maxHeartbeats 800000 in
private lemma mertens_correction_tail_q7m4 (x : ℝ) (hx : 16 ≤ x) :
    (∑' k : ℕ, - (if (k + ⌈x⌉₊).Prime then
        Real.log (1 - 1 / (((k + ⌈x⌉₊ : ℕ) : ℝ))) +
          1 / (((k + ⌈x⌉₊ : ℕ) : ℝ)) else 0)) ≤ 4 / x := by
  classical
  set M : ℕ := ⌈x⌉₊ with hM
  have hM16 : 16 ≤ M := by
    have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
    have : (16 : ℝ) ≤ (M : ℝ) := hx.trans hxM
    exact_mod_cast this
  have hM2 : 2 < M := by omega
  let c : ℕ → ℝ := fun n => Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)
  let g : ℕ → ℝ := fun n => if n.Prime then c n else 0
  have hc_nonpos : ∀ n : ℕ, n.Prime → c n ≤ 0 := by
    intro n hp
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have hx0 : 0 < 1 - 1 / (n : ℝ) := by
      have : (1 : ℝ) / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos hx0
    have : 1 - 1 / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by ring
    dsimp [c]
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ -g n := by
    intro n
    by_cases hp : n.Prime
    · have h := hc_nonpos n hp
      have hgval : g n = c n := by simp [g, hp]
      rw [hgval]
      linarith
    · have hgval : g n = 0 := by simp [g, hp]
      rw [hgval]
      linarith
  have hbound : ∀ n : ℕ, -g n ≤ 2 / (n : ℝ) ^ 2 := by
    intro n
    by_cases hp : n.Prime
    · have h := hc_nonpos n hp
      have hnorm := DecompC169c.mertens_correction_norm_le n hp
      rw [Real.norm_eq_abs, abs_of_nonpos h] at hnorm
      have hgval : g n = c n := by simp [g, hp]
      rw [hgval]
      exact hnorm
    · have hgval : g n = 0 := by simp [g, hp]
      rw [hgval, neg_zero]
      positivity
  have hs_inv : Summable (fun k : ℕ => 1 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) :=
    (summable_nat_add_iff M).mpr LeanLab.ChenExplicit.summable_inv_sub_one_sq
  have hs2 : Summable (fun k : ℕ => 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) := by
    have h := hs_inv.mul_left (2 : ℝ)
    simpa only [mul_one_div] using h
  have hshift_bound : ∀ k : ℕ, -g (k + M) ≤ 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2) := by
    intro k
    have hkM : (2 : ℝ) ≤ ((k + M : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (k + M : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + M)
      exact this
    have h1 : -g (k + M) ≤ 2 / (((k + M : ℕ) : ℝ) ^ 2) := hbound (k + M)
    have hden : 0 < (((k + M : ℕ) : ℝ) - 1) := by linarith
    have hden2 : 0 < ((k + M : ℕ) : ℝ) := by linarith
    have hle : 2 / (((k + M : ℕ) : ℝ) ^ 2) ≤
        2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hden 2) ?_
      nlinarith
    exact h1.trans hle
  have hsum_neg : Summable (fun k : ℕ => -g (k + M)) :=
    Summable.of_nonneg_of_le (fun k => hnonneg (k + M)) hshift_bound hs2
  have hle_tsum : (∑' k : ℕ, -g (k + M)) ≤
      ∑' k : ℕ, 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2) :=
    Summable.tsum_le_tsum (fun k => hshift_bound k) hsum_neg hs2
  have htsum2 : (∑' k : ℕ, 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) =
      2 * (∑' k : ℕ, 1 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) := by
    have h : (fun k : ℕ => 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) =
        fun k : ℕ => 2 * (1 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) := by
      ext k; rw [mul_one_div]
    rw [h, tsum_mul_left]
  have htail := reciprocal_square_tail_q7m4 M hM2
  have hMbound : 2 / ((M : ℝ) - 2) ≤ 4 / x := by
    have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
    have h1 : x / 2 ≤ (M : ℝ) - 2 := by linarith
    have hpos : (0 : ℝ) < x / 2 := by linarith
    have hhalf : 2 / ((M : ℝ) - 2) ≤ 2 / (x / 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) hpos
      linarith
    have hsimp : 2 / (x / 2) = 4 / x := by field_simp; ring
    linarith
  have hfinal : (∑' k : ℕ, -g (k + M)) ≤ 4 / x := by
    calc
      (∑' k : ℕ, -g (k + M))
          ≤ ∑' k : ℕ, 2 / ((((k + M : ℕ) : ℝ) - 1) ^ 2) := hle_tsum
      _ = 2 * (∑' k : ℕ, 1 / ((((k + M : ℕ) : ℝ) - 1) ^ 2)) := htsum2
      _ ≤ 2 * (1 / ((M : ℝ) - 2)) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = 2 / ((M : ℝ) - 2) := by ring
      _ ≤ 4 / x := hMbound
  have hrewrite : (∑' k : ℕ, -g (k + M)) =
      (∑' k : ℕ, - (if (k + ⌈x⌉₊).Prime then
        Real.log (1 - 1 / (((k + ⌈x⌉₊ : ℕ) : ℝ))) +
          1 / (((k + ⌈x⌉₊ : ℕ) : ℝ)) else 0)) := by
    rw [hM]
  rwa [← hrewrite]

private lemma reciprocal_lower_of_prime_count_q7m4
    (h1 : PaperInputs148.Lemma1J) (hRH : RiemannHypothesis) (x : ℝ) (hx : 2657 ≤ x) :
    Real.log (Real.log x) + DecompC169c.mertensConstant -
        (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) ≤
      PrimeAbel333.reciprocalSum x := by
  have hx2 : 2 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hstep (y : ℝ) (hxy : x ≤ y) :
      (PrimeAbel333.reciprocalSum y - Real.log (Real.log y) -
          Real.log y / (8 * Real.pi * Real.sqrt y)) -
        (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) ≤
      PrimeAbel333.reciprocalSum x - Real.log (Real.log x) := by
    have hy : 2657 ≤ y := hx.trans hxy
    have hy0 : 0 < y := by linarith
    have hid := PrimeAbel333.reciprocal_error_identity x y hx2 hxy
    have hEx : -(Real.log x / (8 * Real.pi * Real.sqrt x)) ≤
        PrimeAbel333.primeError x / x := by
      have hle : -(Real.sqrt x * Real.log x / (8 * Real.pi)) ≤
          PrimeAbel333.primeError x := (abs_le.mp (h1 hRH x hx)).1
      have hd := div_le_div_of_nonneg_right hle hx0.le
      have heq : (-(Real.sqrt x * Real.log x / (8 * Real.pi))) / x =
          -(Real.log x / (8 * Real.pi * Real.sqrt x)) := by
        have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        field_simp
        rw [Real.sq_sqrt hx0.le]
        ring
      rwa [heq] at hd
    have hEy : -(Real.log y / (8 * Real.pi * Real.sqrt y)) ≤
        -(PrimeAbel333.primeError y / y) := by
      have hle : PrimeAbel333.primeError y ≤
          Real.sqrt y * Real.log y / (8 * Real.pi) := (abs_le.mp (h1 hRH y hy)).2
      have hd := div_le_div_of_nonneg_right hle hy0.le
      have hd' : PrimeAbel333.primeError y / y ≤
          Real.log y / (8 * Real.pi * Real.sqrt y) := by
        have heq : (Real.sqrt y * Real.log y / (8 * Real.pi)) / y =
            Real.log y / (8 * Real.pi * Real.sqrt y) := by
          have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
          field_simp
          rw [Real.sq_sqrt hy0.le]
          ring
        rwa [heq] at hd
      linarith
    have hi : IntervalIntegrable (fun t : ℝ => PrimeAbel333.primeError t / t ^ 2)
        MeasureTheory.volume x y := by
      convert (PrimeAbel333.prime_weight_integrable x y (by linarith) hxy).sub
        (PrimeAbel333.li_weight_integrable x y hx2 hxy) using 1
      ext t
      dsimp [PrimeAbel333.primeError]
      ring
    have hj : IntervalIntegrable (fun t : ℝ => (Real.log t / (t * Real.sqrt t)) / (8 * Real.pi))
        MeasureTheory.volume x y := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    have hmono := intervalIntegral.integral_mono_on hxy hi hj (fun t ht => by
      have ht0 : 0 < t := hx0.trans_le ht.1
      have ht2657 : 2657 ≤ t := hx.trans ht.1
      have hle : PrimeAbel333.primeError t ≤
          Real.sqrt t * Real.log t / (8 * Real.pi) := (abs_le.mp (h1 hRH t ht2657)).2
      calc
        PrimeAbel333.primeError t / t ^ 2
            ≤ (Real.sqrt t * Real.log t / (8 * Real.pi)) / t ^ 2 :=
              div_le_div_of_nonneg_right hle (sq_nonneg t)
        _ = (Real.log t / (t * Real.sqrt t)) / (8 * Real.pi) := by
          have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
          field_simp
          rw [Real.sq_sqrt ht0.le]
          <;> ring)
    have hint_upper : (∫ t in x..y, PrimeAbel333.primeError t / t ^ 2) ≤
        (2 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) := by
      rw [intervalIntegral.integral_div,
        PrimeAbel333.kernel_integral x y (by linarith) hxy] at hmono
      have hsplit : (((2 * Real.log x + 4) / Real.sqrt x -
            (2 * Real.log y + 4) / Real.sqrt y) / (8 * Real.pi)) =
          (2 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) -
            (2 * Real.log y + 4) / (8 * Real.pi * Real.sqrt y) := by
        have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
        field_simp
      rw [hsplit] at hmono
      have hlast : 0 ≤ (2 * Real.log y + 4) / (8 * Real.pi * Real.sqrt y) := by
        have : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        positivity
      linarith
    have hsumx : Real.log x / (8 * Real.pi * Real.sqrt x) +
        (2 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) =
        (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) := by ring
    linarith [hid, hEx, hEy, hint_upper, hsumx]
  have hdiv0 : Filter.Tendsto (fun y : ℝ => Real.log y / (8 * Real.pi * Real.sqrt y))
      Filter.atTop (nhds 0) := by
    have hlo : Real.log =o[Filter.atTop] (fun y : ℝ => y ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hdiv : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      (Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy hzero
        exact absurd hzero (Real.rpow_pos_of_pos hy (1 / 2 : ℝ)).ne')).mp hlo
    have hdiv' : Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y)
        Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_eq_rpow] using hdiv
    have hmul := hdiv'.div_const (8 * Real.pi)
    have heq : (fun y : ℝ => (Real.log y / Real.sqrt y) / (8 * Real.pi)) =
        fun y : ℝ => Real.log y / (8 * Real.pi * Real.sqrt y) := by
      funext y
      rw [div_div]
      congr 1
      ring
    simpa [heq] using hmul
  have hlim_tail : Filter.Tendsto (fun y : ℝ =>
      PrimeAbel333.reciprocalSum y - Real.log (Real.log y) -
        Real.log y / (8 * Real.pi * Real.sqrt y)) Filter.atTop
      (nhds DecompC169c.mertensConstant) := by
    have h := DecompC169c.reciprocal_limit.sub hdiv0
    dsimp [PrimeAbel333.reciprocalSum]
    simpa only [sub_zero] using h
  have hconst : DecompC169c.mertensConstant ≤
      PrimeAbel333.reciprocalSum x - Real.log (Real.log x) +
        (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) := by
    apply le_of_tendsto hlim_tail
    filter_upwards [Filter.eventually_ge_atTop x] with y hxy
    have hst := hstep y hxy
    linarith
  linarith

private lemma strict_reciprocal_lower_q7m4
    (h1 : PaperInputs148.Lemma1J) (hRH : RiemannHypothesis) (x : ℝ) (hx : 2657 ≤ x) :
    Real.log (Real.log x) + DecompC169c.mertensConstant -
        (3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) ≤
      ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ) / p := by
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hinc := reciprocal_lower_of_prime_count_q7m4 h1 hRH x hx
  have hgap := (DecompC169c.reciprocal_endpoint_gap x hx2).2
  have hle1 : (1 : ℝ) / x ≤ 1 / (8 * Real.pi * Real.sqrt x) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hsqrt51 : (51 : ℝ) ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hsqrt8pi : 8 * Real.pi ≤ Real.sqrt x := by nlinarith
    rw [div_le_div_iff₀ hx0 (by positivity)]
    have hsq := Real.sq_sqrt hx0.le
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have hE : (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) + 1 / x ≤
      (3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) := by
    have hdenpos : 0 < 8 * Real.pi * Real.sqrt x := by positivity
    have : 1 / x ≤ ((1 : ℝ) / (8 * Real.pi * Real.sqrt x)) := hle1
    have hsplit : (3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) =
        (3 * Real.log x + 4) / (8 * Real.pi * Real.sqrt x) +
          1 / (8 * Real.pi * Real.sqrt x) := by ring
    linarith
  have hstrict_ge : PrimeAbel333.reciprocalSum x - 1 / x ≤
      ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ) / p := by
    change (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - 1 / x ≤
      ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ) / p
    linarith
  change Real.log (Real.log x) + DecompC169c.mertensConstant -
      (3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) ≤
    ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ) / p
  linarith

private lemma log_product_correction_upper_q7m4 (x : ℝ) (hx : 16 ≤ x) :
    Real.log (∏ p ∈ Nat.primesBelow ⌈x⌉₊, (1 - 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesBelow ⌈x⌉₊, (1 : ℝ) / p)
      ≤ DecompC169c.mertensConstant - Real.eulerMascheroniConstant + 4 / x := by
  classical
  set M : ℕ := ⌈x⌉₊ with hM
  have hM16 : 16 ≤ M := by
    have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
    have : (16 : ℝ) ≤ (M : ℝ) := hx.trans hxM
    exact_mod_cast this
  have hM2 : 2 < M := by omega
  let c : ℕ → ℝ := fun n => Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)
  let g : ℕ → ℝ := fun n => if n.Prime then c n else 0
  have hfac_pos : ∀ p ∈ Nat.primesBelow M, 0 < (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hprod_pos : 0 < ∏ p ∈ Nat.primesBelow M, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos (fun p hp => hfac_pos p hp)
  have hlog_prod : Real.log (∏ p ∈ Nat.primesBelow M, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ Nat.primesBelow M, Real.log (1 - 1 / (p : ℝ)) :=
    Real.log_prod (fun p hp => (hfac_pos p hp).ne')
  have hsum_c : (∑ p ∈ Nat.primesBelow M, c p) =
      ∑ n ∈ Finset.range M, g n := by
    rw [Nat.primesBelow, Finset.sum_filter]
  have hc_nonpos : ∀ n : ℕ, n.Prime → c n ≤ 0 := by
    intro n hp
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have hx0 : 0 < 1 - 1 / (n : ℝ) := by
      have : (1 : ℝ) / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos hx0
    have : 1 - 1 / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by ring
    dsimp [c]
    linarith
  have hsum_g : Summable g := by
    have hnonneg : ∀ n : ℕ, 0 ≤ -g n := by
      intro n
      by_cases hp : n.Prime
      · have h := hc_nonpos n hp
        have hgval : g n = c n := by simp [g, hp]
        rw [hgval]
        linarith
      · have hgval : g n = 0 := by simp [g, hp]
        rw [hgval]
        linarith
    have hbound : ∀ n : ℕ, -g n ≤ 2 / (n : ℝ) ^ 2 := by
      intro n
      by_cases hp : n.Prime
      · have h := hc_nonpos n hp
        have hnorm := DecompC169c.mertens_correction_norm_le n hp
        rw [Real.norm_eq_abs, abs_of_nonpos h] at hnorm
        have hgval : g n = c n := by simp [g, hp]
        rw [hgval]
        exact hnorm
      · have hgval : g n = 0 := by simp [g, hp]
        rw [hgval, neg_zero]
        positivity
    have hs : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (2 : ℝ)
      simpa only [mul_one_div] using h
    have hres := (Summable.of_nonneg_of_le hnonneg hbound hs).neg
    simpa [Pi.neg_apply] using hres
  have htsum_eq : (∑' p : {p : ℕ // p.Prime}, c p.1) = ∑' n : ℕ, g n := by
    calc (∑' p : {p : ℕ // p.Prime}, c p.1)
        = ∑' n : ℕ, (setOf Nat.Prime).indicator c n := tsum_subtype (setOf Nat.Prime) c
      _ = ∑' n : ℕ, g n := by
          apply tsum_congr
          intro n
          by_cases hn : n.Prime
          · rw [Set.indicator_of_mem (show n ∈ (setOf Nat.Prime) from hn)]
            simp [g, hn]
          · rw [Set.indicator_of_notMem (show n ∉ (setOf Nat.Prime) from hn)]
            simp [g, hn]
  have hMert_eq : DecompC169c.mertensConstant - Real.eulerMascheroniConstant =
      ∑' p : {p : ℕ // p.Prime}, c p.1 := by
    unfold DecompC169c.mertensConstant
    dsimp [c]
    ring
  have hsplit := hsum_g.sum_add_tsum_nat_add M
  have htail_neg : -(∑' k : ℕ, g (k + M)) ≤ 4 / x := by
    have htail := mertens_correction_tail_q7m4 x hx
    have hrewrite : (∑' k : ℕ, -g (k + M)) =
        (∑' k : ℕ, - (if (k + ⌈x⌉₊).Prime then
          Real.log (1 - 1 / (((k + ⌈x⌉₊ : ℕ) : ℝ))) +
            1 / (((k + ⌈x⌉₊ : ℕ) : ℝ)) else 0)) := by
      rw [hM]
    have := htail
    rw [← hrewrite] at this
    rw [tsum_neg] at this
    exact this
  have hlog_sum : Real.log (∏ p ∈ Nat.primesBelow M, (1 - 1 / (p : ℝ))) +
      (∑ p ∈ Nat.primesBelow M, (1 : ℝ) / p) =
      ∑ p ∈ Nat.primesBelow M, c p := by
    rw [hlog_prod, ← Finset.sum_add_distrib]
  have hs_eq : (∑ p ∈ Nat.primesBelow M, c p) + (∑' k : ℕ, g (k + M)) =
      (∑' p : {p : ℕ // p.Prime}, c p.1) := by
    rw [hsum_c, hsplit, htsum_eq]
  have hcc : (∑ p ∈ Nat.primesBelow M, c p) ≤
      DecompC169c.mertensConstant - Real.eulerMascheroniConstant + 4 / x := by
    linarith [hs_eq, hMert_eq, htail_neg]
  rw [hlog_sum]
  linarith

private lemma ordinary_product_upper_q7m4
    (h1 : PaperInputs148.Lemma1J) (hRH : RiemannHypothesis) (x : ℝ) (hx : 2657 ≤ x) :
    (∏ p ∈ Nat.primesBelow ⌈x⌉₊, (1 - 1 / (p : ℝ))) ≤
      Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
        Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) := by
  have hx16 : 16 ≤ x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1
  have hrec := strict_reciprocal_lower_q7m4 h1 hRH x hx
  have hup := log_product_correction_upper_q7m4 x hx16
  have hfac_pos : ∀ p ∈ Nat.primesBelow ⌈x⌉₊, 0 < (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hprod_pos : 0 < ∏ p ∈ Nat.primesBelow ⌈x⌉₊, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos (fun p hp => hfac_pos p hp)
  have hlog_bound : Real.log (∏ p ∈ Nat.primesBelow ⌈x⌉₊, (1 - 1 / (p : ℝ))) ≤
      -Real.log (Real.log x) - Real.eulerMascheroniConstant +
        ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) := by
    linarith
  rw [← Real.exp_log hprod_pos]
  refine (Real.exp_le_exp.mpr hlog_bound).trans_eq ?_
  have hsplit : -Real.log (Real.log x) - Real.eulerMascheroniConstant +
        ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) =
      (-Real.eulerMascheroniConstant) + (-(Real.log (Real.log x))) +
        ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) := by ring
  rw [hsplit, Real.exp_add, Real.exp_add]
  simp only [Real.exp_neg, Real.exp_log hlogpos]
  field_simp [hlogpos.ne']

private lemma odd_product_upper_q7m4
    (h1 : PaperInputs148.Lemma1J) (hRH : RiemannHypothesis) (x : ℝ) (hx : 2657 ≤ x) :
    (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) ≤
      2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
          (1 + 8 / x)) := by
  have hx16 : 16 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  set S : Finset ℕ := Nat.primesBelow ⌈x⌉₊ with hS
  set Sodd : Finset ℕ := S.filter (fun p => 2 < p) with hSodd
  have h2not : 2 ∉ Sodd := by simp [Sodd]
  have hS_eq : S = insert 2 Sodd := by
    ext p
    simp only [S, Sodd, Nat.primesBelow, mem_insert, mem_filter, mem_range]
    constructor
    · rintro ⟨hpM, hpp⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · right
        have := hpp.two_le
        exact ⟨⟨hpM, hpp⟩, by omega⟩
    · rintro (rfl | ⟨⟨hpM, hpp⟩, hp2⟩)
      · refine ⟨?_, Nat.prime_two⟩
        have hxM : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
        have : (2 : ℝ) < (⌈x⌉₊ : ℝ) := by linarith
        exact_mod_cast this
      · exact ⟨hpM, hpp⟩
  have hSodd_eq_range : Sodd = (range ⌈x⌉₊).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp [Sodd, S, Nat.primesBelow, and_assoc]
  have hdrop := Verify1565.drop_two Sodd h2not
  have hprod_id := Verify1565.prod_identity Sodd
    (fun p hp => (mem_filter.mp hp).2)
  have htwin_range := finite_twin_product_linear_q7m4 x hx16
  have htwin : (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      LeanLab.ChenExplicit.twinC * (1 + 8 / x) := by
    rw [show (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
        ∏ p ∈ Sodd, LeanLab.ChenExplicit.gT p from rfl]
    rw [hSodd_eq_range]
    exact htwin_range
  have hord := ordinary_product_upper_q7m4 h1 hRH x hx
  have hP_le : (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
      Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
        Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) := by
    rw [hS]
    exact hord
  have hP0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have htwin0 : 0 ≤ ∏ p ∈ Sodd, LeanLab.ChenExplicit.gT p := by
    apply prod_nonneg
    intro p hp
    exact (LeanLab.ChenExplicit.gT_pos (mem_filter.mp hp).2).le
  have hA0 : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hlogpos.le) (Real.exp_pos _).le
  have htwin_g : (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏ p ∈ Sodd, LeanLab.ChenExplicit.gT p := rfl
  calc
    (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1)))
        = (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1))) := by rw [hSodd, hS]
    _ = 2 * (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
        rw [hprod_id, hdrop, ← hS_eq]
    _ ≤ 2 * ((Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
          Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x)) *
          (LeanLab.ChenExplicit.twinC * (1 + 8 / x))) := by
        have hprod_le : (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
            (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
            (Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
              Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x)) *
              (LeanLab.ChenExplicit.twinC * (1 + 8 / x)) :=
          (mul_le_mul_of_nonneg_right hP_le htwin0).trans
            (mul_le_mul_of_nonneg_left htwin hA0)
        calc
          2 * (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
              (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2))
              = 2 * ((∏ p ∈ S, (1 - 1 / (p : ℝ))) *
                  (∏ p ∈ Sodd, (1 - 1 / ((p : ℝ) - 1) ^ 2))) := by ring
          _ ≤ 2 * ((Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
                Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x)) *
                (LeanLab.ChenExplicit.twinC * (1 + 8 / x))) :=
              mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    _ = 2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
          (1 + 8 / x)) := by ring

private lemma exp_error_le_q7m4 (x : ℝ) (hxlog : 1066 ≤ Real.log x)
    (hxbig : (1e8 : ℝ) ≤ x) :
    Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
      (1 + 8 / x) ≤ 1 + 0.18 * Real.log x / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hL0 : 0 < Real.log x := by linarith
  set L : ℝ := Real.log x with hL
  set s : ℝ := Real.sqrt x with hsdef
  have hs0 : 0 ≤ s := hs.le
  have hsq : s ^ 2 = x := by rw [hsdef, Real.sq_sqrt hx0.le]
  have hR0 : 0 ≤ L / s := div_nonneg hL0.le hs0
  have hs10k : (10000 : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hx4 : (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have hbase : (100 : ℝ) ^ (4 : ℕ) ≤ x := by norm_num; linarith
    have hleft : ((100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 100 := by
      rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (100 : ℝ) ^ (4 : ℕ)) hbase
      (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    rw [hleft] at hle
    exact hle
  have hlog_le : L ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hL]
    have heq : x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * x ^ (1 / 4 : ℝ) := by ring
    rw [heq] at h
    exact h
  have hR_le : L / s ≤ 0.04 := by
    have hs_eq : s = x ^ (1 / 2 : ℝ) := by rw [hsdef, Real.sqrt_eq_rpow]
    rw [hs_eq]
    have hx12 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have h1 : L / x ^ (1 / 2 : ℝ) ≤ (4 * x ^ (1 / 4 : ℝ)) / x ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hx12.le
    have hpow : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hx14 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have h2 : (4 * x ^ (1 / 4 : ℝ)) / x ^ (1 / 2 : ℝ) = 4 / x ^ (1 / 4 : ℝ) := by
      rw [hpow]
      field_simp
    have h3 : 4 / x ^ (1 / 4 : ℝ) ≤ 0.04 := by
      rw [div_le_iff₀ hx14]
      nlinarith
    exact h1.trans (h2.trans_le h3)
  have hpart1 : (3 * L + 5) / (8 * Real.pi * s) ≤ 0.13 * (L / s) := by
    have hB : 0 < 8 * Real.pi * s := by positivity
    have hle : (3 * L + 5) / (8 * Real.pi * s) ≤ (0.13 * L) / s := by
      rw [div_le_div_iff₀ hB hs]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hcore : 3 * L + 5 ≤ (0.13 * L) * (8 * Real.pi) := by nlinarith
      have := mul_le_mul_of_nonneg_right hcore hs0
      nlinarith
    calc
      (3 * L + 5) / (8 * Real.pi * s) ≤ (0.13 * L) / s := hle
      _ = 0.13 * (L / s) := by ring
  have hpart2 : 4 / x ≤ 0.01 * (L / s) := by
    have hle : 4 / x ≤ (0.01 * L) / s := by
      rw [div_le_div_iff₀ hx0 hs]
      have hxeq : x = s ^ 2 := hsq.symm
      have hmul : (0.01 * 1066 : ℝ) * 10000 ≤ (0.01 * L) * s := by
        apply mul_le_mul
        · nlinarith
        · exact hs10k
        · norm_num
        · nlinarith
      nlinarith
    calc
      4 / x ≤ (0.01 * L) / s := hle
      _ = 0.01 * (L / s) := by ring
  have hT_le : (3 * L + 5) / (8 * Real.pi * s) + 4 / x ≤ 0.14 * (L / s) := by
    linarith
  have hT_nonneg : 0 ≤ (3 * L + 5) / (8 * Real.pi * s) + 4 / x := by
    apply add_nonneg
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_nonneg (by norm_num) hx0.le
  set T : ℝ := (3 * L + 5) / (8 * Real.pi * s) + 4 / x with hT
  have hT_half : T ≤ 1 / 2 := by
    have : 0.14 * (L / s) ≤ 0.14 * 0.04 := by nlinarith
    linarith
  have hT_one : T < 1 := by linarith
  have hexp0 : Real.exp T ≤ 1 / (1 - T) :=
    Real.exp_bound_div_one_sub_of_interval hT_nonneg hT_one
  have hT_0056 : T ≤ 0.0056 := by
    have : 0.14 * (L / s) ≤ 0.14 * 0.04 := by nlinarith
    linarith
  have hexp_le : Real.exp T ≤ 1 + 0.15 * (L / s) := by
    refine hexp0.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - T)]
    nlinarith [hT_le, hR0, hR_le, hT_nonneg, hT_0056]
  have h8x : 8 / x ≤ 0.01 * (L / s) := by
    have hle : 8 / x ≤ (0.01 * L) / s := by
      rw [div_le_div_iff₀ hx0 hs]
      have hxeq : x = s ^ 2 := hsq.symm
      have hmul : (1 : ℝ) * 800 ≤ L * s := by
        have hL : (800 : ℝ) ≤ L := by linarith
        nlinarith
      nlinarith
    calc
      8 / x ≤ (0.01 * L) / s := hle
      _ = 0.01 * (L / s) := by ring
  have hmult := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ 1 + 8 / x)
  have hcross : (0.15 * (L / s)) * (8 / x) ≤ 0.01 * (L / s) := by
    have hcoef : 0.15 * (L / s) ≤ 1 := by nlinarith
    have hle := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ 8 / x)
    linarith
  have hfinal : (1 + 0.15 * (L / s)) * (1 + 8 / x) ≤ 1 + 0.18 * (L / s) := by
    nlinarith
  calc
    Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
        (1 + 8 / x)
        = Real.exp T * (1 + 8 / x) := by rw [hT, hL, hsdef]
    _ ≤ (1 + 0.15 * (L / s)) * (1 + 8 / x) := hmult
    _ ≤ 1 + 0.18 * (L / s) := hfinal
    _ = 1 + 0.18 * Real.log x / Real.sqrt x := by rw [hL, hsdef]; ring

/-- LEAF. The upper product estimate in journal Lemma 10, p. 1227,
applied at y in the proof of display 29, p. 1236.
CITED from Nathanson Theorem 10.3 and Schoenfeld Corollary 3.
UNfull uses the lab normalization, which makes this upper bound weaker. -/
theorem density_y_upper (n : ℕ) (hG : GRH) (hn : exp (exp 10) ≤ (n : ℝ)) (hev : Even n) :
    (∏ p ∈ primesBelow n (U7153.yy n), (1 - 1 / ((p : ℝ) - 1))) ≤
      3 * UNfull n / log n * (1 + 0.06 * log n / (n : ℝ) ^ (1 / 6 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := (exp_pos _).trans_le hn
  have hnNat : 0 < n := by exact_mod_cast hn0
  set x : ℝ := U7153.yy n with hx
  have hlarge := DecompC169a.lower_large_level_guard n hn
  have hn1strict : (1 : ℝ) < n := by
    have h := add_one_le_exp (exp 10)
    have hp := exp_pos (10 : ℝ)
    linarith
  have hn1 : (1 : ℝ) ≤ n := hn1strict.le
  have hzy : U7153.zz n ≤ x := by
    rw [hx, U7153.zz, U7153.yy]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hx_gt : exp 2753 < x := hlarge.2.trans_le hzy
  have hx2657 : (2657 : ℝ) ≤ x := by
    have he : (2657 : ℝ) ≤ exp 2753 := by
      have := add_one_le_exp (2753 : ℝ)
      linarith
    linarith
  have hx16 : (16 : ℝ) ≤ x := by linarith
  have hx2 : (2 : ℝ) < x := by linarith
  have hx0 : 0 < x := by linarith
  have hxbig : (1e8 : ℝ) ≤ x := by
    have he : (1e8 : ℝ) ≤ exp 2753 := by
      have h := Real.pow_div_factorial_le_exp (2753 : ℝ) (by norm_num) 3
      norm_num [Nat.factorial] at h
      linarith
    linarith
  have hxlog : Real.log x = Real.log (n : ℝ) / 3 := by
    rw [hx, U7153.yy, Real.log_rpow hn0]
    ring
  have hsqrtx : Real.sqrt x = (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hx, U7153.yy, ← Real.rpow_mul hn0.le]
    congr 1
    norm_num
  have hlog_ge : 1066 ≤ Real.log x := by
    have : (3198 : ℝ) < 3 * Real.log x := by
      rw [hxlog]; linarith [hlarge.1]
    linarith
  have hRH : RiemannHypothesis := RH148.rh_of_grh hG
  have h1 : PaperInputs148.Lemma1J := PublishedInputs232.lemma1_schoenfeld
  have hodd := odd_product_upper_q7m4 h1 hRH x hx2657
  have hscalar := exp_error_le_q7m4 x hlog_ge hxbig
  have hUN0 : 0 ≤ LeanLab.BS2022GRH.UN n :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (LeanLab.BS2022GRH.one_le_UN n)
  have hodd0 : 0 ≤ (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
      (1 - 1 / ((p : ℝ) - 1))) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have hd : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hd0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hfact := Density410.full_divisor_correction n hnNat x hx2 hev
  let Lbig : ℝ := ∏ p ∈ n.primeFactors.filter (fun p : ℕ => x ≤ (p : ℝ)),
        (1 - 1 / ((p : ℝ) - 1))
  have hLbig0 : 0 ≤ Lbig := by
    apply Finset.prod_nonneg
    intro p hp
    have hxp : x ≤ (p : ℝ) := (mem_filter.mp hp).2
    have hd0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    have hd1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hLbig1 : Lbig ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have hxp : x ≤ (p : ℝ) := (mem_filter.mp hp).2
      have hd0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      have hd1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · intro p hp
      have hxp : x ≤ (p : ℝ) := (mem_filter.mp hp).2
      have hd0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      have hd1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  have hV_le : (∏ p ∈ primesBelow n x, (1 - 1 / ((p : ℝ) - 1))) ≤
      (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * LeanLab.BS2022GRH.UN n := by
    rw [← hfact]
    calc
      (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
          (1 - 1 / ((p : ℝ) - 1))) * LeanLab.BS2022GRH.UN n * Lbig
          ≤ (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
              (1 - 1 / ((p : ℝ) - 1))) * LeanLab.BS2022GRH.UN n * 1 := by
            apply mul_le_mul_of_nonneg_left hLbig1
            exact mul_nonneg hodd0 hUN0
      _ = _ := by ring
  have hstep1 : (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * LeanLab.BS2022GRH.UN n ≤
      (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
          (1 + 8 / x))) * LeanLab.BS2022GRH.UN n :=
    mul_le_mul_of_nonneg_right hodd hUN0
  have hA0 : 0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
      Real.log x := by
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have ht : 0 ≤ LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos.le
    have he := (Real.exp_pos (-Real.eulerMascheroniConstant)).le
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he) ht) hLpos.le
  have hstep2 : (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
          (1 + 8 / x))) * LeanLab.BS2022GRH.UN n ≤
      (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (1 + 0.18 * Real.log x / Real.sqrt x)) * LeanLab.BS2022GRH.UN n := by
    apply mul_le_mul_of_nonneg_right _ hUN0
    apply mul_le_mul_of_nonneg_left hscalar hA0
  have htgt : (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (1 + 0.18 * Real.log x / Real.sqrt x)) * LeanLab.BS2022GRH.UN n =
      3 * LeanLab.BS2022GRH.UNfull n / Real.log (n : ℝ) *
        (1 + 0.06 * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hln : Real.log (n : ℝ) ≠ 0 := by
      apply (Real.log_pos hn1strict).ne'
    have hfac : 0.18 * Real.log x / Real.sqrt x =
        0.06 * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [hxlog, hsqrtx]
      ring
    have hcoef : (2 * Real.exp (-Real.eulerMascheroniConstant) *
          LeanLab.ChenExplicit.twinC / Real.log x) * LeanLab.BS2022GRH.UN n =
        3 * LeanLab.BS2022GRH.UNfull n / Real.log (n : ℝ) := by
      rw [hxlog, LeanLab.BS2022GRH.UNfull_eq]
      field_simp [hln]
    calc
      (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
            Real.log x *
          (1 + 0.18 * Real.log x / Real.sqrt x)) * LeanLab.BS2022GRH.UN n
          = ((2 * Real.exp (-Real.eulerMascheroniConstant) *
              LeanLab.ChenExplicit.twinC / Real.log x) * LeanLab.BS2022GRH.UN n) *
            (1 + 0.18 * Real.log x / Real.sqrt x) := by ring
      _ = (3 * LeanLab.BS2022GRH.UNfull n / Real.log (n : ℝ)) *
            (1 + 0.06 * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [hcoef, hfac]
  calc
    (∏ p ∈ primesBelow n (U7153.yy n), (1 - 1 / ((p : ℝ) - 1)))
        = (∏ p ∈ primesBelow n x, (1 - 1 / ((p : ℝ) - 1))) := by rw [← hx]
    _ ≤ (∏ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p => 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * LeanLab.BS2022GRH.UN n := hV_le
    _ ≤ (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (Real.exp ((3 * Real.log x + 5) / (8 * Real.pi * Real.sqrt x) + 4 / x) *
          (1 + 8 / x))) * LeanLab.BS2022GRH.UN n := hstep1
    _ ≤ (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
          Real.log x *
        (1 + 0.18 * Real.log x / Real.sqrt x)) * LeanLab.BS2022GRH.UN n := hstep2
    _ = 3 * UNfull n / log n * (1 + 0.06 * log n / (n : ℝ) ^ (1 / 6 : ℝ)) := htgt

end LeanLab.BS2022GRH.PublishedInputs236
#print axioms LeanLab.BS2022GRH.PublishedInputs236.density_y_upper
