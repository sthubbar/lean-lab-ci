/-
Split306TwoParamC: the LEAF leaf306_stieltjes_tp of Split306TwoParamA.lean split along the cases
of the proof of BJS Lemma 11, pages 11 to 13, ROUTE BURST S4 burst-20261208, units S4-01 and S4-02.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf; Lemma 2.7 of the
journal version, papers/P0009-journal.pdf, pages 2508 to 2511; Nathanson Theorem 9.5.
For s at least 3 the paper proves display 34, the Stieltjes bound
  T_n(D, z) / V(z) < (K - 1)(f_(n-1) + h_(n-1))(s - 1) + (K / s) times the integral over t > s
  of (f_(n-1) + h_(n-1))(t - 1),
and then displays 35 to 38, which bound that right side by f_n(s) + h_n(s). Here display 34 is
stated for the sum over primes that the recursion of Split306TwoParamA.lean produces, as the
LEAF leaf306_stieltjes_large_tp, and displays 35 to 38 are the LEAF leaf306_stieltjes_large_arith_tp,
which contains no prime and no sieve. The cases 1 ≤ s < 3 of page 12, with V(D^(1/3)) for
odd n and the intervals s0 for even n, are the LEAF leaf306_stieltjes_small_tp.
leaf306_stieltjes_tp_of_split is the exact statement of leaf306_stieltjes_tp, PROVED from the three.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamA

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-! ### BJS Lemma 9, displays 22 and 23 -/

/-- BJS Lemma 9, display 22, second line: `h(s - 1) <= gamma_3 h(s)` for `s >= 3`, with
`gamma_3 = 4 e / 3`. The boundary `s = 3` is separate because `h` is a three-branch `if`. -/
theorem hSieve_sub_one_le_gamma3_tp306 (s : ℝ) (hs : 3 ≤ s) :
    LeanLab.ChenExplicit.hSieve (s - 1) ≤ 4 * exp 1 / 3 * LeanLab.ChenExplicit.hSieve s := by
  rcases eq_or_lt_of_le hs with rfl | h3
  · have h1 : LeanLab.ChenExplicit.hSieve (3 - 1 : ℝ) = exp (-2) := by
      unfold LeanLab.ChenExplicit.hSieve; norm_num
    have h2 : LeanLab.ChenExplicit.hSieve (3:ℝ) = exp (-3) := by
      unfold LeanLab.ChenExplicit.hSieve; norm_num
    rw [h1, h2]
    have h3' : exp (-3) * exp 1 = exp (-2) := by rw [← exp_add]; norm_num
    rw [show (4:ℝ) * exp 1 / 3 * exp (-3) = 4 / 3 * (exp (-3) * exp 1) by ring, h3']
    nlinarith [exp_pos (-2)]
  · have hspos : 0 < s := by linarith
    have hhs : LeanLab.ChenExplicit.hSieve s = 3 * s⁻¹ * exp (-s) := by
      unfold LeanLab.ChenExplicit.hSieve
      rw [if_neg (by linarith), if_neg (by linarith)]
    have hes : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
    have hpos : (0:ℝ) < exp 1 * exp (-s) := by positivity
    have hR : 4 * exp 1 / 3 * (3 * s⁻¹ * exp (-s)) = (4 * s⁻¹) * (exp 1 * exp (-s)) := by
      field_simp
      try ring
    rw [hhs, hR]
    by_cases h4 : s ≤ 4
    · have hh1 : LeanLab.ChenExplicit.hSieve (s - 1) = exp (-(s - 1)) := by
        unfold LeanLab.ChenExplicit.hSieve
        rw [if_neg (by linarith), if_pos (by linarith)]
      rw [hh1, hes]
      have h4' : (1:ℝ) ≤ 4 * s⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hspos]; linarith
      calc exp 1 * exp (-s) = 1 * (exp 1 * exp (-s)) := by ring
        _ ≤ (4 * s⁻¹) * (exp 1 * exp (-s)) := mul_le_mul_of_nonneg_right h4' hpos.le
    · push_neg at h4
      have hh1 : LeanLab.ChenExplicit.hSieve (s - 1) = 3 * (s - 1)⁻¹ * exp (-(s - 1)) := by
        unfold LeanLab.ChenExplicit.hSieve
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hh1, hes, show 3 * (s - 1)⁻¹ * (exp 1 * exp (-s))
        = (3 * (s - 1)⁻¹) * (exp 1 * exp (-s)) from by ring]
      have h4' : 3 * (s - 1)⁻¹ ≤ 4 * s⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hspos]; nlinarith
      exact mul_le_mul_of_nonneg_right h4' hpos.le

/-- `exp t <= t + 2` on `[0, 1]`, from Taylor's formula at `t = 0` with four terms. -/
theorem exp_le_add_two_tp306 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : exp t ≤ t + 2 := by
  have hb := Real.exp_bound (x := t) (n := 4) (by rw [abs_of_nonneg ht0]; linarith) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ))
      = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum] at hb
  have hb' : |t| ^ 4 * ((5:ℝ) / (24 * 4)) ≤ 5 / 96 := by
    have h1 : |t| ^ 4 ≤ 1 := by
      rw [abs_of_nonneg ht0]; exact pow_le_one₀ ht0 ht1
    nlinarith [h1]
  have hle : exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6) ≤ 5 / 96 := by
    have h2 := abs_le.mp hb |>.2
    nlinarith [h2, hb']
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith [ht0]
  linarith [hle, ht2, ht3]

/-- BJS Lemma 9, display 23: `(3 / s) h(2) <= 3 h(s)` for `1 <= s <= 3`, stated as
`h(2) <= s h(s)`. -/
theorem hSieve_two_le_mul_tp306 (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    LeanLab.ChenExplicit.hSieve 2 ≤ s * LeanLab.ChenExplicit.hSieve s := by
  have hspos : 0 < s := by linarith
  have h2 : LeanLab.ChenExplicit.hSieve 2 = exp (-2) := by
    unfold LeanLab.ChenExplicit.hSieve; norm_num
  rw [h2]
  by_cases h2' : s ≤ 2
  · have hs : LeanLab.ChenExplicit.hSieve s = exp (-2) := by
      unfold LeanLab.ChenExplicit.hSieve; rw [if_pos h2']
    rw [hs]
    nlinarith [exp_pos (-2)]
  · push_neg at h2'
    have hs : LeanLab.ChenExplicit.hSieve s = exp (-s) := by
      unfold LeanLab.ChenExplicit.hSieve; rw [if_neg (by linarith), if_pos hs3]
    rw [hs]
    have hes : exp (-2) = exp (s - 2) * exp (-s) := by rw [← exp_add]; ring_nf
    rw [hes]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h := exp_le_add_two_tp306 (t := s - 2) (by linarith) (by linarith)
    linarith

/-- `h` of display 7 is antitone on `(0, ∞)`, as the minimum of the three antitone functions
`e ^ -2`, `e ^ -t`, `3 t⁻¹ e ^ -t`. -/
theorem hSieve_antitone_tp306 {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    LeanLab.ChenExplicit.hSieve s' ≤ LeanLab.ChenExplicit.hSieve s := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss'
  have hmin : ∀ t : ℝ, 0 < t → LeanLab.ChenExplicit.hSieve t =
      min (exp (-2)) (min (exp (-t)) (3 * t⁻¹ * exp (-t))) := by
    intro t ht
    have h3 : (3:ℝ) * t⁻¹ * exp (-t) = 3 * (t⁻¹ * exp (-t)) := by ring
    unfold LeanLab.ChenExplicit.hSieve
    by_cases h2 : t ≤ 2
    · rw [if_pos h2]
      have h1 : exp (-2) ≤ exp (-t) := exp_le_exp_of_le (by linarith)
      have hk : exp (-2) ≤ 3 * t⁻¹ * exp (-t) := by
        have hh : (1:ℝ) ≤ 3 * t⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ ht]; linarith
        calc exp (-2) = 1 * exp (-2) := (one_mul _).symm
          _ ≤ (3 * t⁻¹) * exp (-t) := mul_le_mul hh h1 (exp_pos _).le (by positivity)
          _ = 3 * t⁻¹ * exp (-t) := by ring
      exact (min_eq_left (le_min h1 hk)).symm
    · push_neg at h2
      have h1 : exp (-t) ≤ exp (-2) := exp_le_exp_of_le (by linarith)
      rw [if_neg (by linarith : ¬ (t ≤ 2))]
      by_cases h3' : t ≤ 3
      · rw [if_pos h3']
        have hk : exp (-t) ≤ 3 * t⁻¹ * exp (-t) := by
          have hh : (1:ℝ) ≤ 3 * t⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ ht]; linarith
          calc exp (-t) = 1 * exp (-t) := (one_mul _).symm
            _ ≤ (3 * t⁻¹) * exp (-t) := mul_le_mul_of_nonneg_right hh (exp_pos _).le
            _ = 3 * t⁻¹ * exp (-t) := by ring
        rw [min_eq_left hk]
        exact (min_eq_right h1).symm
      · push_neg at h3'
        rw [if_neg (by linarith)]
        have hk : 3 * t⁻¹ * exp (-t) ≤ exp (-t) := by
          have hh : 3 * t⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one ht]; linarith
          calc 3 * t⁻¹ * exp (-t) = (3 * t⁻¹) * exp (-t) := by ring
            _ ≤ 1 * exp (-t) := mul_le_mul_of_nonneg_right hh (exp_pos _).le
            _ = exp (-t) := one_mul _
        have hk2 : 3 * t⁻¹ * exp (-t) ≤ exp (-2) := by
          have hh : 3 * t⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one ht]; linarith
          have h5 : (3 * t⁻¹) * exp (-t) ≤ 1 * exp (-t) :=
            mul_le_mul_of_nonneg_right hh (exp_pos _).le
          have ht2 : exp (-t) ≤ exp (-2) := exp_le_exp_of_le (by linarith)
          linarith
        rw [min_eq_right hk]
        exact (min_eq_right hk2).symm
  rw [hmin s hs, hmin s' hs']
  refine min_le_min le_rfl (min_le_min ?_ ?_)
  · exact exp_le_exp_of_le (by linarith)
  · have hinv : s'⁻¹ ≤ s⁻¹ := inv_anti₀ hs hss'
    have hexp : exp (-s') ≤ exp (-s) := exp_le_exp_of_le (by linarith)
    calc 3 * s'⁻¹ * exp (-s') = 3 * (s'⁻¹ * exp (-s')) := by ring
      _ ≤ 3 * (s⁻¹ * exp (-s)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hinv hexp (exp_pos _).le (inv_nonneg.mpr hs.le)
      _ = 3 * s⁻¹ * exp (-s) := by ring

/-! ### BJS Lemma 10, display 25 with `s0 = 3`

The tree has `s0 = 2` (`leaf306_lemma10_25`, `kappa = 0.9607`) and `kappa tilde`
(`leaf306_lemma10_26`). The `s >= 3` case of Lemma 11 needs `s0 = 3`: `gamma_3 = 4 e / 3` is
forced there for the `h(s - 1)` term and display 31 pairs it with `kappa_3 = 0.8349`, so the
weaker `0.9607` does not close the induction step. -/

/-- `h(x) <= exp (-x)` for `x > 2`: on `(2, 3]` this is equality, and beyond `3` the factor
`3 x⁻¹` is at most `1`. -/
theorem hSieve_le_exp_tp306 (x : ℝ) (hx : 2 < x) :
    LeanLab.ChenExplicit.hSieve x ≤ exp (-x) := by
  unfold LeanLab.ChenExplicit.hSieve
  rw [if_neg (not_le.mpr hx)]
  by_cases h3 : x ≤ 3
  · rw [if_pos h3]
  · push_neg at h3
    rw [if_neg (by linarith)]
    have hle : (3:ℝ) * x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    calc 3 * x⁻¹ * exp (-x) = (3 * x⁻¹) * exp (-x) := by ring
      _ ≤ 1 * exp (-x) := mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ = exp (-x) := one_mul _

/-- `h(x) <= (3 / s) exp (-x)` for `x >= s >= 3`. At `x = s = 3` both sides are `exp (-3)`;
beyond that this is the definition of `h` and `x⁻¹ <= s⁻¹`. -/
theorem hSieve_le_three_div_tp306 (x s : ℝ) (hs : 3 ≤ s) (hxs : s ≤ x) :
    LeanLab.ChenExplicit.hSieve x ≤ 3 / s * exp (-x) := by
  by_cases h3 : x ≤ 3
  · -- then `s = x = 3`
    have hx3 : x = 3 := le_antisymm h3 (by linarith)
    have hs3 : s = 3 := le_antisymm (by linarith) hs
    subst hx3; subst hs3
    unfold LeanLab.ChenExplicit.hSieve
    norm_num
  · push_neg at h3
    have hs0 : 0 < s := by linarith
    unfold LeanLab.ChenExplicit.hSieve
    rw [if_neg (by linarith : ¬ x ≤ 2), if_neg (by linarith : ¬ x ≤ 3)]
    have hle : (3:ℝ) * x⁻¹ ≤ 3 / s := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hs0 hxs) (by norm_num)
    calc 3 * x⁻¹ * exp (-x) = (3 * x⁻¹) * exp (-x) := by ring
      _ ≤ (3 / s) * exp (-x) := mul_le_mul_of_nonneg_right hle (exp_pos _).le

/-- `t ↦ exp (-(t - 1))` is integrable on `t > a`. -/
theorem integrableOn_exp_sub_one_tp306 (a : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(t - 1))) (Set.Ioi a) := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -exp (-(t - 1))) (exp (-(x - 1))) x := by
    intro x _
    have := (((hasDerivAt_id x).sub_const 1).neg).exp.neg
    convert this using 1
    · funext t; simp
    · simp
  have hlim : Filter.Tendsto (fun t : ℝ => -exp (-(t - 1))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => exp (-(t - 1))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (by simpa [sub_eq_add_neg] using
          Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) Filter.tendsto_id)
    simpa using h0.neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => (exp_pos _).le) hlim

/-- `int over t > a of exp (-(t - 1)) = exp (-(a - 1))`. -/
theorem integral_Ioi_exp_sub_one_tp306 (a : ℝ) :
    ∫ t in Set.Ioi a, exp (-(t - 1)) = exp (-(a - 1)) := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -exp (-(t - 1))) (exp (-(x - 1))) x := by
    intro x _
    have := (((hasDerivAt_id x).sub_const 1).neg).exp.neg
    convert this using 1
    · funext t; simp
    · simp
  have hlim : Filter.Tendsto (fun t : ℝ => -exp (-(t - 1))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => exp (-(t - 1))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (by simpa [sub_eq_add_neg] using
          Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) Filter.tendsto_id)
    simpa using h0.neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ => (exp_pos _).le) hlim]
  ring

/-- `int from a to b of exp (-(t - 1)) = exp (-(a - 1)) - exp (-(b - 1))` for `a <= b`. -/
theorem integral_Ioc_exp_sub_one_tp306 (a b : ℝ) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, exp (-(t - 1)) = exp (-(a - 1)) - exp (-(b - 1)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -exp (-(t - 1))) (exp (-(x - 1))) x := by
    intro x _
    have := (((hasDerivAt_id x).sub_const 1).neg).exp.neg
    convert this using 1
    · funext t; simp
    · simp
  have hcont : Continuous fun t : ℝ => exp (-(t - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring



/-! For `3 <= s <= 4` the tail integral splits at `4` into an exact piece and `tail_h26`. -/

theorem bjsH306_le_head_tail_tp306 (s : ℝ) (hs : 3 ≤ s) (h4 : s ≤ 4) :
    bjsH306 s ≤ exp (-(s - 1)) - exp (-3) + 3 * exp (-3) * (1998 / 7623) := by
  obtain ⟨hi4, he4⟩ := tail_h26
  have hi := leaf306_hshift_integrable s (by linarith)
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
      (Set.Ioc s 4) := hi.mono_set Set.Ioc_subset_Ioi_self
  have hval : ∫ t in Set.Ioc s 4, LeanLab.ChenExplicit.hSieve (t - 1)
      = exp (-(s - 1)) - exp (-3) := by
    have hcongr : Set.EqOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
        (fun t : ℝ => exp (-(t - 1))) (Set.Ioc s 4) := by
      intro t ht
      simp only [Set.mem_Ioc] at ht
      show LeanLab.ChenExplicit.hSieve (t - 1) = exp (-(t - 1))
      unfold LeanLab.ChenExplicit.hSieve
      rw [if_neg (by linarith : ¬ (t - 1 ≤ 2)), if_pos (by linarith : t - 1 ≤ 3)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_Ioc_exp_sub_one_tp306 s 4 h4]
    norm_num
  have hsplit : bjsH306 s = (∫ t in Set.Ioc s 4, LeanLab.ChenExplicit.hSieve (t - 1))
      + ∫ t in Set.Ioi (4:ℝ), LeanLab.ChenExplicit.hSieve (t - 1) := by
    unfold bjsH306
    rw [← Set.Ioc_union_Ioi_eq_Ioi h4]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi4
  calc bjsH306 s = (∫ t in Set.Ioc s 4, LeanLab.ChenExplicit.hSieve (t - 1))
        + ∫ t in Set.Ioi (4:ℝ), LeanLab.ChenExplicit.hSieve (t - 1) := hsplit
    _ ≤ (exp (-(s - 1)) - exp (-3)) + 3 * exp (-3) * (1998 / 7623) := add_le_add hval.le he4
    _ = exp (-(s - 1)) - exp (-3) + 3 * exp (-3) * (1998 / 7623) := by ring

/-- The `s >= 3` arithmetic of the head and tail pieces, used at `s = 3` and on `[3, 4]`:
`e - 2.5047 <= 1 - 3 (1998/7623)` plus `e ^ -x <= e ^ -3`. -/
theorem head_tail_le_arith_tp306 (x : ℝ) (hx3 : exp (-x) ≤ exp (-3)) :
    exp (-(x - 1)) - exp (-3) + 3 * exp (-3) * (1998 / 7623) ≤ 2.5047 * exp (-x) := by
  have hes : exp (-(x - 1)) = exp 1 * exp (-x) := by rw [← exp_add]; ring_nf
  have hpos : (0:ℝ) < exp (-x) := exp_pos _
  have hfac : exp 1 * exp (-x) - exp (-3) + 3 * exp (-3) * (1998 / 7623)
      = (exp 1 - 1 + 3 * (1998 / 7623)) * exp (-x)
        + (1 - 3 * (1998 / 7623)) * (exp (-x) - exp (-3)) := by ring
  have h1 : (exp 1 - 1 + 3 * (1998 / 7623)) * exp (-x) ≤ 2.5047 * exp (-x) := by
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    have he : exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
    have hnum : (3:ℝ) * (1998 / 7623) ≤ 0.78631 := by norm_num
    linarith
  have h2 : exp (-x) - exp (-3) ≤ 0 := by linarith
  have h3 : (1 - 3 * (1998 / 7623)) * (exp (-x) - exp (-3)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos ?_ h2
    have hnum : (3:ℝ) * (1998 / 7623) ≤ 1 := by norm_num
    linarith
  rw [hes, hfac]
  linarith [h1, h2, h3]

/-- BJS Lemma 10, display 25 with `s0 = 3`: `H(s) <= 0.8349 s h(s)` for `s >= 3`. At `s = 3`
and on `[3, 4]` from `bjsH306_le_head_tail_tp306`; for `s > 4` split at `s + 1`, where
`h(t - 1) <= e ^ -(t-1)` on `(s, s+1]` and `h(t - 1) <= (3/s) e ^ -(t-1)` beyond, so
`H(s) <= e ^ -s (e - 1 + 3/s) <= 2.5047 e ^ -s`. -/
theorem bjsH306_le_kappa3_tp306 (s : ℝ) (hs : 3 ≤ s) :
    bjsH306 s ≤ 0.8349 * s * LeanLab.ChenExplicit.hSieve s := by
  rcases eq_or_lt_of_le hs with rfl | h3
  · have hhead := bjsH306_le_head_tail_tp306 3 le_rfl (by norm_num)
    have h3h : LeanLab.ChenExplicit.hSieve (3:ℝ) = exp (-3) := by
      unfold LeanLab.ChenExplicit.hSieve; norm_num
    have hgoal3 : (0.8349 : ℝ) * 3 * LeanLab.ChenExplicit.hSieve (3:ℝ) = 2.5047 * exp (-3) := by
      rw [h3h]; norm_num
    rw [hgoal3]
    exact hhead.trans (head_tail_le_arith_tp306 3 le_rfl)
  · have hspos : 0 < s := by linarith
    have hhs : LeanLab.ChenExplicit.hSieve s = 3 * s⁻¹ * exp (-s) := by
      unfold LeanLab.ChenExplicit.hSieve
      rw [if_neg (by linarith : ¬ s ≤ 2), if_neg (by linarith : ¬ s ≤ 3)]
    have hgoal : (0.8349 : ℝ) * s * LeanLab.ChenExplicit.hSieve s = 2.5047 * exp (-s) := by
      rw [hhs]; field_simp; ring
    rw [hgoal]
    by_cases h4 : s ≤ 4
    · exact (bjsH306_le_head_tail_tp306 s (by linarith) h4).trans
        (head_tail_le_arith_tp306 s (exp_le_exp_of_le (by linarith : -s ≤ -3)))
    · push_neg at h4
      have hi := leaf306_hshift_integrable s (by linarith)
      have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
          (Set.Ioc s (s + 1)) := hi.mono_set Set.Ioc_subset_Ioi_self
      have hi2 : MeasureTheory.IntegrableOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
          (Set.Ioi (s + 1)) := hi.mono_set (Set.Ioi_subset_Ioi (by linarith))
      have hstep : (s + 1 : ℝ) - 1 = s := by ring
      have hsplit : bjsH306 s = (∫ t in Set.Ioc s (s + 1), LeanLab.ChenExplicit.hSieve (t - 1))
          + ∫ t in Set.Ioi (s + 1), LeanLab.ChenExplicit.hSieve (t - 1) := by
        unfold bjsH306
        rw [← Set.Ioc_union_Ioi_eq_Ioi (show s ≤ s + 1 by linarith)]
        exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2
      have hp1 : ∫ t in Set.Ioc s (s + 1), LeanLab.ChenExplicit.hSieve (t - 1)
          ≤ exp (-(s - 1)) - exp (-s) := by
        have hmono : ∫ t in Set.Ioc s (s + 1), LeanLab.ChenExplicit.hSieve (t - 1)
            ≤ ∫ t in Set.Ioc s (s + 1), exp (-(t - 1)) := by
          refine MeasureTheory.setIntegral_mono_on hi1
            ((integrableOn_exp_sub_one_tp306 s).mono_set Set.Ioc_subset_Ioi_self)
            measurableSet_Ioc (fun t ht => ?_)
          simp only [Set.mem_Ioc] at ht
          exact hSieve_le_exp_tp306 (t - 1) (by linarith [ht.1])
        refine hmono.trans (le_of_eq ?_)
        rw [integral_Ioc_exp_sub_one_tp306 s (s + 1) (by linarith), hstep]
      have hp2 : ∫ t in Set.Ioi (s + 1), LeanLab.ChenExplicit.hSieve (t - 1)
          ≤ (3 / s) * exp (-s) := by
        have hmono : ∫ t in Set.Ioi (s + 1), LeanLab.ChenExplicit.hSieve (t - 1)
            ≤ ∫ t in Set.Ioi (s + 1), (3 / s) * exp (-(t - 1)) := by
          refine MeasureTheory.setIntegral_mono_on hi2
            ((integrableOn_exp_sub_one_tp306 (s + 1)).const_mul (3 / s))
            measurableSet_Ioi (fun t ht => ?_)
          simp only [Set.mem_Ioi] at ht
          exact hSieve_le_three_div_tp306 (t - 1) s (by linarith) (by linarith)
        refine hmono.trans (le_of_eq ?_)
        rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_sub_one_tp306 (s + 1), hstep]
      have hbound : exp (-(s - 1)) - exp (-s) + (3 / s) * exp (-s) ≤ 2.5047 * exp (-s) := by
        have hes : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
        rw [hes, show exp 1 * exp (-s) - exp (-s) + 3 / s * exp (-s)
          = (exp 1 - 1 + 3 / s) * exp (-s) from by ring]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have he : exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
        have h34 : (3:ℝ) / s ≤ 3 / 4 := by
          rw [div_le_div_iff₀ hspos (by norm_num)]; linarith
        linarith
      calc bjsH306 s = (∫ t in Set.Ioc s (s + 1), LeanLab.ChenExplicit.hSieve (t - 1))
            + ∫ t in Set.Ioi (s + 1), LeanLab.ChenExplicit.hSieve (t - 1) := hsplit
        _ ≤ (exp (-(s - 1)) - exp (-s)) + (3 / s) * exp (-s) := add_le_add hp1 hp2
        _ ≤ 2.5047 * exp (-s) := hbound


/-! ### Ingredients for displays 35 to 38 in the two parameter form -/

/-- Additivity of the integral for nonnegative integrands in the form the display 34 arithmetic
needs: only the second summand has to be integrable, which `h(t - 1)` supplies. The first summand
`f_(n-1) (t - 1)` is only known to be pointwise bounded, never measurability, so `integral_add`
itself does not apply. -/
theorem integral_add_le_of_nonneg_tp306 {A : Set ℝ} {u v : ℝ → ℝ}
    (hu : 0 ≤ᵐ[MeasureTheory.volume.restrict A] u)
    (hv : 0 ≤ᵐ[MeasureTheory.volume.restrict A] v)
    (hvint : MeasureTheory.IntegrableOn v A) :
    ∫ t in A, (u t + v t) ≤ (∫ t in A, u t) + (∫ t in A, v t) := by
  by_cases h : MeasureTheory.IntegrableOn (fun t => u t + v t) A
  · have hsub := h.sub hvint
    have hEq : ((fun t => u t + v t) - v) = u := by funext t; simp
    have huint : MeasureTheory.IntegrableOn u A := by rwa [hEq] at hsub
    rw [MeasureTheory.integral_add huint hvint]
  · rw [MeasureTheory.integral_undef h]
    exact add_nonneg (MeasureTheory.integral_nonneg_of_ae hu) (MeasureTheory.integral_nonneg_of_ae hv)

/-- BJS display 16 in the two parameter form, including the `s = 3` boundary of display 17:
`f_(m+1)(s) s = int over t > s of f_m(t - 1)` for every `s >= 3`, so that the parity branch of the
recursion does not have to be tracked. -/
theorem bjsF306_mul_succ_tp306 (m : ℕ) (s : ℝ) (hs : 3 ≤ s) :
    bjsF306 (m + 1) s * s = ∫ t in Set.Ioi s, bjsF306 m (t - 1) := by
  have hspos : (0 : ℝ) < s := by linarith
  match m with
  | 0 =>
    have hidx : (0 : ℕ) + 1 = 1 := rfl
    rw [hidx]
    have hz : bjsF306 1 s = 0 := by
      simp only [bjsF306]
      split_ifs with h
      · have hs3 : s = 3 := by linarith
        subst hs3
        norm_num
      · rfl
    rw [hz, zero_mul]
    simp [bjsF306]
  | (k + 1) =>
    have hidx : k + 1 + 1 = k + 2 := rfl
    rw [hidx]
    simp only [bjsF306]
    split_ifs with h
    · have hs3 : s = 3 := le_antisymm h.2 hs
      subst hs3
      rw [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    · rw [div_mul_cancel₀ _ hspos.ne']


/-- The bounds τ_n of BJS display 31 are positive for n at least 1 when ε ≥ 0 and every c_n is
positive: each ξ is a sum of positive terms and τ_n is τ_(n-1) times a maximum containing ξ_3.
Helper for the assembly. -/
theorem tau_pos_tp306 (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    0 < bjsTau306 c ε (n + 1) := by
  induction n with
  | zero => simp [bjsTau306]
  | succ n ih =>
    show 0 < bjsTau306 c ε (n + 2)
    have hxi : ∀ γ κ : ℝ, 0 ≤ γ → 0 < κ →
        0 < bjsXi306 γ κ ε (c (n + 1) ^ n) (c (n + 2) ^ (n + 1)) (bjsTau306 c ε (n + 1)) := by
      intro γ κ hγ hκ
      unfold bjsXi306
      have h1 := hc (n + 1)
      have h2 := hc (n + 2)
      positivity
    simp only [bjsTau306]
    split_ifs with he
    · exact mul_pos ih (lt_max_of_lt_left (lt_max_of_lt_left (lt_max_of_lt_left
        (hxi 1 0.9607 (by norm_num) (by norm_num)))))
    · exact mul_pos ih (lt_max_of_lt_left (hxi (4 * exp 1 / 3) 0.8349 (by positivity) (by norm_num)))

/-- Display 31 in the two parameter form: `tau_n` is at least `tau_(n-1)` times the `xi_3` member
of its maximum, for both parities. -/
theorem bjsTau306_succ_ge_xi3_tp306 (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) (hn : 2 ≤ n) :
    bjsTau306 c ε (n - 1) *
        bjsXi306 (4 * exp 1 / 3) 0.8349 ε (c (n - 1) ^ (n - 2)) (c n ^ (n - 1))
          (bjsTau306 c ε (n - 1)) ≤
      bjsTau306 c ε n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  have ht : 0 ≤ bjsTau306 c ε (m + 1) := (tau_pos_tp306 c hc ε hε m).le
  simp only [bjsTau306]
  split_ifs with he
  · exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) ht
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht
/-- LEAF: BJS display 34, page 11, for s at least 3: Stieltjes bound of Nathanson Theorem 9.5.
With display 29 at every upper end w at most z, the sum over primes p below z of
g(p) V(p) φ(s_p), s_p = log (D / p) / log p, φ = f_(n-1) + B h, is at most
V(z) ((K - 1) φ(s - 1) + (K / s) times the integral of φ(t - 1) over t > s). The sum is Abel
summed against V, using that φ is nonincreasing on [2, ∞) and display 29 at u = p, w = z, then
compared with the integral of (log z / log t) dφ(s_t).
Class HARD: Abel summation and a Riemann-Stieltjes comparison over the primes of P. -/
theorem leaf306_stieltjes_large_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  sorry

/-- LEAF: BJS displays 35 to 38, pages 11 and 12, the case s at least 3: with 1 < K < 1 + ε,
display 18 for f_(n-1) and f_n, Lemma 9 for h(s - 1) ≤ γ_3 h(s) with γ_3 = 4e/3, the identity
display 16 for the integral of f_(n-1)(t - 1), Lemma 10 for the integral of h(t - 1), and
τ_n ≥ τ_(n-1) ξ_3 from display 31, the right side of display 34 is at most
f_n(s) + ε τ_n e ^ 2 h(s). No prime and no sieve occur.
Class MEDIUM: real analysis from Lemmas 9 and 10 and display 18. -/
theorem leaf306_stieltjes_large_arith_tp (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 3 ≤ s) :
    (K - 1) * (bjsF306 (n - 1) (s - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (s - 1)) +
      K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
    bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  set T1 : ℝ := bjsTau306 c ε (n - 1) with hT1
  set Tn : ℝ := bjsTau306 c ε n with hTn
  set cp : ℝ := c (n - 1) ^ (n - 2) with hcp
  set cc : ℝ := c n ^ (n - 1) with hcc
  set C : ℝ := ε * T1 * exp 2 with hC
  set hh0 : ℝ := LeanLab.ChenExplicit.hSieve (s - 1) with hhh0
  set hh1 : ℝ := LeanLab.ChenExplicit.hSieve s with hhh1
  set f0 : ℝ := bjsF306 (n - 1) (s - 1) with hf0
  set f1 : ℝ := bjsF306 n s with hf1
  set u : ℝ := C * hh1 with hu
  have hs0 : (0 : ℝ) < s := by linarith
  have hT1pos : 0 < T1 := by
    rw [hT1]
    have h := tau_pos_tp306 c hc ε hε.le (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  have hT1ne : T1 ≠ 0 := hT1pos.ne'
  have hcp0 : 0 < cp := by rw [hcp]; exact pow_pos (hc (n - 1)) (n - 2)
  have hcc0 : 0 < cc := by rw [hcc]; exact pow_pos (hc n) (n - 1)
  have hC0 : 0 < C := by rw [hC]; positivity
  have hh00 : 0 ≤ hh0 := by rw [hhh0]; exact hSieve_nonneg306 (s - 1) (by linarith)
  have hh10 : 0 ≤ hh1 := by rw [hhh1]; exact hSieve_nonneg306 s (by linarith)
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hC0.le hh10
  have hf0le : f0 ≤ 2 * exp 2 * cp * hh0 := by
    have hpar : (Odd (n - 1) ∧ 1 ≤ s - 1) ∨ (Even (n - 1) ∧ 2 ≤ s - 1) := by
      rcases Nat.even_or_odd (n - 1) with he | ho
      · exact Or.inr ⟨he, by linarith⟩
      · exact Or.inl ⟨ho, by linarith⟩
    have h := h18 (n - 1) (by omega) (s - 1) hpar
    rw [show n - 1 - 1 = n - 2 by omega] at h
    rw [hf0, hcp, hhh0]
    exact h
  have hf1le : f1 ≤ 2 * exp 2 * cc * hh1 := by
    have hpar : (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) := by
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inr ⟨he, by linarith⟩
      · exact Or.inl ⟨ho, by linarith⟩
    have h := h18 n (by omega) s hpar
    rw [hf1, hcc, hhh1]
    exact h
  have hHle : (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1)) ≤ 0.8349 * s * hh1 := by
    rw [hhh1]
    exact bjsH306_le_kappa3_tp306 s hs
  have hL9 : hh0 ≤ 4 * exp 1 / 3 * hh1 := by
    rw [hhh0, hhh1]
    exact hSieve_sub_one_le_gamma3_tp306 s hs
  have hXi : T1 * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1 ≤ Tn := by
    rw [hT1, hTn, hcp, hcc]
    exact bjsTau306_succ_ge_xi3_tp306 c hc ε hε.le n hn
  have hcoef : 2 * (4 * exp 1 / 3) * cp / T1 + ε * (4 * exp 1 / 3) + 2 * cc / T1
      + 0.8349 + ε * 0.8349 = bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1 := by
    unfold bjsXi306
    field_simp
    ring
  have hInt : ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
      C * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
      s * f1 + C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1)) := by
    have hpar : ∀ t : ℝ, s < t → (Odd (n - 1) ∧ 1 ≤ t - 1) ∨ (Even (n - 1) ∧ 2 ≤ t - 1) := by
      intro t ht
      rcases Nat.even_or_odd (n - 1) with he | ho
      · exact Or.inr ⟨he, by linarith⟩
      · exact Or.inl ⟨ho, by linarith⟩
    have hu_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi s)]
        (fun t : ℝ => bjsF306 (n - 1) (t - 1)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact leaf306_fn_nonneg (n - 1) (t - 1) (hpar t ht)
    have hv_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi s)]
        (fun t : ℝ => C * LeanLab.ChenExplicit.hSieve (t - 1)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hC0.le (hSieve_nonneg306 _ (by linarith [Set.mem_Ioi.mp ht]))
    have hvint : MeasureTheory.IntegrableOn
        (fun t : ℝ => C * LeanLab.ChenExplicit.hSieve (t - 1)) (Set.Ioi s) :=
      (leaf306_hshift_integrable s (by linarith)).const_mul C
    have hmain := integral_add_le_of_nonneg_tp306 (A := Set.Ioi s) hu_ae hv_ae hvint
    have hid : (∫ t in Set.Ioi s, bjsF306 (n - 1) (t - 1)) = s * f1 := by
      have h := bjsF306_mul_succ_tp306 (n - 1) s hs
      rw [show n - 1 + 1 = n by omega] at h
      rw [hf1, ← h]
      ring
    rw [hid, MeasureTheory.integral_const_mul] at hmain
    exact hmain
  have hKs : 0 ≤ K / s := by positivity
  have step1 : K / s * (∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
      C * LeanLab.ChenExplicit.hSieve (t - 1))) ≤
      K / s * (s * f1 + C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) :=
    mul_le_mul_of_nonneg_left hInt hKs
  have b1 : (K - 1) * f0 ≤ (2 * (4 * exp 1 / 3) * cp / T1) * u := by
    have h1' : (K - 1) * f0 ≤ (K - 1) * (2 * exp 2 * cp * hh0) :=
      mul_le_mul_of_nonneg_left hf0le (by linarith)
    have h2' : (K - 1) * (2 * exp 2 * cp * hh0) ≤ ε * (2 * exp 2 * cp * hh0) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3' : ε * (2 * exp 2 * cp * hh0) ≤ ε * (2 * exp 2 * cp * (4 * exp 1 / 3 * hh1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      exact mul_le_mul_of_nonneg_left hL9 (by positivity)
    have h4' : ε * (2 * exp 2 * cp * (4 * exp 1 / 3 * hh1)) =
        (2 * (4 * exp 1 / 3) * cp / T1) * u := by
      rw [hu, hC]
      field_simp
    linarith [h1', h2', h3', h4'.le]
  have b2 : (K - 1) * (C * hh0) ≤ (ε * (4 * exp 1 / 3)) * u := by
    have h1' : (K - 1) * (C * hh0) = ((K - 1) * C) * hh0 := by ring
    have h2' : ((K - 1) * C) * hh0 ≤ (ε * C) * hh0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K - 1 ≤ ε) hC0.le) hh00
    have h3' : (ε * C) * hh0 ≤ (ε * C) * (4 * exp 1 / 3 * hh1) :=
      mul_le_mul_of_nonneg_left hL9 (by positivity)
    have h4' : (ε * C) * (4 * exp 1 / 3 * hh1) = (ε * (4 * exp 1 / 3)) * u := by
      rw [hu]
      ring
    linarith [h1'.le, h2', h3', h4'.le]
  have b3 : (K - 1) * f1 ≤ (2 * cc / T1) * u := by
    have h1' : (K - 1) * f1 ≤ (K - 1) * (2 * exp 2 * cc * hh1) :=
      mul_le_mul_of_nonneg_left hf1le (by linarith)
    have h2' : (K - 1) * (2 * exp 2 * cc * hh1) ≤ ε * (2 * exp 2 * cc * hh1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4' : ε * (2 * exp 2 * cc * hh1) = (2 * cc / T1) * u := by
      rw [hu, hC]
      field_simp
    linarith [h1', h2', h4'.le]
  have b4 : K / s * (C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) ≤
      (0.8349 + ε * 0.8349) * u := by
    have h1' : K / s * (C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) ≤
        K / s * (C * (0.8349 * s * hh1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hKs
      exact mul_le_mul_of_nonneg_left hHle hC0.le
    have h2' : K / s * (C * (0.8349 * s * hh1)) = (K * 0.8349) * u := by
      rw [hu]
      field_simp
    have h3' : (K * 0.8349) * u ≤ (0.8349 + ε * 0.8349) * u := by
      refine mul_le_mul_of_nonneg_right ?_ hu0
      nlinarith [hKε]
    linarith [h1', h2'.le, h3']
  have hfin : bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1 * u ≤ ε * Tn * exp 2 * hh1 := by
    have hεh : 0 ≤ ε * exp 2 * hh1 := mul_nonneg (by positivity) hh10
    calc bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1 * u
        = (T1 * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1) * (ε * exp 2 * hh1) := by
          rw [hu, hC]; ring
      _ ≤ Tn * (ε * exp 2 * hh1) := mul_le_mul_of_nonneg_right hXi hεh
      _ = ε * Tn * exp 2 * hh1 := by ring
  have hcomb : (K - 1) * f0 + (K - 1) * (C * hh0) + (f1 + (K - 1) * f1) +
      K / s * (C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) ≤
      f1 + ε * Tn * exp 2 * hh1 := by
    have hs1 : (K - 1) * f0 + (K - 1) * (C * hh0) + (f1 + (K - 1) * f1) +
        K / s * (C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) ≤
        (2 * (4 * exp 1 / 3) * cp / T1) * u + (ε * (4 * exp 1 / 3)) * u +
          (f1 + (2 * cc / T1) * u) + (0.8349 + ε * 0.8349) * u := by
      linarith [b1, b2, b3, b4]
    have hs2 : (2 * (4 * exp 1 / 3) * cp / T1) * u + (ε * (4 * exp 1 / 3)) * u +
          (f1 + (2 * cc / T1) * u) + (0.8349 + ε * 0.8349) * u =
        f1 + bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc T1 * u := by
      have hfac : (2 * (4 * exp 1 / 3) * cp / T1) * u + (ε * (4 * exp 1 / 3)) * u +
            (f1 + (2 * cc / T1) * u) + (0.8349 + ε * 0.8349) * u =
          f1 + (2 * (4 * exp 1 / 3) * cp / T1 + ε * (4 * exp 1 / 3) + 2 * cc / T1 + 0.8349
            + ε * 0.8349) * u := by ring
      rw [hfac, hcoef]
    linarith [hs1, hs2.le, hfin]
  calc (K - 1) * (f0 + C * hh0) + K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
        C * LeanLab.ChenExplicit.hSieve (t - 1))
      ≤ (K - 1) * (f0 + C * hh0) + K / s * (s * f1 +
          C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) := by
        linarith [step1]
    _ = (K - 1) * f0 + (K - 1) * (C * hh0) + (f1 + (K - 1) * f1) +
          K / s * (C * (∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1))) := by
        field_simp
        ring
    _ ≤ f1 + ε * Tn * exp 2 * hh1 := hcomb

open Classical in
/-- LEAF: BJS Lemma 11 step for 1 ≤ s < 3, page 12: for odd n the recursion of display 39 with
V(D^(1/3)) and the Rosser cutoff p ^ 3 < D, and for even n the intervals s0 in 2, 2.2, 2.4, 2.6,
2.8 with the constants ξ_(s0) of Lemmas 9 and 10, in the form of leaf306_stieltjes_tp.
Class HARD. QUESTION: the Lemma 9 misprint, gamma for s0 is e ^ (s0 - 1.8), not e ^ (s0 - 2),
is not corrected in bjsTau306, so the cases s0 ≤ 2.8 are unverified. -/
theorem leaf306_stieltjes_small_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z))
    (hs3 : log D / log z < 3) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  sorry

open Classical in
/-- The exact statement of leaf306_stieltjes_tp, PROVED from the three LEAFs above: for
s ≥ 3 the filter p ^ 3 < D is all of the primes below z, display 34 is
leaf306_stieltjes_large_tp with B = ε τ_(n-1) e ^ 2 ≥ 0, displays 35 to 38 are
leaf306_stieltjes_large_arith_tp and V(z) ≥ 0 carries the inequality across; s < 3 is
leaf306_stieltjes_small_tp. -/
theorem leaf306_stieltjes_tp_of_split (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  by_cases h3 : 3 ≤ log D / log z
  · have hlogz : 0 < log z := log_pos (by linarith)
    have hz0 : 0 < z := by linarith
    have hD3 : z ^ 3 ≤ D := by
      have h1 : 3 * log z ≤ log D := by rwa [le_div_iff₀ hlogz] at h3
      have h2 : log (z ^ 3) ≤ log D := by rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (by positivity) hD0).mp h2
    have hfilter : (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D) = LeanLab.ChenExplicit.primesBelowIn P z := by
      refine Finset.filter_true_of_mem (fun p hp _ => ?_)
      have hpz : (p : ℝ) < z := (mem_S_tp306.mp hp).1
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      calc (p : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hpz hp0 (by norm_num)
        _ ≤ D := hD3
    rw [hfilter]
    have hτ := tau_pos_tp306 c hc ε hε.le (n - 2)
    have hn1 : n - 2 + 1 = n - 1 := by omega
    rw [hn1] at hτ
    have hB : 0 ≤ ε * bjsTau306 c ε (n - 1) * exp 2 :=
      mul_nonneg (mul_nonneg hε.le hτ.le) (exp_pos _).le
    have h1 := leaf306_stieltjes_large_tp P hP z hz g hgp K hK1 h29 n hn
      (ε * bjsTau306 c ε (n - 1) * exp 2) hB D hD0 h3
    have h2 := leaf306_stieltjes_large_arith_tp ε hε K hK1 hKε c hc h18 n hn
      (log D / log z) h3
    have hV : 0 ≤ ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q) :=
      V_nonneg306 P z g hgp
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  · exact leaf306_stieltjes_small_tp P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18 n hn D hD0 hs
      (lt_of_not_ge h3)

/-- Check, not a new statement: leaf306_stieltjes_tp_of_split has the type of the LEAF
leaf306_stieltjes_tp of Split306TwoParamA.lean, so the three LEAFs above replace it. -/
example : (type_of% @leaf306_stieltjes_tp) = (type_of% @leaf306_stieltjes_tp_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.tau_pos_tp306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_tp_of_split
