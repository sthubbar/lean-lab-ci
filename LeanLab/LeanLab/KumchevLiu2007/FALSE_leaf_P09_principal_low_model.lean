import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_principal_one_width

/-!
FALSE LAND. `leaf_P09_principal_low_model` in
`KumchevLiu2007/SPLIT_leaf_P09_principal_one_width.lean` is false as stated:
at `B = 3/2` and `ε = 1/4` the model coefficient
`g m = f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ)` is
nonnegative and the Dirichlet polynomial of `g` has, for all frequencies of
absolute value at most `1 / (6 * log (Real.sqrt (windowY X ε)))`, real part
at least half of its total mass on the square window; hence the integral of
its squared norm over the low band is at least
`(windowY X ε) ^ 2 * log (log X) ^ 2 / (272 * (log X) ^ 5)`, which exceeds
`(windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ)` for all sufficiently large X.
The statement of the leaf is not changed.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem integral_one_div_mul_log_x4f7 (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (t * Real.log t)) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := by
      rwa [Set.uIcc_of_le hab] at hx
    have hx1 : 1 < x := lt_of_lt_of_le ha hxIcc.1
    have hx0 : (0 : ℝ) < x := by linarith
    have hlogx : (0 : ℝ) < Real.log x := Real.log_pos hx1
    have hd := (Real.hasDerivAt_log hlogx.ne').comp x (Real.hasDerivAt_log hx0.ne')
    have heq : (Real.log x)⁻¹ * x⁻¹ = 1 / (x * Real.log x) := by
      field_simp
    simpa only [Function.comp_def, smul_eq_mul, heq] using hd
  have hcont : ContinuousOn (fun t : ℝ => Real.log (Real.log t)) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc a b) :=
      continuousOn_id.log (fun t ht => by
        rw [Set.mem_Icc] at ht
        exact (by linarith [ha, ht.1] : (0 : ℝ) < t).ne')
    exact h1.log (fun t ht => by
      rw [Set.mem_Icc] at ht
      exact (Real.log_pos (by linarith [ha, ht.1])).ne')
  have hcont' : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const
      (ContinuousOn.mul continuousOn_id
        (continuousOn_id.log (fun t ht => by
          rw [Set.mem_Icc] at ht
          exact (by linarith [ha, ht.1] : (0 : ℝ) < t).ne')))
    intro t ht
    rw [Set.mem_Icc] at ht
    have ht1 : (0 : ℝ) < t := by linarith [ha, ht.1]
    have hlogt : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ha, ht.1])
    exact (mul_pos ht1 hlogt).ne'
  have hderiv' : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hxIcc : x ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact Set.Ioo_subset_Icc_self hx
    exact hderiv x hxIcc
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume a b := by
    have hu : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc a b) := by
      rwa [Set.uIcc_of_le hab]
    exact hu.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv' hint]

private theorem model_mass_lb_x4f7 (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzm : z0 ^ 2 ≤ u) :
    (Real.log (Real.log (Real.sqrt u)) - Real.log (Real.log z0)) / Real.log u ≤
      f2Weight z0 u - 1 / Real.log u := by
  have h0 : (0 : ℝ) ≤ z0 := by linarith [hz, Real.exp_pos 1]
  have h1 : (1 : ℝ) < z0 := by linarith [hz, Real.add_one_le_exp (1 : ℝ)]
  have hsqrt2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by nlinarith [hz])
  have hu2 : (2 : ℝ) ≤ Real.log u := by
    have h22 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]
      norm_num
    have h2 : Real.exp 2 ≤ u := by
      have h : Real.exp 1 * Real.exp 1 ≤ z0 ^ 2 := by
        have hle : Real.exp 1 ≤ z0 := hz
        have h1e : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        nlinarith [hle, h1e]
      nlinarith [h, hzm]
    have h3 := Real.log_le_log (Real.exp_pos 2) h2
    simpa using h3
  have hlogu : (0 : ℝ) < Real.log u := by linarith
  have hu_pos : (0 : ℝ) < u := by nlinarith [hz]
  have hzz : z0 ≤ Real.sqrt u := by
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hzm
  have hint_ge : (∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log u)) ≤
      ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) := by
    apply intervalIntegral.integral_mono_on hzz
    · have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t * Real.log u))
          (Set.uIcc z0 (Real.sqrt u)) := by
        rw [Set.uIcc_of_le hzz]
        apply ContinuousOn.div continuousOn_const
          ((ContinuousOn.mul continuousOn_id
            (continuousOn_id.log (fun t ht => by
              rw [Set.mem_Icc] at ht
              have ht1 : (1 : ℝ) < t := lt_of_lt_of_le h1 ht.1
              exact (by linarith : (0 : ℝ) < t).ne'))).mul continuousOn_const)
        intro t ht
        rw [Set.mem_Icc] at ht
        have ht1 : (1 : ℝ) < t := lt_of_lt_of_le h1 ht.1
        have ht0 : (0 : ℝ) < t := by linarith
        have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht1
        exact (mul_pos (mul_pos ht0 hlogt) hlogu).ne'
      exact hcont.intervalIntegrable
    · have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
          (Set.uIcc z0 (Real.sqrt u)) := by
        rw [Set.uIcc_of_le hzz]
        have h2 : ContinuousOn (fun t : ℝ => Real.log (u / t)) (Set.Icc z0 (Real.sqrt u)) := by
          refine ContinuousOn.log (ContinuousOn.div continuousOn_const continuousOn_id ?_) ?_
          · intro t ht
            rw [Set.mem_Icc] at ht
            exact (by linarith [ht.1] : (0 : ℝ) < t).ne'
          · intro t ht
            rw [Set.mem_Icc] at ht
            have ht0 : (0 : ℝ) < t := by linarith [ht.1]
            exact (div_pos (by nlinarith [hz]) ht0).ne'
        have h3 : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc z0 (Real.sqrt u)) :=
          ContinuousOn.mul continuousOn_id
            (continuousOn_id.log (fun t ht => by
              rw [Set.mem_Icc] at ht
              have ht1 : (1 : ℝ) < t := lt_of_lt_of_le h1 ht.1
              exact (by linarith : (0 : ℝ) < t).ne'))
        have h1c : ContinuousOn (fun t : ℝ => t * Real.log t * Real.log (u / t))
            (Set.Icc z0 (Real.sqrt u)) := ContinuousOn.mul h3 h2
        refine ContinuousOn.div continuousOn_const h1c ?_
        intro t ht
        rw [Set.mem_Icc] at ht
        have ht1 : (1 : ℝ) < t := lt_of_lt_of_le h1 ht.1
        have ht0 : (0 : ℝ) < t := by linarith
        have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht1
        have hut : (1 : ℝ) < u / t := by
          rw [lt_div_iff₀ ht0]
          nlinarith [hsqrt2, ht.2, ht0]
        have hlogut : (0 : ℝ) < Real.log (u / t) := Real.log_pos hut
        exact (mul_pos (mul_pos ht0 hlogt) hlogut).ne'
      exact hcont.intervalIntegrable
    · intro t ht
      rw [Set.mem_Icc] at ht
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le h1 ht.1
      have ht0 : (0 : ℝ) < t := by linarith
      have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht1
      have hut : (1 : ℝ) < u / t := by
        rw [lt_div_iff₀ ht0]
        nlinarith [hsqrt2, ht.2, ht0]
      have hlogut : (0 : ℝ) < Real.log (u / t) := Real.log_pos hut
      have hlogle : Real.log (u / t) ≤ Real.log u :=
        Real.log_le_log (by positivity) (div_le_self (by nlinarith [hz]) (by linarith [ht1]))
      have hA : (0 : ℝ) < t * Real.log t * Real.log (u / t) :=
        mul_pos (mul_pos ht0 hlogt) hlogut
      have hB : (0 : ℝ) < t * Real.log t * Real.log u :=
        mul_pos (mul_pos ht0 hlogt) hlogu
      have hc : t * Real.log t * Real.log (u / t) ≤ t * Real.log t * Real.log u :=
        mul_le_mul_of_nonneg_left hlogle (mul_pos ht0 hlogt).le
      exact one_div_le_one_div_of_le hA hc
  have hmain : (∫ t in z0..Real.sqrt u, 1 / (t * Real.log t)) =
      Real.log (Real.log (Real.sqrt u)) - Real.log (Real.log z0) :=
    integral_one_div_mul_log_x4f7 z0 (Real.sqrt u) h1 hzz
  calc (Real.log (Real.log (Real.sqrt u)) - Real.log (Real.log z0)) / Real.log u
      = (1 / Real.log u) *
          (Real.log (Real.log (Real.sqrt u)) - Real.log (Real.log z0)) := by ring
    _ = ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log u) := by
          rw [← hmain]
          have : (fun t : ℝ => 1 / (t * Real.log t * Real.log u)) =
              fun t => (1 / Real.log u) * (1 / (t * Real.log t)) := by
            funext t
            ring
          rw [this, ← intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) := hint_ge
    _ = f2Weight z0 u - 1 / Real.log u := by
          unfold f2Weight
          ring

private theorem cos_half_of_abs_le_x4f7 {x : ℝ} (h : |x| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos x := by
  have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : Real.cos (Real.pi / 3) ≤ Real.cos |x| :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
  have h3 : Real.cos x = Real.cos |x| := by
    by_cases h0' : 0 ≤ x
    · rw [abs_of_nonneg h0']
    · rw [abs_of_neg (by linarith), Real.cos_neg]
  rw [← h1, h3]
  exact h2

private theorem e_re_x4f7 (t : ℝ) :
    (LeanLab.PNTPort.LargeSieve.e t).re = Real.cos (2 * Real.pi * t) := by
  have he : LeanLab.PNTPort.LargeSieve.e t =
      Complex.cos ((2 * Real.pi * t : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    unfold LeanLab.PNTPort.LargeSieve.e
    rw [mul_comm Complex.I (((2 * Real.pi * t : ℝ) : ℂ))]
    exact Complex.exp_mul_I _
  rw [he, Complex.add_re]
  have h2 : (Complex.sin ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]
    simp
  rw [h2, Complex.cos_ofReal_re, add_zero]

private theorem poly_re_lb_x4f7 (S : Finset ℕ) (g : ℕ → ℝ) (t : ℝ)
    (hg : ∀ m ∈ S, 0 ≤ g m)
    (hcos : ∀ m ∈ S, 1 / 2 ≤ Real.cos (2 * Real.pi * (Real.log m * t))) :
    (∑ m ∈ S, g m) / 2 ≤
      (logPolynomial S (fun m => ((g m : ℝ) : ℂ)) t).re := by
  have hdecomp : ∀ m ∈ S,
      (((g m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)).re =
        g m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro m hm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      e_re_x4f7]
  unfold logPolynomial
  rw [Complex.re_sum, Finset.sum_congr rfl hdecomp]
  have hc : ∀ m ∈ S, g m / 2 ≤ g m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro m hm
    have h0 := hg m hm
    have h1 := hcos m hm
    nlinarith [h0, h1]
  calc (∑ m ∈ S, g m) / 2 = ∑ m ∈ S, g m / 2 := Finset.sum_div _ _ _
    _ ≤ ∑ m ∈ S, g m * Real.cos (2 * Real.pi * (Real.log m * t)) := Finset.sum_le_sum hc

private theorem model_coeff_nonneg_x4f7 (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzm : z0 ^ 2 ≤ u) :
    0 ≤ f2Weight z0 u - 1 / Real.log u := by
  have h0 : (0 : ℝ) ≤ z0 := by linarith [hz, Real.exp_pos 1]
  have h1 : (1 : ℝ) < z0 := by linarith [hz, Real.add_one_le_exp (1 : ℝ)]
  have hzz : z0 ≤ Real.sqrt u := by
    have hsqrt2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by nlinarith [hz])
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hzm
  have hcalc : f2Weight z0 u - 1 / Real.log u =
      ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) := by
    unfold f2Weight
    ring
  rw [hcalc, intervalIntegral.integral_of_le hzz]
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
  intro t ht
  rw [Set.mem_Ioc] at ht
  have ht1 : (1 : ℝ) < t := h1.trans ht.1
  have ht0 : (0 : ℝ) < t := by linarith
  have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht1
  have hlogu : (0 : ℝ) < Real.log u := by
    have h2 : (2 : ℝ) ≤ Real.log u := by
      have h22 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
      have h2' : Real.exp 2 ≤ u := by
        have h : Real.exp 1 * Real.exp 1 ≤ z0 ^ 2 := by
          have hle : Real.exp 1 ≤ z0 := hz
          have h1e : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          nlinarith [hle, h1e]
        nlinarith [h, hzm]
      have h3 := Real.log_le_log (Real.exp_pos 2) h2'
      simpa using h3
    linarith
  have hsqrt2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by nlinarith [hz])
  have hut : (1 : ℝ) < u / t := by
    rw [lt_div_iff₀ ht0]
    nlinarith [hsqrt2, ht.2, ht0]
  have hlogut : (0 : ℝ) < Real.log (u / t) := Real.log_pos hut
  have hpos : (0 : ℝ) < t * Real.log t * Real.log (u / t) := mul_pos (mul_pos ht0 hlogt) hlogut
  positivity

set_option maxHeartbeats 1000000 in
theorem not_leaf_P09_principal_low_model :
    ¬ (type_of% @leaf_P09_principal_low_model) := by
  intro h
  have hB : (0 : ℝ) < 3 / 2 := by norm_num
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hε' : (1 / 4 : ℝ) ≤ 7 / 18 := by norm_num
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (3 / 2) (1 / 4) hB hε hε')
  set Xc : ℝ := max N (Real.exp (Real.exp 9)) with hXcdef
  have hQX : (∫ t in Icc (-((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)))
                  ((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY Xc (1 / 4 : ℝ)))
          (fun m => ((f2Weight (Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ)) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
      (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) :=
    hN Xc (le_max_left N _)
  have hXc : Real.exp (Real.exp 9) ≤ Xc := le_max_right N _
  have hXpos : 0 < Xc := (Real.exp_pos _).trans_le hXc
  have hX1 : 1 ≤ Xc := by
    have h := Real.add_one_le_exp (Real.exp 9)
    have h6 : (0 : ℝ) < Real.exp 9 := Real.exp_pos 9
    linarith [hXc, h, h6]
  set L : ℝ := Real.log Xc with hLdef
  have h512 : (512 : ℝ) ≤ Real.exp 9 := by
    have h7 : (2 : ℝ) ^ (9 : ℕ) ≤ Real.exp 1 ^ (9 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 9
    have h8 : Real.exp 1 ^ (9 : ℕ) = Real.exp 9 := by
      rw [← Real.exp_nat_mul]
      norm_num
    norm_num at h7
    linarith
  have h11 : (Real.exp 9 : ℝ) ≤ L := by
    rw [hLdef]
    have h := Real.log_le_log (Real.exp_pos _) hXc
    simpa using h
  have hLge : (512 : ℝ) ≤ L := h512.trans h11
  have hLpos : 0 < L := by linarith
  have hlogLge : (9 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 9) h11
    simpa using h
  have hlogLpos : (0 : ℝ) < Real.log L := by linarith
  set Y : ℝ := windowY Xc (1 / 4 : ℝ) with hYdef
  set R : ℝ := Real.sqrt Y with hRdef
  have hY17 : Y = Xc ^ (17 / 24 : ℝ) := by
    rw [hYdef]
    show Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ) = Xc ^ (17 / 24 : ℝ)
    congr 1
    norm_num
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by norm_num)
  have hRpos : 0 < R := Real.sqrt_pos.mpr hYpos
  have hRY : R = Xc ^ (17 / 48 : ℝ) := by
    rw [hRdef, Real.sqrt_eq_rpow, hY17, ← Real.rpow_mul hXpos.le]
    norm_num
  have hR16 : (16 : ℝ) ≤ R := by
    have h3 : Real.exp (16 : ℝ) ≤ Real.exp (Real.exp 9 * (17 / 48 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [h512])
    have h2 : Real.exp (Real.exp 9) ^ (17 / 48 : ℝ) =
        Real.exp (Real.exp 9 * (17 / 48 : ℝ)) := (Real.exp_mul _ _).symm
    have h4 : Real.exp (Real.exp 9) ^ (17 / 48 : ℝ) ≤ Xc ^ (17 / 48 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hXc (by norm_num)
    have h5 : (16 : ℝ) ≤ Real.exp (16 : ℝ) := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith [h3, h2, h4, hRY, h5]
  have hR2 : R ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hRYL : Real.log R = (17 / 48 : ℝ) * L := by
    rw [hRY, Real.log_rpow hXpos, ← hLdef]
  set z0 : ℝ := Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ) with hz0def
  set W : Finset ℕ := squareWindow Y with hWdef
  have hzdef : z0 = Y ^ (1 / 4 : ℝ) * (L ^ (3 / 2 : ℝ)) ^ (-2 : ℤ) := by
    have h1 : Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ) =
        (Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ)) ^ (1 / 4 : ℝ) *
          (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-2 : ℤ) := rfl
    rw [hz0def, h1, show Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ) = Y from rfl, ← hLdef]
  have hlogz : Real.log z0 = (17 / 96 : ℝ) * L - 3 * Real.log L := by
    have hlogY : Real.log Y = (17 / 24 : ℝ) * L := by
      rw [hY17, Real.log_rpow hXpos, ← hLdef]
    have hlogP : Real.log (L ^ (3 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.log L := by
      rw [Real.log_rpow hLpos]
    have hY14ne : (0 : ℝ) < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have hP2ne : (0 : ℝ) < (L ^ (3 / 2 : ℝ)) ^ (-2 : ℤ) :=
      zpow_pos (Real.rpow_pos_of_pos hLpos _) _
    rw [hzdef, Real.log_mul hY14ne.ne' hP2ne.ne', Real.log_rpow hYpos,
      Real.log_zpow, hlogY, hlogP]
    ring
  have hL13 : L ^ (1 / 3 : ℝ) ≤ L / 64 := by
    have hL2 : (262144 : ℝ) ≤ L ^ 2 := by
      have hL2' : (512 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hLge 2
      norm_num at hL2'
      exact hL2'
    have hL23 : (64 : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
      have h2 : (262144 : ℝ) ^ (1 / 3 : ℝ) = 64 := by
        rw [show (262144 : ℝ) = (64 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast (64 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64)]
        norm_num
      have h3 : L ^ (2 / 3 : ℝ) = (L ^ 2) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]
        norm_num
      rw [h3, ← h2]
      exact Real.rpow_le_rpow (by norm_num) hL2 (by norm_num)
    have hL13nn : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
    have h5 : 64 * L ^ (1 / 3 : ℝ) ≤ L := by
      have h6 : (64 : ℝ) * L ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hL23 hL13nn
      have h7 : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by
        rw [← Real.rpow_add hLpos]
        norm_num
      linarith [h6, h7]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    linarith [h5]
  have hlogLle : Real.log L ≤ 3 * L ^ (1 / 3 : ℝ) := by
    have h := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1 / 3)
    have h2 : L ^ (1 / 3 : ℝ) / (1 / 3 : ℝ) = 3 * L ^ (1 / 3 : ℝ) := by ring
    rwa [h2] at h
  have hlogL21 : Real.log L ≤ L / 21 := by
    have h2 := hL13
    linarith [hlogLle, h2, hLpos]
  have hy0 : 0 < Real.log z0 := by
    rw [hlogz]
    have h1 : Real.log L ≤ L / 21 := hlogL21
    linarith [h1, hLge]
  have hze : Real.exp 1 ≤ z0 := by
    have hlogz1 : (1 : ℝ) ≤ Real.log z0 := by
      rw [hlogz]
      linarith [hlogL21, hLge]
    have hz0pos : 0 < z0 := by
      rw [hzdef]
      exact mul_pos (Real.rpow_pos_of_pos hYpos _)
        (zpow_pos (Real.rpow_pos_of_pos hLpos _) _)
    have h2 : z0 = Real.exp (Real.log z0) := (Real.exp_log hz0pos).symm
    rw [h2]
    exact Real.exp_le_exp.mpr hlogz1
  let gfun : ℕ → ℝ := fun m => f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ)
  have hz2final : z0 ^ 2 = R / L ^ 6 := by
    rw [hzdef, mul_pow]
    have hY14 : (Y ^ (1 / 4 : ℝ)) ^ 2 = Y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hP6 : (L ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = L ^ 6 := by
      rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hLpos.le]
      have h62 : ((3 / 2 : ℝ) * ((4 : ℕ) : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h62, Real.rpow_natCast]
    have hP2inv : ((L ^ (3 / 2 : ℝ)) ^ (-2 : ℤ)) ^ 2 = (L ^ 6)⁻¹ := by
      rw [← zpow_natCast ((L ^ (3 / 2 : ℝ)) ^ (-2 : ℤ)) 2, ← zpow_mul]
      rw [show (-2 : ℤ) * ((2 : ℕ) : ℤ) = -4 by norm_num, zpow_neg, zpow_ofNat, hP6]
    have hRdef2 : R = Y ^ (1 / 2 : ℝ) := by rw [hRdef, Real.sqrt_eq_rpow]
    rw [hY14, hP2inv, ← hRdef2, ← div_eq_mul_inv]
  have hWchar : ∀ m ∈ W, Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    intro m hm
    rw [hWdef] at hm
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨hm.2.1, hm.2.2⟩
  have hgnn : ∀ m ∈ W, 0 ≤ gfun m := by
    intro m hm
    obtain ⟨hhm_lo, hmR⟩ := hWchar m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith [hRpos]
    have hzm'' : z0 ^ 2 ≤ (m : ℝ) := by
      have hL6 : (2 : ℝ) ≤ L ^ 6 := by
        have h64 : (64 : ℝ) ≤ L ^ 6 := by
          have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [hLge] : (2:ℝ) ≤ L) 6
          norm_num at h
          linarith
        linarith
      have hRm2 : R / L ^ 6 ≤ R / 2 := by
        apply div_le_div_of_nonneg_left hRpos.le (by norm_num : (0:ℝ) < 2) hL6
      rw [hz2final]
      linarith [hRm2, hhm_lo]
    exact model_coeff_nonneg_x4f7 z0 (m : ℝ) hze hzm''
  have hg_lb : ∀ m ∈ W, (3 / 4 : ℝ) * R ≤ (m : ℝ) →
      Real.log L / L ^ 2 ≤ gfun m := by
    intro m hm hm34
    obtain ⟨hhm_lo, hmR⟩ := hWchar m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith [hRpos]
    have hlogm_hi : Real.log (m : ℝ) ≤ (17 / 48 : ℝ) * L := by
      have h1 : Real.log (m : ℝ) ≤ Real.log R := Real.log_le_log hm0 (le_of_lt hmR)
      rwa [hRYL] at h1
    have hlogm_lo : (17 / 48 : ℝ) * L - 1 ≤ Real.log (m : ℝ) := by
      have h1 : Real.log ((3 / 4 : ℝ) * R) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hm34
      have h2 : Real.log ((3 / 4 : ℝ) * R) = Real.log (3 / 4 : ℝ) + Real.log R :=
        Real.log_mul (by norm_num) (ne_of_gt hRpos)
      have h3 : (-1 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
        have h : Real.log (Real.exp (-1 : ℝ)) ≤ Real.log (3 / 4 : ℝ) :=
          Real.log_le_log (Real.exp_pos _) (by
            have h21 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
            have h32 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
            have h33 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
              rw [inv_eq_one_div]
              apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
              linarith
            rw [h32]
            linarith)
        rwa [Real.log_exp] at h
      rw [h2, hRYL] at h1
      linarith [h1, h3]
    have hzm'' : z0 ^ 2 ≤ (m : ℝ) := by
      have hL6 : (2 : ℝ) ≤ L ^ 6 := by
        have h64 : (64 : ℝ) ≤ L ^ 6 := by
          have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [hLge] : (2:ℝ) ≤ L) 6
          norm_num at h
          linarith
        linarith
      have hRm2 : R / L ^ 6 ≤ R / 2 := by
        apply div_le_div_of_nonneg_left hRpos.le (by norm_num : (0:ℝ) < 2) hL6
      rw [hz2final]
      linarith [hRm2, hhm_lo]
    have hlb := model_mass_lb_x4f7 z0 (m : ℝ) hze hzm''
    have hsqrt_eq : Real.log (Real.sqrt (m : ℝ)) = Real.log (m : ℝ) / 2 :=
      Real.log_sqrt hm0.le
    have hlogsqm_lo : (17 / 96 : ℝ) * L - 1 / 2 ≤ Real.log (Real.sqrt (m : ℝ)) := by
      rw [hsqrt_eq]
      linarith [hlogm_lo]
    have hlogsqm_hi : Real.log (Real.sqrt (m : ℝ)) ≤ (17 / 96 : ℝ) * L := by
      rw [hsqrt_eq]
      linarith [hlogm_hi]
    have hhy1 : (1 : ℝ) ≤ Real.log (Real.sqrt (m : ℝ)) := by linarith [hlogsqm_lo, hLge]
    have hlogx_pos : 0 < Real.log (Real.sqrt (m : ℝ)) := by linarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith [hlogm_lo, hLge]
    have hxy : Real.log z0 + 2 * Real.log L ≤ Real.log (Real.sqrt (m : ℝ)) := by
      rw [hlogz]
      linarith [hlogsqm_lo, hlogLge]
    have hdiff : Real.log (Real.log (Real.sqrt (m : ℝ))) - Real.log (Real.log z0) ≥
        1 - Real.log z0 / Real.log (Real.sqrt (m : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos
        (div_pos (by linarith [hlogsqm_lo, hLge] : (0:ℝ) < Real.log (Real.sqrt (m : ℝ)))
          hy0)
      have h2 : (Real.log (Real.sqrt (m : ℝ)) / Real.log z0)⁻¹ =
          Real.log z0 / Real.log (Real.sqrt (m : ℝ)) := by field_simp
      have h3 : Real.log (Real.log (Real.sqrt (m : ℝ)) / Real.log z0) =
          Real.log (Real.log (Real.sqrt (m : ℝ))) - Real.log (Real.log z0) := by
        rw [Real.log_div (ne_of_gt hlogx_pos) (ne_of_gt hy0)]
      rw [h3, h2] at h1
      exact h1
    have h1minus : 1 - Real.log z0 / Real.log (Real.sqrt (m : ℝ)) ≥
        2 * Real.log L / Real.log (Real.sqrt (m : ℝ)) := by
      have h4 : 2 * Real.log L ≤ Real.log (Real.sqrt (m : ℝ)) - Real.log z0 := by
        linarith [hxy]
      have h5 : 0 < Real.log (Real.sqrt (m : ℝ)) := hlogx_pos
      have this := div_le_div_of_nonneg_right h4 h5.le
      rwa [sub_div, div_self (ne_of_gt h5)] at this
    have hfin : Real.log (Real.log (Real.sqrt (m : ℝ))) - Real.log (Real.log z0) ≥
        2 * Real.log L / ((17 / 96 : ℝ) * L) := by
      have h5 : 2 * Real.log L / Real.log (Real.sqrt (m : ℝ)) ≥
          2 * Real.log L / ((17 / 96 : ℝ) * L) :=
        div_le_div_of_nonneg_left (by linarith [hlogLpos]) (by positivity : (0:ℝ) < Real.log (Real.sqrt (m : ℝ))) hlogsqm_hi
      linarith [hdiff, h1minus, h5]
    have hg2 : (2 * Real.log L / ((17 / 96 : ℝ) * L)) / Real.log (m : ℝ) ≤
        f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) := by
      have h1 : (2 * Real.log L / ((17 / 96 : ℝ) * L)) / Real.log (m : ℝ) ≤
          (Real.log (Real.log (Real.sqrt (m : ℝ))) - Real.log (Real.log z0)) /
            Real.log (m : ℝ) :=
        div_le_div_of_nonneg_right hfin hlogm_pos.le
      exact h1.trans hlb
    have h6 : (2 * Real.log L / ((17 / 96 : ℝ) * L)) / ((17 / 48 : ℝ) * L) ≤
        (2 * Real.log L / ((17 / 96 : ℝ) * L)) / Real.log (m : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hlogm_pos hlogm_hi
    have h7 : (2 * Real.log L / ((17 / 96 : ℝ) * L)) / ((17 / 48 : ℝ) * L) =
        (9216 / 289 : ℝ) * (Real.log L / L ^ 2) := by
      field_simp
      ring
    have h8 : Real.log L / L ^ 2 ≤ (9216 / 289 : ℝ) * (Real.log L / L ^ 2) := by
      have hlog0 : 0 ≤ Real.log L / L ^ 2 := div_nonneg hlogLpos.le (by positivity)
      have h1 : (1 : ℝ) ≤ (9216 / 289 : ℝ) := by norm_num
      calc Real.log L / L ^ 2 = 1 * (Real.log L / L ^ 2) := (one_mul _).symm
        _ ≤ (9216 / 289 : ℝ) * (Real.log L / L ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hlog0
    have hg2' : (2 * Real.log L / ((17 / 96 : ℝ) * L)) / Real.log (m : ℝ) ≤
        gfun m := hg2
    calc Real.log L / L ^ 2 ≤ (9216 / 289 : ℝ) * (Real.log L / L ^ 2) := h8
      _ = (2 * Real.log L / ((17 / 96 : ℝ) * L)) / ((17 / 48 : ℝ) * L) := h7.symm
      _ ≤ (2 * Real.log L / ((17 / 96 : ℝ) * L)) / Real.log (m : ℝ) := h6
      _ ≤ gfun m := hg2' 
  have hsubIcc : Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1) ⊆ W := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hlo, hhi⟩ := hm
    have h1 : m < ⌊R⌋₊ + 1 := by omega
    have h3r4 : (3 / 4 : ℝ) * R ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil ((3 / 4 : ℝ) * R)) (by exact_mod_cast hlo)
    have h2 : (m : ℝ) ≤ R - 1 := by
      have h7 : 1 ≤ ⌊R⌋₊ :=
      Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ R by linarith [hR16]) : ((1 : ℕ) : ℝ) ≤ R)
      have h10 : m + 1 ≤ ⌊R⌋₊ := by omega
      have h8 : (m : ℝ) + 1 ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast h10
      have h9 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hRpos.le
      linarith
    have h3' : (m : ℝ) < R := by linarith [h2]
    have h5 : R / 2 ≤ (m : ℝ) := by linarith [h3r4, hRpos]
    rw [hWdef]
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
    exact ⟨h1, h5, h3'⟩
  have hcard : (R / 8 : ℝ) ≤ ((Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1)).card : ℝ) := by
    rw [Nat.card_Icc]
    have h7 : 1 ≤ ⌊R⌋₊ :=
      Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ R by linarith [hR16]) : ((1 : ℕ) : ℝ) ≤ R)
    have hcast : ⌊R⌋₊ - 1 + 1 = ⌊R⌋₊ := by omega
    rw [hcast]
    have hle_ceil : ⌈(3 / 4 : ℝ) * R⌉₊ ≤ ⌊R⌋₊ := by
      rw [Nat.ceil_le]
      have h1 : (⌊R⌋₊ : ℝ) ≥ R - 1 := by
        have h3 := Nat.lt_floor_add_one R
        linarith
      linarith [hR16, h1]
    have h1 : (⌊R⌋₊ : ℝ) ≥ R - 1 := by
      have h3 := Nat.lt_floor_add_one R
      linarith
    have h2 : ((⌈(3 / 4 : ℝ) * R⌉₊ : ℝ)) ≤ (3 / 4 : ℝ) * R + 1 := by
      have h3 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * R)
      linarith
    have h4 : ((⌊R⌋₊ - ⌈(3 / 4 : ℝ) * R⌉₊ : ℕ) : ℝ) =
        (⌊R⌋₊ : ℝ) - (⌈(3 / 4 : ℝ) * R⌉₊ : ℝ) := Nat.cast_sub hle_ceil
    rw [h4]
    linarith [h1, h2, hR16]
  set G0 : ℝ := ∑ m ∈ W, gfun m with hG0def
  have hG0lb : R / 8 * (Real.log L / L ^ 2) ≤ G0 := by
    have hgnn' : ∀ m ∈ W, 0 ≤ gfun m := hgnn
    have hsum_sub : ∑ m ∈ Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1), gfun m ≤
        ∑ m ∈ W, gfun m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubIcc (fun m _ _ => hgnn' m ‹_›)
    have hlb : ∀ m ∈ Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1),
        Real.log L / L ^ 2 ≤ gfun m := by
      intro m hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
      have h34 : (3 / 4 : ℝ) * R ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil ((3 / 4 : ℝ) * R)) (by exact_mod_cast hlo)
      exact hg_lb m (hsubIcc hm) h34
    have h1 : (Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1)).card * (Real.log L / L ^ 2) =
        ∑ m ∈ Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1), (Real.log L / L ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_lb : (Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1)).card * (Real.log L / L ^ 2) ≤
        ∑ m ∈ Finset.Icc ⌈(3 / 4 : ℝ) * R⌉₊ (⌊R⌋₊ - 1), gfun m := by
      rw [h1]
      exact Finset.sum_le_sum hlb
    have hcard2 := hcard
    have hlog0 : 0 ≤ Real.log L / L ^ 2 := div_nonneg hlogLpos.le (by positivity)
    rw [hG0def]
    exact le_trans (mul_le_mul_of_nonneg_right hcard2 hlog0)
      (le_trans hsum_lb hsum_sub)
  have hG0nn : 0 ≤ G0 := by
    rw [hG0def]
    apply Finset.sum_nonneg
    intro m hm
    exact hgnn m hm
  set F : ℝ → ℝ := fun t =>
    ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ ^ 2 with hFdef
  have hFcont : Continuous F := by
    have hc : Continuous (fun t : ℝ =>
        logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact (hc.norm).pow 2
  have hFi : IntegrableOn F (Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ))) :=
    hFcont.integrableOn_Icc
  have hP64 : (Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ) = L ^ (96 : ℕ) := by
    rw [← hLdef, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 64, ← Real.rpow_mul hLpos.le]
    have h96 : ((3 / 2 : ℝ) * ((64 : ℕ) : ℝ)) = ((96 : ℕ) : ℝ) := by norm_num
    rw [h96, Real.rpow_natCast]
  set δ : ℝ := 1 / (6 * ((17 / 48 : ℝ) * L)) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ L ^ (96 : ℕ) := by
    have h1 : (1 : ℝ) ≤ 6 * ((17 / 48 : ℝ) * L) := by linarith [hLge]
    have h2 : δ ≤ 1 := by
      rw [hδdef, div_le_one (by positivity : (0:ℝ) < 6 * ((17 / 48 : ℝ) * L))]
      exact h1
    have h3 : (1 : ℝ) ≤ L ^ (96 : ℕ) := one_le_pow₀ (by linarith : (1:ℝ) ≤ L)
    linarith
  have hcosbound : ∀ t : ℝ, |t| ≤ δ → ∀ m ∈ W,
      1 / 2 ≤ Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro t ht m hm
    obtain ⟨hhm_lo, hmR⟩ := hWchar m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith [hRpos]
    have hm1 : 1 ≤ m := by
      have h8 : (8 : ℝ) ≤ (m : ℝ) := by linarith [hhm_lo, hR16]
      exact_mod_cast (by linarith [h8] : (1 : ℝ) ≤ (m : ℝ))
    have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have hlogm_hi : Real.log (m : ℝ) ≤ (17 / 48 : ℝ) * L := by
      have h0 : Real.log (m : ℝ) ≤ Real.log R := Real.log_le_log hm0 (le_of_lt hmR)
      rwa [hRYL] at h0
    have hpi := Real.pi_pos
    have hL0 : (0:ℝ) < (17 / 48 : ℝ) * L := by positivity
    have habs : |2 * Real.pi * (Real.log m * t)| ≤ Real.pi / 3 := by
      have h1 : |Real.log m * t| = Real.log m * |t| := by
        rw [abs_mul, abs_of_nonneg hlogm_nonneg]
      have habs_t : |t| ≤ 1 / (6 * ((17 / 48 : ℝ) * L)) := ht
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2),
        abs_of_nonneg Real.pi_nonneg, h1]
      have h3 : Real.log m * |t| ≤ (17 / 48 : ℝ) * L *
          (1 / (6 * ((17 / 48 : ℝ) * L))) :=
        mul_le_mul hlogm_hi habs_t (abs_nonneg t) hL0.le
      have h6 : (17 / 48 : ℝ) * L * (1 / (6 * ((17 / 48 : ℝ) * L))) = 1 / 6 := by
        field_simp
      rw [h6] at h3
      have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [show (2 : ℝ) * Real.pi * (1 / 6) = Real.pi / 3 by ring] at h7
    exact cos_half_of_abs_le_x4f7 habs
  have hnorm : ∀ t : ℝ, |t| ≤ δ →
      G0 / 2 ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := by
    intro t ht
    have hre : (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re =
        ∑ m ∈ W, gfun m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
      unfold logPolynomial
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        e_re_x4f7]
    have h1 : G0 / 2 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := by
      rw [hG0def]
      exact poly_re_lb_x4f7 W gfun t hgnn (hcosbound t ht)
    have hre0 : 0 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := by
      rw [hre]
      apply Finset.sum_nonneg
      intro m hm
      have hcos := hcosbound t ht m hm
      exact mul_nonneg (hgnn m hm) (by linarith)
    calc G0 / 2 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := h1
      _ ≤ |(logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re| := le_abs_self _
      _ ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := Complex.abs_re_le_norm _
  have hsubIcc' : Set.Icc (-δ) δ ⊆ Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)) := by
    intro t ht
    rw [Set.mem_Icc] at ht
    rw [Set.mem_Icc]
    have h1 : δ ≤ L ^ (96 : ℕ) := hδle
    exact ⟨by linarith [ht.1, h1], by linarith [ht.2, h1]⟩
  have hIntMono : (∫ t in Set.Icc (-δ) δ, F t) ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    apply MeasureTheory.setIntegral_mono_set hFi
    · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    · exact Filter.Eventually.of_forall hsubIcc'
  have hsmall : (2 * δ) * (G0 / 2) ^ 2 ≤ ∫ t in Set.Icc (-δ) δ, F t := by
    rw [show (∫ t in Set.Icc (-δ) δ, F t) = ∫ t in (-δ)..δ, F t from by
      rw [intervalIntegral.integral_of_le (by linarith [hδpos] : (-δ : ℝ) ≤ δ)]
      exact integral_Icc_eq_integral_Ioc]
    have hfi2 : IntervalIntegrable F volume (-δ) δ := hFcont.intervalIntegrable (-δ) δ
    have h5 := intervalIntegral.integral_mono_on (by linarith [hδpos] : (-δ : ℝ) ≤ δ)
      (intervalIntegrable_const (μ := volume) (c := (G0 / 2) ^ 2)) hfi2
      (fun t ht => by
        rw [Set.mem_Icc] at ht
        have htabs : |t| ≤ δ := abs_le.mpr ht
        have h1 : G0 / 2 ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := hnorm t htabs
        exact pow_le_pow_left₀ (div_nonneg hG0nn (by norm_num : (0:ℝ) ≤ 2)) h1 2)
    have h6 : (∫ t in (-δ)..δ, (fun _ => (G0 / 2) ^ 2) t) = (δ - -δ) * (G0 / 2) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hδsum : δ - (-δ) = 2 * δ := by ring
    rwa [h6, hδsum] at h5
  have hLower : δ * (R / 8 * (Real.log L / L ^ 2)) ^ 2 / 2 ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    have h2 : (R / 8 * (Real.log L / L ^ 2) / 2) ^ 2 ≤ (G0 / 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [hG0lb, hlogLpos, hRpos]
    have h3 : (2 * δ) * (R / 8 * (Real.log L / L ^ 2) / 2) ^ 2 ≤ (2 * δ) * (G0 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 * δ) * (R / 8 * (Real.log L / L ^ 2) / 2) ^ 2 ≤ ∫ t in Set.Icc (-δ) δ, F t :=
      h3.trans hsmall
    have h5 : δ * (R / 8 * (Real.log L / L ^ 2)) ^ 2 / 2 =
        2 * δ * (R / 8 * (Real.log L / L ^ 2) / 2) ^ 2 := by ring
    rw [h5]
    exact h4.trans hIntMono
  have hLowerFinal : R ^ 2 * Real.log L ^ 2 / (272 * L ^ 5) ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    have h1 := hLower
    have h2 : δ * (R / 8 * (Real.log L / L ^ 2)) ^ 2 / 2 =
        R ^ 2 * Real.log L ^ 2 / (272 * L ^ 5) := by
      rw [hδdef]
      field_simp
      ring
    rwa [h2] at h1
  have hAllowed : (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) =
      R ^ 2 / (4 * L ^ 6) := by
    rw [zpow_neg, zpow_ofNat]
    have hY2 : windowY Xc (1 / 4 : ℝ) = R ^ 2 := hR2.symm
    have hP64' : (Real.log Xc ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = L ^ 6 := by
      rw [← hLdef, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hLpos.le]
      have h62 : ((3 / 2 : ℝ) * ((4 : ℕ) : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h62, Real.rpow_natCast]
    rw [hY2, hP64']
    field_simp [hLpos.ne']
  have hLt : (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) <
      R ^ 2 * Real.log L ^ 2 / (272 * L ^ 5) := by
    rw [hAllowed]
    have hL68 : (68 : ℝ) < L * Real.log L ^ 2 := by
      have h1 : (81 : ℝ) ≤ Real.log L ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) hlogLge 2
        norm_num at h
        linarith
      have h2 : (68 : ℝ) < 512 * (81 : ℝ) := by norm_num
      have h3 : 512 * (81 : ℝ) ≤ L * Real.log L ^ 2 :=
        mul_le_mul hLge h1 (by norm_num) hLpos.le
      linarith [h2, h3]
    have h7 : (68 : ℝ) * L ^ 5 < L ^ 6 * Real.log L ^ 2 := by
      have h8 : (0 : ℝ) < L ^ 5 := by positivity
      have h9 := mul_lt_mul_of_pos_right hL68 h8
      rwa [show (L * Real.log L ^ 2) * L ^ 5 = L ^ 6 * Real.log L ^ 2 from by ring] at h9
    have hpos : (0 : ℝ) < R ^ 2 := by positivity
    have h9 : (272 : ℝ) * L ^ 5 < 4 * L ^ 6 * Real.log L ^ 2 := by
      have h10 := mul_lt_mul_of_pos_left h7 (by norm_num : (0:ℝ) < 4)
      linarith [h10]
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 4 * L ^ 6) (by positivity : (0:ℝ) < 272 * L ^ 5)]
    have h11 : (R ^ 2 * Real.log L ^ 2) * (4 * L ^ 6) = R ^ 2 * (4 * L ^ 6 * Real.log L ^ 2) := by ring
    have h13 : R ^ 2 * (272 * L ^ 5) < R ^ 2 * (4 * L ^ 6 * Real.log L ^ 2) :=
      mul_lt_mul_of_pos_left h9 hpos
    rwa [← h11] at h13
  have hEq : (∫ t in Icc (-((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)))
                    ((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY Xc (1 / 4 : ℝ)))
          (fun m => ((f2Weight (Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ)) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) =
        ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    rw [hP64]
  rw [hEq] at hQX
  exact not_le.mpr (hLt.trans_le hLowerFinal) hQX

end LeanLab.KumchevLiu2007.BlockSplit628
