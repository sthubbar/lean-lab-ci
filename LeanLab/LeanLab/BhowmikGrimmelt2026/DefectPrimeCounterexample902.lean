/-
A concrete test of the bounded smoothing statement for the minor arcs.
P0029 pages 25 and 26 use a support condition on the smoothing.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Minor84
import LeanLab.Common.CircleOrth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

-- The literal finite sum in `Sphi` keeps the counterexample independent of
-- the analytic inputs imported by Statements.
private noncomputable def smoothedSumForDefect902 (ϕ : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n)

private theorem major_one_phase_re_ge902 {X : ℝ} (hX : 2 ≤ X) {j : ℤ}
    (hj : |(j : ℝ)| ≤ X / 8) {α : ℝ} (hα : MajorArc X 1 α) :
    1 / 2 ≤ (CircleOrth.ee ((j : ℝ) * α)).re := by
  obtain ⟨q, hq1, hq2, a, _, ha⟩ := hα
  have hq : q = 1 := by
    have : q ≤ 1 := by exact_mod_cast hq2
    omega
  subst q
  have hαa : |α - (a : ℝ)| ≤ 1 / X := by simpa using ha
  have hXpos : 0 < X := by linarith
  have hsmall : |(j : ℝ) * (α - a)| ≤ 1 / 8 := by
    rw [abs_mul]
    calc
      _ ≤ (X / 8) * (1 / X) := mul_le_mul hj hαa (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  let t := (j : ℝ) * (α - a)
  have hphase : |2 * Real.pi * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ (2 * Real.pi) * (1 / 8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ 1 := by linarith [Real.pi_lt_four]
  have hsq : (2 * Real.pi * t) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hphase 2
  have hperiod : CircleOrth.ee ((j * a : ℤ) : ℝ) = 1 := by
    unfold LeanLab.CircleOrth.ee
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) * a) =
      ((j * a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [show (j : ℝ) * α = t + ((j * a : ℤ) : ℝ) by dsimp [t]; push_cast; ring,
    LeanLab.CircleOrth.ee_add, hperiod, mul_one]
  have hre : (CircleOrth.ee t).re = Real.cos (2 * Real.pi * t) := by
    simp [LeanLab.CircleOrth.ee, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [hre]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t)]

private theorem unit_major_mask_lower902 (s t : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) {X : ℝ} (hX : 2 ≤ X) (N : ℕ)
    (hfreq : ∀ n ∈ s, ∀ k ∈ t, n + k ≠ N ∧ |(((n : ℤ) + k - N : ℤ) : ℝ)| ≤ X / 8) :
    let P := fun u : Finset ℕ => fun α : ℝ => ∑ n ∈ u, (w n : ℂ) * CircleOrth.ee ((n : ℝ) * α)
    (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / (2 * X) ≤
      ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
          -P s α * P t α * CircleOrth.ee (-(N * α))‖ := by
  classical
  dsimp only
  let P (u : Finset ℕ) (α : ℝ) : ℂ := ∑ n ∈ u, (w n : ℂ) * CircleOrth.ee ((n : ℝ) * α)
  let J : ℝ → ℂ := fun α => P s α * P t α * CircleOrth.ee (-(N * α))
  let S : Set ℝ := {α | MajorArc X 1 α}
  let H : ℝ → ℂ := S.indicator J
  let C : ℝ := (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / 2
  have hnonneg (u : Finset ℕ) : 0 ≤ ∑ n ∈ u, w n := Finset.sum_nonneg (fun n _ => hw n)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (hnonneg s) (hnonneg t)) (by norm_num)
  have hXpos : 0 < X := by linarith
  have hS : MeasurableSet S := measurableSet_majorArc84 X 1
  have hP (u : Finset ℕ) : Continuous (P u) := continuous_finsetSum _ fun n _ =>
    continuous_const.mul (LeanLab.CircleOrth.continuous_ee.comp (continuous_const.mul continuous_id))
  have hJ : Continuous J := ((hP s).mul (hP t)).mul
    (LeanLab.CircleOrth.continuous_ee.comp (continuous_const.mul continuous_id).neg)
  have hiJ : IntervalIntegrable J volume 0 1 := hJ.intervalIntegrable 0 1
  have hiH : IntervalIntegrable H volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hJ.integrableOn_Ioc.indicator hS
  have hexpand (α : ℝ) : J α = ∑ n ∈ s, ∑ k ∈ t,
      (w n * w k : ℝ) * CircleOrth.ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α) := by
    simp only [J, P]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    calc
      _ = (w n * w k : ℂ) * ((CircleOrth.ee ((n : ℝ) * α) * CircleOrth.ee ((k : ℝ) * α)) * CircleOrth.ee (-(N * α))) := by ring
      _ = _ := by
        rw [← LeanLab.CircleOrth.ee_add, ← LeanLab.CircleOrth.ee_add]
        congr 2
        ring
  have hzero : (∫ α in (0 : ℝ)..1, J α) = 0 := by
    let F (n k : ℕ) (α : ℝ) : ℂ :=
      (w n * w k : ℝ) * CircleOrth.ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α)
    have hF (n k : ℕ) : Continuous (F n k) := continuous_const.mul
      (LeanLab.CircleOrth.continuous_ee.comp (continuous_const.mul continuous_id))
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (s := s)
      (f := fun n α => ∑ k ∈ t, F n k α)
      (fun n _ => (continuous_finsetSum _ fun k _ => hF n k).intervalIntegrable 0 1)]
    apply Finset.sum_eq_zero
    intro n hn
    rw [intervalIntegral.integral_finsetSum (s := t) (f := fun k α => F n k α)
      (fun k _ => (hF n k).intervalIntegrable 0 1)]
    apply Finset.sum_eq_zero
    intro k hk
    have hj : (n : ℤ) + k - N ≠ 0 := by
      have hne := (hfreq n hn k hk).1
      omega
    unfold F
    rw [intervalIntegral.integral_const_mul, LeanLab.CircleOrth.integral_ee_int,
      ite_eq_right hj, mul_zero]
  have hJre (α : ℝ) (hα : α ∈ S) : C ≤ (J α).re := by
    rw [hexpand]
    change C ≤ Complex.reCLM (∑ n ∈ s, ∑ k ∈ t,
      (w n * w k : ℝ) * CircleOrth.ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α))
    simp only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [C]
    calc
      _ = ∑ n ∈ s, ∑ k ∈ t, (w n * w k) * (1 / 2 : ℝ) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (major_one_phase_re_ge902 hX (hfreq n hn k hk).2 hα)
          (mul_nonneg (hw n) (hw k))
  have hr (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
      ({x : ℝ | x ≤ 1 / X} : Set ℝ).indicator (fun _ => C) α ≤ (H α).re := by
    by_cases ha : α ≤ 1 / X
    · have hmaj : α ∈ S := by
        refine ⟨1, le_rfl, by norm_num, 0, by simp, ?_⟩
        simpa [abs_of_nonneg hα.1] using ha
      rw [Set.indicator_of_mem (show α ∈ {x : ℝ | x ≤ 1 / X} from ha)]
      simpa [H, Set.indicator_of_mem hmaj] using hJre α hmaj
    · rw [Set.indicator_of_notMem (show α ∉ {x : ℝ | x ≤ 1 / X} from ha)]
      by_cases hsα : α ∈ S
      · exact hC.trans (by simpa [H, hsα] using hJre α hsα)
      · simp [H, hsα]
  have hiR : IntervalIntegrable (fun α => (H α).re) volume 0 1 :=
    ⟨hiH.1.re, hiH.2.re⟩
  have hiC : IntervalIntegrable
      (({x : ℝ | x ≤ 1 / X} : Set ℝ).indicator (fun _ => C)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact continuous_const.integrableOn_Ioc.indicator measurableSet_Iic
  have hI := intervalIntegral.integral_mono_on zero_le_one hiC hiR hr
  have hsingle : 1 / X ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hXpos).mpr (by linarith)⟩
  have hRe : (∫ α in (0 : ℝ)..1, (H α).re) = (∫ α in (0 : ℝ)..1, H α).re :=
    Complex.reCLM.intervalIntegral_comp_comm hiH
  rw [intervalIntegral.integral_indicator hsingle, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, hRe] at hI
  have hwhole : (∫ α in (0 : ℝ)..1,
      if MajorArc X 1 α then 0 else -P s α * P t α * CircleOrth.ee (-(N * α))) = ∫ α in (0 : ℝ)..1, H α := by
    calc
      _ = ∫ α in (0 : ℝ)..1, H α - J α := by
        apply intervalIntegral.integral_congr
        intro α _
        by_cases hα : MajorArc X 1 α
        · have hαS : α ∈ S := hα
          simp [H, Set.indicator_of_mem hαS, hα]
        · have hαS : α ∉ S := hα
          simp [H, Set.indicator_of_notMem hαS, hα, J, neg_mul]
      _ = _ := by rw [intervalIntegral.integral_sub hiH hiJ, hzero, sub_zero]
  rw [hwhole]
  have hstart : (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / (2 * X) = 1 / X * C := by
    dsimp [C]
    field_simp
  rw [hstart]
  exact hI.trans (Complex.re_le_norm _)

private theorem theta_ge_half_dyadic_range902 (y : ℕ) (hlo : 2 ^ 156 ≤ y) (hhi : y ≤ 2 ^ 160) :
    (y : ℝ) / 2 ≤ Chebyshev.theta (y : ℝ) := by
  have hloR : (2 : ℝ) ^ (156 : ℕ) ≤ (y : ℝ) := by exact_mod_cast hlo
  have hhiR : (y : ℝ) ≤ (2 : ℝ) ^ (160 : ℕ) := by exact_mod_cast hhi
  have hy : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) hloR
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogY : Real.log (y : ℝ) ≤ 160 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (160 : ℕ)) := Real.log_le_log hy hhiR
    _ ≤ 160 := by rw [Real.log_pow]; norm_num; linarith
  have hlogYp : Real.log ((y : ℝ) + 1) ≤ 161 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (161 : ℕ)) := Real.log_le_log (by positivity)
      (calc
        (y : ℝ) + 1 ≤ (2 : ℝ) ^ (160 : ℕ) + 1 := by linarith only [hhiR]
        _ ≤ _ := by norm_num)
    _ ≤ 161 := by rw [Real.log_pow]; norm_num; linarith
  have hsqrt : Real.sqrt (y : ℝ) ≤ (2 : ℝ) ^ (80 : ℕ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← pow_mul, show (80 : ℕ) * 2 = 160 from rfl]
    exact hhiR
  have hloglo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hleft := mul_le_mul_of_nonneg_left hloglo hy.le
  have hright : 2 * Real.sqrt (y : ℝ) * Real.log y ≤ 2 * (2 : ℝ) ^ (80 : ℕ) * 160 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlogY
      (Real.log_natCast_nonneg _) (by positivity)
  have hnum : (y : ℝ) / 2 ≤ (y : ℝ) * (69 / 100) - 161 - 2 * (2 : ℝ) ^ (80 : ℕ) * 160 := by
    have hm := mul_le_mul_of_nonneg_right hloR (by norm_num : (0 : ℝ) ≤ 19 / 100)
    have hfixed : 161 + 2 * (2 : ℝ) ^ (80 : ℕ) * 160 ≤ 2 ^ (156 : ℕ) * (19 / 100) := by norm_num
    linarith only [hm, hfixed]
  exact hnum.trans ((sub_le_sub (sub_le_sub hleft hlogYp) hright).trans (Chebyshev.theta_ge y))

private theorem defect_witness_budget902 :
    ((2 : ℝ) ^ (164 : ℕ)) ^ (3 / 2 : ℝ) * Real.log ((2 : ℝ) ^ (164 : ℕ)) ^ 5 ≤
      (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 := by
  have hpow : ((2 : ℝ) ^ (164 : ℕ)) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (246 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((164 : ℕ) : ℝ) * (3 / 2) = ((246 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log ((2 : ℝ) ^ (164 : ℕ)) ≤ 164 := by rw [Real.log_pow]; norm_num; linarith
  rw [hpow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog 5) (by positivity)

/-- The bounded smoothing statement of `defect_prime_part_coefficient_525`
fails at cutoff one and arc parameter zero. The smoothing is one up to
2 to the power 160 and zero above it. The ambient scale is sixteen times
that bound. This example uses the prime terms beyond the cutoff. -/
theorem not_defect_prime_part_coefficient_525_902 :
    ¬ (∀ {ϕ : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ x, |ϕ x| ≤ M) →
        ∀ {X : ℕ}, 2 ≤ X → ∀ ϑ : ℝ, ∀ {N : ℕ}, N ∈ Finset.Icc 1 X →
          ‖∫ α in (0 : ℝ)..1,
              if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
                (smoothedSumForDefect902 ϕ N α -
                  (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                    ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
                  (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                    ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n)) *
                  CircleOrth.ee (-(N * α))‖ ^ 2 ≤
            M ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 5) := by
  classical
  intro h
  generalize hYdef : (2 ^ 160 : ℕ) = Y
  generalize hXdef : (16 * Y : ℕ) = X
  let ϕ : ℝ → ℝ := fun x => if x ≤ Y then 1 else 0
  let P : ℝ → ℂ := fun α =>
    ∑ n ∈ Y.primesLE, (vonMangoldt n : ℂ) * CircleOrth.ee ((n : ℝ) * α)
  have hY : (Y : ℝ) = (2 : ℝ) ^ (160 : ℕ) := by
    rw [← hYdef]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  have hXY : (X : ℝ) = 16 * (Y : ℝ) := by simp [← hXdef]
  have hX : 2 ≤ X := by norm_num [← hXdef, ← hYdef]
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hYX : Y ≤ X := by rw [← hXdef]; omega
  have hϕ (x : ℝ) : |ϕ x| ≤ 1 := by
    unfold ϕ
    split_ifs <;> norm_num
  have hzero (α : ℝ) : smoothedSumForDefect902 ϕ 1 α = 0 := by
    simp [smoothedSumForDefect902, Finset.sum_range_succ]
  have hprime (α : ℝ) :
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ ((n : ℝ) / (1 : ℕ)) : ℝ) : ℂ) * CircleOrth.ee (α * n)) = P α := by
    have hs : (X.primesLE.filter (fun n => n ≤ Y)) = Y.primesLE := by
      ext n
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨_, hp⟩, hn⟩
        exact ⟨hn, hp⟩
      · rintro ⟨hn, hp⟩
        exact ⟨⟨hn.trans hYX, hp⟩, hn⟩
    rw [← Nat.primesLE_eq_filter_range]
    unfold P
    rw [← hs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ≤ Y
    · have hnR : (n : ℝ) ≤ Y := by exact_mod_cast hn
      simp [ϕ, hn, hnR, mul_comm α]
    · have hnR : ¬ (n : ℝ) ≤ Y := by exact_mod_cast hn
      simp [ϕ, hn, hnR]
  have hbound := h (ϕ := ϕ) (M := 1) (by norm_num) hϕ hX 0 (N := 1)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let Z : ℝ := ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else -P α * P α * CircleOrth.ee (-α)‖
  have hupper : Z ^ 2 ≤ (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 5 := by
    simp only [hprime, hzero] at hbound
    simpa only [Z, Real.rpow_zero, Nat.cast_one, zero_sub, one_mul, one_pow] using hbound
  have hfreq (n : ℕ) (hn : n ∈ Y.primesLE) (k : ℕ) (hk : k ∈ Y.primesLE) :
      n + k ≠ 1 ∧ |(((n : ℤ) + k - 1 : ℤ) : ℝ)| ≤ (X : ℝ) / 8 := by
    have hn2 := Nat.two_le_of_mem_primesLE hn
    have hk2 := Nat.two_le_of_mem_primesLE hk
    have hnl : (n : ℝ) ≤ Y := by exact_mod_cast Nat.le_of_mem_primesLE hn
    have hkl : (k : ℝ) ≤ Y := by exact_mod_cast Nat.le_of_mem_primesLE hk
    refine ⟨by omega, ?_⟩
    have hj0 : 0 ≤ (((n : ℤ) + k - 1 : ℤ) : ℝ) := by
      exact_mod_cast (show 0 ≤ (n : ℤ) + k - 1 by omega)
    rw [abs_of_nonneg hj0, hXY]
    push_cast
    linarith
  have hlower := unit_major_mask_lower902 Y.primesLE Y.primesLE vonMangoldt
    (fun _ => vonMangoldt_nonneg) hXR 1 hfreq
  have hsum : (∑ n ∈ Y.primesLE, vonMangoldt n) = Chebyshev.theta (Y : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_congr rfl fun n hn => vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hn)
  have hlowerCast : (∑ n ∈ Y.primesLE, vonMangoldt n) * (∑ n ∈ Y.primesLE, vonMangoldt n) /
      (2 * X) ≤ ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
          -P α * P α * CircleOrth.ee (-((1 : ℕ) * α))‖ := hlower
  have hlowerSq : (∑ n ∈ Y.primesLE, vonMangoldt n) ^ 2 / (2 * X) ≤ Z := by
    simp only [Nat.cast_one, one_mul] at hlowerCast
    rw [pow_two]
    exact hlowerCast
  rw [hsum] at hlowerSq
  have hθ : (Y : ℝ) / 2 ≤ Chebyshev.theta (Y : ℝ) :=
    theta_ge_half_dyadic_range902 Y (by norm_num [← hYdef]) (by simp [← hYdef])
  have hamplitude : (2 : ℝ) ^ (153 : ℕ) ≤ Z := calc
    _ = ((Y : ℝ) / 2) ^ 2 / (2 * X) := by norm_num [← hXdef, ← hYdef]
    _ ≤ Chebyshev.theta (Y : ℝ) ^ 2 / (2 * X) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθ 2) (by positivity)
    _ ≤ Z := hlowerSq
  have hXval : (X : ℝ) = (2 : ℝ) ^ (164 : ℕ) := by norm_num [← hXdef, ← hYdef]
  have hU : Z ^ 2 ≤ (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 :=
    hupper.trans (by rw [hXval]; exact defect_witness_budget902)
  exact (not_le_of_gt (by norm_num : (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 <
    ((2 : ℝ) ^ (153 : ℕ)) ^ 2)) ((pow_le_pow_left₀ (by positivity) hamplitude 2).trans hU)

private theorem theta_lower_at_defect_scale943 :
    (2 : ℝ) ^ (244 : ℕ) ≤ Chebyshev.theta ((2 : ℝ) ^ (245 : ℕ)) := by
  have hx : (0 : ℝ) < 2 ^ (245 : ℕ) := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log ((2 : ℝ) ^ (245 : ℕ)) ≤ 245 := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hlogp : Real.log ((2 : ℝ) ^ (245 : ℕ) + 1) ≤ 246 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (246 : ℕ)) := Real.log_le_log (by positivity) (by norm_num)
      _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (245 : ℕ)) ≤ (2 : ℝ) ^ (123 : ℕ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    norm_num
  have herror : 2 * Real.sqrt ((2 : ℝ) ^ (245 : ℕ)) *
      Real.log ((2 : ℝ) ^ (245 : ℕ)) ≤ 2 * (2 : ℝ) ^ (123 : ℕ) * 245 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlog
      (Real.log_nonneg (by norm_num)) (by positivity)
  have hmain : (2 : ℝ) ^ (245 : ℕ) * (2 / 3) ≤
      (2 : ℝ) ^ (245 : ℕ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) hx.le
  have htheta : (2 : ℝ) ^ (245 : ℕ) * Real.log 2 -
      Real.log ((2 : ℝ) ^ (245 : ℕ) + 1) -
      2 * Real.sqrt ((2 : ℝ) ^ (245 : ℕ)) * Real.log ((2 : ℝ) ^ (245 : ℕ)) ≤
      Chebyshev.theta ((2 : ℝ) ^ (245 : ℕ)) := by
    have h := Chebyshev.theta_ge (2 ^ 245)
    rw [Nat.cast_pow] at h
    exact h
  calc
    _ ≤ (2 : ℝ) ^ (245 : ℕ) * (2 / 3) - 246 - 2 * (2 : ℝ) ^ (123 : ℕ) * 245 := by norm_num
    _ ≤ _ := (sub_le_sub (sub_le_sub hmain hlogp) herror).trans htheta

/-- The bounded smoothing leaf for the nonprime family fails without support below one.
The paper's supported smoothing on page 25 excludes this example. -/
theorem not_nonprime_defect_log5_451_943 :
    ¬ (∀ {ϕ : ℝ → ℝ} {M : ℝ}, 0 ≤ M →
        (∀ x, |ϕ x| ≤ M) → ∀ {X : ℕ}, 2 ≤ X → ∀ ϑ : ℝ,
      (∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (smoothedSumForDefect902 ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n)) ^ 2) *
              CircleOrth.ee (-(N * α))‖ ^ 2)
        ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5) := by
  classical
  intro h
  generalize hYdef : (2 ^ 241 : ℕ) = Y
  generalize hXdef : (512 * Y : ℕ) = X
  have hY : (Y : ℝ) = (2 : ℝ) ^ (241 : ℕ) := by rw [← hYdef, Nat.cast_pow]; rfl
  have hXY : (X : ℝ) = 512 * Y := by simp [← hXdef]
  have hXval : (X : ℝ) = (2 : ℝ) ^ (250 : ℕ) := by norm_num [← hXdef, ← hYdef]
  have hYpos : 0 < Y := by rw [← hYdef]; positivity
  have hX : 2 ≤ X := by rw [← hXdef]; omega
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  let ϕ : ℝ → ℝ := fun t => if 1 < t ∧ t ≤ 16 then 1 else 0
  have hϕ (t : ℝ) : |ϕ t| ≤ 1 := by dsimp [ϕ]; split_ifs <;> norm_num
  let P (N : ℕ) (α : ℝ) : ℂ :=
    ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
      ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n)
  let V (N : ℕ) : ℝ := ‖∫ α in (0 : ℝ)..1,
    if MajorArc X 1 α then 0 else (smoothedSumForDefect902 ϕ N α ^ 2 - P N α ^ 2) * CircleOrth.ee (-(N * α))‖
  have hbudget := h (ϕ := ϕ) (M := 1) (by norm_num) hϕ hX 0
  simp only [Real.rpow_zero, one_pow, mul_one] at hbudget
  change (∑ N ∈ Finset.Icc 1 X, V N ^ 2) ≤ 192 * (X : ℝ) ^ (13 / 5 : ℝ) *
    Real.log X ^ 5 at hbudget
  have mass_eq (k : ℕ) : ∑ p ∈ k.primesLE, vonMangoldt p = Chebyshev.theta (k : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)
  let common := (16 * Y).primesLE \ (2 * Y).primesLE
  have hcommon : 4 * (Y : ℝ) ≤ ∑ p ∈ common, vonMangoldt p := by
    have hsub := Nat.primesLE_mono (show 2 * Y ≤ 16 * Y by omega)
    have hsum := Finset.sum_sdiff (f := vonMangoldt) hsub
    change (∑ p ∈ common, vonMangoldt p) + ∑ p ∈ (2 * Y).primesLE, vonMangoldt p =
      ∑ p ∈ (16 * Y).primesLE, vonMangoldt p at hsum
    rw [mass_eq, mass_eq] at hsum
    have hlarge : (8 * Y : ℝ) ≤ Chebyshev.theta ((16 * Y : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hY]
      have harg : (16 : ℝ) * 2 ^ (241 : ℕ) = 2 ^ (245 : ℕ) := by norm_num
      rw [harg]
      convert theta_lower_at_defect_scale943 using 1
      norm_num
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsmall : Chebyshev.theta ((2 * Y : ℕ) : ℝ) ≤ 4 * (Y : ℝ) := by
      refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_right hlog4 (by positivity : 0 ≤ (Y : ℝ))]
    linarith
  let J := Finset.Ioc Y (2 * Y)
  have hpoint (N : ℕ) (hN : N ∈ J) : (Y : ℝ) / 64 ≤ V N := by
    obtain ⟨hNY, hNtop⟩ := Finset.mem_Ioc.mp hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hYpos.trans hNY
    have hNX : 16 * N ≤ X := by rw [← hXdef]; omega
    let s := (16 * N).primesLE \ N.primesLE
    have hϕcond (p : ℕ) : (1 < (p : ℝ) / N ∧ (p : ℝ) / N ≤ 16) ↔ N < p ∧ p ≤ 16 * N := by
      rw [lt_div_iff₀ hNpos, div_le_iff₀ hNpos, one_mul]
      norm_cast
    have hs : X.primesLE.filter (fun p => N < p ∧ p ≤ 16 * N) = s := by
      ext p
      simp only [s, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨_, hp⟩, hlow, hhigh⟩
        exact ⟨⟨hhigh, hp⟩, fun hh => (not_le_of_gt hlow) hh.1⟩
      · rintro ⟨⟨hhigh, hp⟩, hlow⟩
        exact ⟨⟨hhigh.trans hNX, hp⟩, lt_of_not_ge (fun hh => hlow ⟨hh, hp⟩), hhigh⟩
    have hP (α : ℝ) : P N α = ∑ p ∈ s, (vonMangoldt p : ℂ) * CircleOrth.ee ((p : ℝ) * α) := by
      dsimp only [P]
      rw [← Nat.primesLE_eq_filter_range, ← hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : N < p ∧ p ≤ 16 * N
      · simp [ϕ, (hϕcond p).2 hp, hp, mul_comm α]
      · have hnot := mt (hϕcond p).1 hp
        simp only [ϕ, ite_eq_right hnot, ite_eq_right hp, mul_zero, Complex.ofReal_zero, zero_mul]
    have hzero (α : ℝ) : smoothedSumForDefect902 ϕ N α = 0 := by
      unfold smoothedSumForDefect902
      apply Finset.sum_eq_zero
      intro p hp
      have hle : p ≤ N := by have := Finset.mem_range.mp hp; omega
      have hnot : ¬(1 < (p : ℝ) / N ∧ (p : ℝ) / N ≤ 16) :=
        fun hh => (not_lt_of_ge hle) ((hϕcond p).1 hh).1
      simp [ϕ, hnot]
    have hs_mem {p : ℕ} (hp : p ∈ s) : N < p ∧ p ≤ 16 * N := by
      obtain ⟨hp', hnot⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp'
      exact ⟨lt_of_not_ge (fun h => hnot (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hle⟩
    have hfreq (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ s) :
        p + q ≠ N ∧ |(((p : ℤ) + q - N : ℤ) : ℝ)| ≤ (X : ℝ) / 8 := by
      obtain ⟨hp₁, hp₂⟩ := hs_mem hp
      obtain ⟨hq₁, hq₂⟩ := hs_mem hq
      have hnonneg : 0 ≤ ((p : ℤ) + q - N : ℤ) := by omega
      refine ⟨by omega, ?_⟩
      rw [abs_of_nonneg (by exact_mod_cast hnonneg)]
      have hfreq_le : (p : ℤ) + q - N ≤ (64 * Y : ℕ) := by omega
      have hfreq_real : (((p : ℤ) + q - N : ℤ) : ℝ) ≤ ((64 * Y : ℕ) : ℝ) := by
        exact_mod_cast hfreq_le
      calc
        _ ≤ ((64 * Y : ℕ) : ℝ) := hfreq_real
        _ = _ := by rw [hXY]; push_cast; ring
    have hlower := unit_major_mask_lower902 s s vonMangoldt
      (fun _ => vonMangoldt_nonneg) hXR N hfreq
    have hV : (∑ p ∈ s, vonMangoldt p) ^ 2 / (2 * X) ≤ V N := by
      rw [pow_two]
      simpa only [V, hzero, zero_pow (by decide : 2 ≠ 0), hP, zero_sub, neg_mul,
        pow_two, zero_mul] using hlower
    have hcommon_s : common ⊆ s := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hple, hprime⟩ := Nat.mem_primesLE.mp hp₁
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hprime⟩, ?_⟩
      intro hmem
      exact hp₂ (Nat.primesLE_mono hNtop hmem)
    have hmass := hcommon.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hcommon_s (fun _ _ _ => vonMangoldt_nonneg))
    calc
      _ = (4 * (Y : ℝ)) ^ 2 / (2 * X) := by
        rw [hXY]
        field_simp
        norm_num
      _ ≤ _ := (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hmass 2) (by positivity)).trans hV
  have hJsub : J ⊆ Finset.Icc 1 X := by
    intro N hN
    obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp hN
    exact Finset.mem_Icc.mpr ⟨by omega, by rw [← hXdef]; omega⟩
  have htotal : (Y : ℝ) * ((Y : ℝ) / 64) ^ 2 ≤ ∑ N ∈ Finset.Icc 1 X, V N ^ 2 := by
    calc
      _ = ∑ N ∈ J, ((Y : ℝ) / 64) ^ 2 := by
        simp [J, Nat.card_Ioc, show 2 * Y - Y = Y by omega]
      _ ≤ ∑ N ∈ J, V N ^ 2 :=
        Finset.sum_le_sum (fun N hN => pow_le_pow_left₀ (by positivity) (hpoint N hN) 2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => sq_nonneg _)
  have hpow : (X : ℝ) ^ (13 / 5 : ℝ) = (2 : ℝ) ^ (650 : ℕ) := by
    rw [hXval, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((250 : ℕ) : ℝ) * (13 / 5) = ((650 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlog : Real.log X ≤ 250 := by
    rw [hXval, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound' : 192 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 ≤
      192 * (2 : ℝ) ^ (650 : ℕ) * (250 : ℝ) ^ 5 := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 5)
      (by positivity)
  have hcap : 192 * (2 : ℝ) ^ (650 : ℕ) * (250 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (698 : ℕ) := by
    calc
      _ ≤ (2 : ℝ) ^ (8 : ℕ) * 2 ^ (650 : ℕ) * (2 ^ (8 : ℕ)) ^ (5 : ℕ) := by
        gcongr <;> norm_num
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]
  have hfloor : (Y : ℝ) * ((Y : ℝ) / 64) ^ 2 = (2 : ℝ) ^ (711 : ℕ) := by
    rw [hY, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, div_eq_mul_inv,
      ← pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) (by decide : (6 : ℕ) ≤ 241),
      ← pow_mul, ← pow_add]
  have hcontr := htotal.trans ((hbudget.trans hbound').trans hcap)
  rw [hfloor] at hcontr
  exact (not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    (by decide : (698 : ℕ) < 711))) hcontr


/-- Page 25, display 7.2. Prime-restricted von Mangoldt mass on an interval. -/
private theorem prime_mangoldt_interval943 {L U : ℕ} (hLU : L ≤ U) :
    ∑ p ∈ U.primesLE \ L.primesLE, vonMangoldt p =
      Chebyshev.theta (U : ℝ) - Chebyshev.theta (L : ℝ) := by
  have hm (k : ℕ) : ∑ p ∈ k.primesLE, vonMangoldt p = Chebyshev.theta (k : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)
  have h := Finset.sum_sdiff (f := vonMangoldt) (Nat.primesLE_mono hLU)
  rw [hm, hm] at h
  linarith only [h]

/-- Page 25, display 7.2. Two selected ranges of primes give a lower bound
for the minor-arc product when the smoothing may reach beyond the cutoff. -/
private theorem selected_prime_cutoff_lower943 {N X : ℕ} {s t : Finset ℕ}
    (hX : 2 ≤ X) (hNX : N ∈ Finset.Icc 1 X)
    (hs_mem : ∀ {p : ℕ}, p ∈ s → p ≤ N ∧ p.Prime)
    (ht_mem : ∀ {p : ℕ}, p ∈ t → N < p ∧ p ≤ X ∧ p.Prime)
    (hfreq : ∀ p ∈ t, ∀ q ∈ s,
      p + q ≠ N ∧ |(((p : ℤ) + q - N : ℤ) : ℝ)| ≤ (X : ℝ) / 8) :
    ∃ ϕ : ℝ → ℝ, (∀ x, |ϕ x| ≤ 1) ∧
      (∑ p ∈ t, vonMangoldt p) * (∑ p ∈ s, vonMangoldt p) / (2 * X) ≤
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X 1 α then 0 else
            (smoothedSumForDefect902 ϕ N α -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
              smoothedSumForDefect902 ϕ N α * CircleOrth.ee (-(N * α))‖ := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by have := (Finset.mem_Icc.mp hNX).1; omega : 0 < N)
  have hNle := (Finset.mem_Icc.mp hNX).2
  let ϕ : ℝ → ℝ := fun x => if ⌊(N : ℝ) * x⌋₊ ∈ s ∪ t then 1 else 0
  have hϕ (x : ℝ) : |ϕ x| ≤ 1 := by dsimp [ϕ]; split_ifs <;> norm_num
  have hdisj : Disjoint s t := Finset.disjoint_left.mpr (fun _ hp hq => by
    have := (hs_mem hp).1
    have := (ht_mem hq).1
    omega)
  have hsupp (p : ℕ) : ⌊(N : ℝ) * ((p : ℝ) / N)⌋₊ = p := by
    have heq : (N : ℝ) * ((p : ℝ) / N) = p := by field_simp
    rw [heq, Nat.floor_natCast]
  have hs_eq : (Finset.range (N + 1)).filter (fun p => p ∈ s ∪ t) = s := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hrange, hp | hp⟩
      · exact hp
      · have := (ht_mem hp).1
        omega
    · intro hp
      have := (hs_mem hp).1
      exact ⟨by omega, Or.inl hp⟩
  have hst_eq : X.primesLE.filter (fun p => p ∈ s ∪ t) = s ∪ t := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_union]
    constructor
    · exact And.right
    · intro hp
      refine ⟨?_, hp⟩
      rcases hp with hp | hp
      · obtain ⟨hle, hprime⟩ := hs_mem hp
        exact ⟨by omega, hprime⟩
      · obtain ⟨_, hle, hprime⟩ := ht_mem hp
        exact ⟨by omega, hprime⟩
  let P (w : Finset ℕ) (α : ℝ) : ℂ :=
    ∑ p ∈ w, (vonMangoldt p : ℂ) * CircleOrth.ee ((p : ℝ) * α)
  have hmask (u : Finset ℕ) (α : ℝ) :
      (∑ p ∈ u, ((vonMangoldt p * ϕ (p / N) : ℝ) : ℂ) * CircleOrth.ee (α * p)) =
        P (u.filter (fun p => p ∈ s ∪ t)) α := by
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ s ∪ t
    · simp only [ϕ, hsupp, ite_eq_left hp, mul_one]
      rw [mul_comm α]
    · simp only [ϕ, hsupp, ite_eq_right hp, mul_zero, Complex.ofReal_zero, zero_mul]
  have hS (α : ℝ) : smoothedSumForDefect902 ϕ N α = P s α :=
    (hmask (Finset.range (N + 1)) α).trans (congrArg (fun u => P u α) hs_eq)
  have hP (α : ℝ) :
      (∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime),
        ((vonMangoldt p * ϕ (p / N) : ℝ) : ℂ) * CircleOrth.ee (α * p)) = P s α + P t α := by
    have hunion : P (s ∪ t) α = P s α + P t α := Finset.sum_union hdisj
    rw [← Nat.primesLE_eq_filter_range]
    exact (hmask X.primesLE α).trans ((congrArg (fun u => P u α) hst_eq).trans hunion)
  refine ⟨ϕ, hϕ, ?_⟩
  simp only [hS, hP, sub_add_cancel_left]
  exact unit_major_mask_lower902 t s vonMangoldt (fun _ => vonMangoldt_nonneg)
    (by exact_mod_cast hX) N hfreq

/-- The separate higher power coefficient bound fails for the bounded smoothing leaf.
The weight selects two finite ranges of primes. The upper range is beyond the cutoff.
The paper's support assumption on page 25 excludes this weight. -/
theorem not_defect_higher_power_coefficient_525_943 :
    ¬ (∀ {ϕ : ℝ → ℝ} {M : ℝ}, 0 ≤ M →
        (∀ x, |ϕ x| ≤ M) → ∀ {X : ℕ}, 2 ≤ X → ∀ ϑ : ℝ,
        ∀ {N : ℕ}, N ∈ Finset.Icc 1 X →
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (smoothedSumForDefect902 ϕ N α -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
              smoothedSumForDefect902 ϕ N α * CircleOrth.ee (-(N * α))‖ ^ 2 ≤
          M ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 5) := by
  classical
  intro h
  generalize hUdef : (2 ^ 156 : ℕ) = U
  generalize hVdef : (2 ^ 160 : ℕ) = V
  generalize hNdef : (2 * U : ℕ) = N
  generalize hXdef : (16 * V : ℕ) = X
  generalize hLdef : (2 ^ 153 : ℕ) = L
  have hU : (U : ℝ) = (2 : ℝ) ^ (156 : ℕ) := by rw [← hUdef, Nat.cast_pow]; rfl
  have hV : (V : ℝ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← hVdef, Nat.cast_pow]; rfl
  have hL : (L : ℝ) = (2 : ℝ) ^ (153 : ℕ) := by rw [← hLdef, Nat.cast_pow]; rfl
  have hVR : (V : ℝ) = 16 * U := by rw [hV, hU]; norm_num
  have hVRN : V = 16 * U := by exact_mod_cast hVR
  have hXR : (X : ℝ) = 16 * V := by simp [← hXdef]
  have hXval : (X : ℝ) = (2 : ℝ) ^ (164 : ℕ) := by rw [hXR, hV]; norm_num
  have hNR : (N : ℝ) = 2 * U := by simp [← hNdef]
  have hUpos : 0 < U := by rw [← hUdef]; positivity
  have hUlow : 2 ^ 156 ≤ U := by rw [← hUdef]
  have hUhigh : U ≤ 2 ^ 160 := by norm_num [← hUdef]
  have hVlow : 2 ^ 156 ≤ V := by norm_num [← hVdef]
  have hVhigh : V ≤ 2 ^ 160 := by rw [← hVdef]
  have hLU : L ≤ U := by norm_num [← hLdef, ← hUdef]
  have hXeq : X = 16 * V := hXdef.symm
  have hNeq : N = 2 * U := hNdef.symm
  clear hUdef hVdef hLdef hXdef hNdef
  have hX : 2 ≤ X := by omega
  have hNX : N ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let s := U.primesLE \ L.primesLE
  let t := V.primesLE \ N.primesLE
  have hs_mem {p : ℕ} (hp : p ∈ s) : p ≤ U ∧ p.Prime :=
    Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have ht_mem {p : ℕ} (hp : p ∈ t) : N < p ∧ p ≤ V ∧ p.Prime := by
    obtain ⟨hp', hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp'
    exact ⟨lt_of_not_ge (fun hh => hnot (Nat.mem_primesLE.mpr ⟨hh, hprime⟩)), hle, hprime⟩
  have hfreq (p : ℕ) (hp : p ∈ t) (q : ℕ) (hq : q ∈ s) :
      p + q ≠ N ∧ |(((p : ℤ) + q - N : ℤ) : ℝ)| ≤ (X : ℝ) / 8 := by
    obtain ⟨hp₁, hp₂, _⟩ := ht_mem hp
    have hq₁ := (hs_mem hq).1
    have hnonneg : 0 ≤ ((p : ℤ) + q - N : ℤ) := by omega
    have hle : (p : ℤ) + q - N ≤ (2 * V : ℕ) := by omega
    refine ⟨by omega, ?_⟩
    rw [abs_of_nonneg (by exact_mod_cast hnonneg)]
    calc
      _ ≤ ((2 * V : ℕ) : ℝ) := by exact_mod_cast hle
      _ = _ := by rw [hXR]; push_cast; ring
  obtain ⟨ϕ, hϕ, hlower⟩ := selected_prime_cutoff_lower943 (s := s) (t := t) hX hNX
    (fun hp => ⟨by have := (hs_mem hp).1; omega, (hs_mem hp).2⟩)
    (fun hp => ⟨(ht_mem hp).1, by have := (ht_mem hp).2.1; omega, (ht_mem hp).2.2⟩)
    hfreq
  have hZ := h (ϕ := ϕ) (M := 1) (by norm_num) hϕ hX 0 hNX
  rw [Real.rpow_zero, one_pow, one_mul] at hZ
  generalize hdefZ : ‖∫ α in (0 : ℝ)..1,
    if MajorArc X 1 α then 0 else
      (smoothedSumForDefect902 ϕ N α -
        (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
          ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
        smoothedSumForDefect902 ϕ N α * CircleOrth.ee (-(N * α))‖ = Z at hZ hlower
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hupper (k : ℕ) : Chebyshev.theta (k : ℝ) ≤ 2 * k :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg k))
  have ht : (2 : ℝ) ^ (158 : ℕ) ≤ ∑ p ∈ t, vonMangoldt p := by
    rw [prime_mangoldt_interval943 (by omega : N ≤ V)]
    have hlo := theta_ge_half_dyadic_range902 V hVlow hVhigh
    have hu := hupper N
    rw [hV] at hlo
    rw [hNR, hU] at hu
    rw [hV, hNR, hU]
    exact (by norm_num : (2 : ℝ) ^ (158 : ℕ) ≤ 2 ^ (160 : ℕ) / 2 -
      2 * (2 * 2 ^ (156 : ℕ))).trans (sub_le_sub hlo hu)
  have hs : (2 : ℝ) ^ (154 : ℕ) ≤ ∑ p ∈ s, vonMangoldt p := by
    rw [prime_mangoldt_interval943 hLU]
    have hlo := theta_ge_half_dyadic_range902 U hUlow hUhigh
    have hu := hupper L
    rw [hU] at hlo
    rw [hL] at hu
    rw [hU, hL]
    exact (by norm_num : (2 : ℝ) ^ (154 : ℕ) ≤ 2 ^ (156 : ℕ) / 2 -
      2 * 2 ^ (153 : ℕ)).trans (sub_le_sub hlo hu)
  have hZlower : (2 : ℝ) ^ (147 : ℕ) ≤ Z := by
    calc
      _ = (2 : ℝ) ^ (158 : ℕ) * (2 : ℝ) ^ (154 : ℕ) / (2 * X) := by rw [hXval]; norm_num
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul ht hs (by positivity)
        ((by positivity : (0 : ℝ) ≤ 2 ^ (158 : ℕ)).trans ht)) (by positivity)).trans hlower
  have hZupper : Z ^ 2 ≤ (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 := by
    exact hZ.trans (by rw [hXval]; exact defect_witness_budget902)
  exact (not_le_of_gt (by norm_num : (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 <
    ((2 : ℝ) ^ (147 : ℕ)) ^ 2)) ((pow_le_pow_left₀ (by positivity) hZlower 2).trans hZupper)


end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.major_one_phase_re_ge902
#print axioms LeanLab.BhowmikGrimmelt2026.unit_major_mask_lower902
#print axioms LeanLab.BhowmikGrimmelt2026.not_defect_prime_part_coefficient_525_902
#print axioms LeanLab.BhowmikGrimmelt2026.theta_ge_half_dyadic_range902
#print axioms LeanLab.BhowmikGrimmelt2026.defect_witness_budget902

#print axioms LeanLab.BhowmikGrimmelt2026.theta_lower_at_defect_scale943
#print axioms LeanLab.BhowmikGrimmelt2026.not_nonprime_defect_log5_451_943

#print axioms LeanLab.BhowmikGrimmelt2026.prime_mangoldt_interval943
#print axioms LeanLab.BhowmikGrimmelt2026.selected_prime_cutoff_lower943
#print axioms LeanLab.BhowmikGrimmelt2026.not_defect_higher_power_coefficient_525_943
