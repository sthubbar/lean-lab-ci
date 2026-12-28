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

/-- A bounded prime indicator can put a prime tail into the alleged power defect. -/
private theorem higher_power_mask_amplitude930 {N Y X : ℕ} (hNpos : 0 < N)
    (hNY : 16 * N = Y) (hXdef : 16 * Y = X) (hX : 2 ≤ X)
    (hNlo : (N : ℝ) / 2 ≤ Chebyshev.theta (N : ℝ))
    (hYlo : (Y : ℝ) / 2 ≤ Chebyshev.theta (Y : ℝ)) :
    let ϕ : ℝ → ℝ := fun x => if ⌊x * N⌋₊ ∈ Y.primesLE then 1 else 0
    ((Y : ℝ) / 4) * ((N : ℝ) / 2) / (2 * X) ≤
      ‖∫ α in (0 : ℝ)..1,
          if MajorArc X 1 α then 0 else
            (smoothedSumForDefect902 ϕ N α -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
              smoothedSumForDefect902 ϕ N α *
              CircleOrth.ee (-(N * α))‖ := by
  classical
  dsimp only
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hNYle : N ≤ Y := by omega
  have hYX : Y ≤ X := by omega
  let ϕ : ℝ → ℝ := fun x => if ⌊x * N⌋₊ ∈ Y.primesLE then 1 else 0
  let P (u : Finset ℕ) (α : ℝ) : ℂ :=
    ∑ n ∈ u, (vonMangoldt n : ℂ) * CircleOrth.ee ((n : ℝ) * α)
  let L := N.primesLE
  let T := Y.primesLE \ L
  have happly (n : ℕ) : ϕ ((n : ℝ) / N) = if n ∈ Y.primesLE then 1 else 0 := by
    simp only [ϕ, div_mul_cancel₀ _ hNposR.ne', Nat.floor_natCast]
  have hL : L ⊆ Y.primesLE := by
    intro n hn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hn).trans hNYle,
      Nat.prime_of_mem_primesLE hn⟩
  have hfull (α : ℝ) : smoothedSumForDefect902 ϕ N α = P L α := by
    unfold smoothedSumForDefect902 P
    dsimp only [L]
    have hfilter : (Finset.range (N + 1)).filter (fun n => n ∈ Y.primesLE) =
        N.primesLE := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
      constructor
      · rintro ⟨hn, _, hp⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hn, hp⟩
        exact ⟨by omega, hn.trans hNYle, hp⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [happly]
    by_cases hn : n ∈ Y.primesLE <;> simp [hn, mul_comm α]
  have hprime (α : ℝ) :
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ ((n : ℝ) / N) : ℝ) : ℂ) * CircleOrth.ee (α * n)) =
        P Y.primesLE α := by
    rw [← Nat.primesLE_eq_filter_range]
    unfold P
    have hfilter : X.primesLE.filter (fun n => n ∈ Y.primesLE) = Y.primesLE := by
      ext n
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨_, hy⟩
        exact hy
      · intro hy
        exact ⟨⟨hy.1.trans hYX, hy.2⟩, hy⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [happly]
    by_cases hn : n ∈ Y.primesLE <;> simp [hn, mul_comm α]
  have htail (α : ℝ) : P L α - P Y.primesLE α = -P T α := by
    have hs : P T α + P L α = P Y.primesLE α := Finset.sum_sdiff hL
    rw [← hs]
    abel
  let Z : ℝ :=
    ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
      -P T α * P L α * CircleOrth.ee (-(N * α))‖
  have hfreq (n : ℕ) (hn : n ∈ T) (k : ℕ) (hk : k ∈ L) :
      n + k ≠ N ∧ |(((n : ℤ) + k - N : ℤ) : ℝ)| ≤ (X : ℝ) / 8 := by
    have hnY := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hn).1
    have hnN : N < n := by
      by_contra! hle
      exact (Finset.mem_sdiff.mp hn).2
        (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hn).1⟩)
    have hkN := Nat.le_of_mem_primesLE hk
    have hXY : (X : ℝ) = 16 * (Y : ℝ) := by exact_mod_cast hXdef.symm
    have hj0 : (0 : ℤ) ≤ (n : ℤ) + k - N := by omega
    refine ⟨by omega, ?_⟩
    rw [abs_of_nonneg (by exact_mod_cast hj0), hXY]
    push_cast
    have hnY' : (n : ℝ) ≤ Y := by exact_mod_cast hnY
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have hlower : (∑ n ∈ T, vonMangoldt n) * (∑ k ∈ L, vonMangoldt k) / (2 * X) ≤ Z :=
    unit_major_mask_lower902 T L vonMangoldt (fun _ => vonMangoldt_nonneg) hXR N hfreq
  have htheta (y : ℕ) : (∑ n ∈ y.primesLE, vonMangoldt n) = Chebyshev.theta (y : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_congr rfl fun n hn => vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hn)
  have hT : (∑ n ∈ T, vonMangoldt n) = Chebyshev.theta (Y : ℝ) - Chebyshev.theta (N : ℝ) := by
    rw [← htheta Y, ← htheta N]
    have hh : (∑ n ∈ T, vonMangoldt n) + ∑ n ∈ L, vonMangoldt n =
        ∑ n ∈ Y.primesLE, vonMangoldt n := Finset.sum_sdiff hL
    exact eq_sub_of_add_eq hh
  have hNhi : Chebyshev.theta (N : ℝ) ≤ 2 * N := by
    have hlog : Real.log 4 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith
    exact (Chebyshev.theta_le_log4_mul_x hNposR.le).trans
      (mul_le_mul_of_nonneg_right hlog hNposR.le)
  have hNYR : (16 : ℝ) * N = Y := by exact_mod_cast hNY
  have hTail : (Y : ℝ) / 4 ≤ ∑ n ∈ T, vonMangoldt n := by
    rw [hT]
    linarith
  have hLeft : (N : ℝ) / 2 ≤ ∑ k ∈ L, vonMangoldt k := hNlo.trans_eq (htheta N).symm
  change _ ≤ ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
    (smoothedSumForDefect902 ϕ N α -
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
        smoothedSumForDefect902 ϕ N α * CircleOrth.ee (-(N * α))‖
  simp only [hfull, hprime, htail]
  exact (div_le_div_of_nonneg_right (mul_le_mul hTail hLeft (by positivity)
    (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)) (by positivity)).trans hlower

/-- P0029 page 25 display 7.1 explains the support needed in the minor defect.
A bounded smoothing alone violates the claimed higher power coefficient bound.
Use ambient length two to power 164 and cutoff two to power 156. -/
theorem not_higher_power_coefficient_literal930 :
    ¬ (∀ {ϕ : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ x, |ϕ x| ≤ M) →
        ∀ {X : ℕ}, 2 ≤ X → ∀ ϑ : ℝ, ∀ {N : ℕ}, N ∈ Finset.Icc 1 X →
          ‖∫ α in (0 : ℝ)..1,
              if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
                (smoothedSumForDefect902 ϕ N α -
                  (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                    ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
                  smoothedSumForDefect902 ϕ N α *
                  CircleOrth.ee (-(N * α))‖ ^ 2 ≤
            M ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 5) := by
  classical
  intro h
  generalize hNdef : (2 ^ 156 : ℕ) = N
  generalize hYdef : (2 ^ 160 : ℕ) = Y
  generalize hXdef : (16 * Y : ℕ) = X
  have hNpos : 0 < N := by rw [← hNdef]; positivity
  have hX : 2 ≤ X := by rw [← hXdef, ← hYdef]; norm_num
  have hNY : 16 * N = Y := by rw [← hNdef, ← hYdef]; norm_num
  have hNX : N ≤ X := by omega
  let ϕ : ℝ → ℝ := fun x => if ⌊x * N⌋₊ ∈ Y.primesLE then 1 else 0
  have hϕ (x : ℝ) : |ϕ x| ≤ 1 := by
    unfold ϕ
    split_ifs <;> norm_num
  let Z : ℝ := ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
    (smoothedSumForDefect902 ϕ N α -
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * CircleOrth.ee (α * n))) *
        smoothedSumForDefect902 ϕ N α * CircleOrth.ee (-(N * α))‖
  have hupper : Z ^ 2 ≤ (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 5 := by
    have hh := h (ϕ := ϕ) (M := 1) zero_le_one hϕ hX 0
      (N := N) (Finset.mem_Icc.mpr ⟨hNpos, hNX⟩)
    simpa only [Real.rpow_zero, one_pow, one_mul, Z] using hh
  have hNlo : (N : ℝ) / 2 ≤ Chebyshev.theta (N : ℝ) :=
    theta_ge_half_dyadic_range902 N (by rw [← hNdef]) (by rw [← hNdef]; norm_num)
  have hYlo : (Y : ℝ) / 2 ≤ Chebyshev.theta (Y : ℝ) :=
    theta_ge_half_dyadic_range902 Y (by rw [← hYdef]; norm_num) (by rw [← hYdef])
  have hlower : ((Y : ℝ) / 4) * ((N : ℝ) / 2) / (2 * X) ≤ Z :=
    higher_power_mask_amplitude930 hNpos hNY hXdef hX hNlo hYlo
  have hAmp : (2 : ℝ) ^ (148 : ℕ) ≤ Z := by
    calc
      _ = ((Y : ℝ) / 4) * ((N : ℝ) / 2) / (2 * X) := by
        rw [← hXdef, ← hNdef, ← hYdef]
        norm_num
      _ ≤ Z := hlower
  have hXval : (X : ℝ) = (2 : ℝ) ^ (164 : ℕ) := by
    rw [← hXdef, ← hYdef]
    norm_num
  have hU : Z ^ 2 ≤ (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 :=
    hupper.trans (by rw [hXval]; exact defect_witness_budget902)
  exact (not_le_of_gt (by norm_num : (2 : ℝ) ^ (246 : ℕ) * (164 : ℝ) ^ 5 <
    ((2 : ℝ) ^ (148 : ℕ)) ^ 2)) ((pow_le_pow_left₀ (by positivity) hAmp 2).trans hU)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.major_one_phase_re_ge902
#print axioms LeanLab.BhowmikGrimmelt2026.unit_major_mask_lower902
#print axioms LeanLab.BhowmikGrimmelt2026.not_defect_prime_part_coefficient_525_902
#print axioms LeanLab.BhowmikGrimmelt2026.theta_ge_half_dyadic_range902
#print axioms LeanLab.BhowmikGrimmelt2026.defect_witness_budget902

#print axioms LeanLab.BhowmikGrimmelt2026.higher_power_mask_amplitude930
#print axioms LeanLab.BhowmikGrimmelt2026.not_higher_power_coefficient_literal930
