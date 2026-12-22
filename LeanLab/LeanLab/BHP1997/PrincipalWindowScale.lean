import LeanLab.BHP1997.WindowIntegrability308

/-!
P0069 page 3, display 1.9. A multiplicative partition compares principal
windows at the larger modulus scale with windows at modulus one.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Task308

open MeasureTheory Set

/-- A window of ratio r to the power k is the union of k windows of ratio r.
After integrating, the short-window second moment grows by at most k squared.
The finite coefficient support ends at twice Y. -/
theorem short_window_multiplicative_dilation {Y r : ℝ} (hY : 0 < Y) (hr : 1 ≤ r)
    (k : ℕ) (S : Finset ℕ) (hS : ∀ m ∈ S, (m : ℝ) ≤ 2 * Y) (a : ℕ → ℂ) :
    (∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (r ^ k - 1)), a m‖ ^ 2) ≤
      (k : ℝ) ^ 2 * ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (r - 1)), a m‖ ^ 2 := by
  classical
  let W (z y : ℝ) := ∑ m ∈ S.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m
  let P (y : ℝ) := ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ y), a m
  let F (y : ℝ) := ‖W (r - 1) y‖ ^ 2
  let E := ∫ y in (Y / 2)..(3 * Y), F y
  have hAE (z : ℝ) : (fun y : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m‖ ^ 2) =ᵐ[volume]
      fun y => ‖W z y‖ ^ 2 := by
    let T := S.image (fun m : ℕ => (m : ℝ))
    have hT : ∀ᵐ y ∂volume, y ∉ (T : Set ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using T.finite_toSet.measure_zero volume
    filter_upwards [hT] with y hy
    have heq : S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) =
        S.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) := by
      apply Finset.filter_congr
      intro m hm
      have hne : y ≠ (m : ℝ) := by
        intro he
        exact hy (Finset.mem_image.mpr ⟨m, hm, he.symm⟩)
      simp only [le_iff_lt_or_eq, hne, or_false]
    rw [heq]
  have hI (z u v : ℝ) : IntervalIntegrable (fun y => ‖W z y‖ ^ 2) volume u v :=
    (window_sum_sq_intervalIntegrable S a z u v).congr_ae (ae_restrict_of_ae (hAE z))
  have hW (z y : ℝ) (hy : y ≤ y + y * z) : W z y = P (y + y * z) - P y := by
    simp only [W, P, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : (m : ℝ) ≤ y
    · simp [hm, hm.trans hy, not_lt_of_ge hm]
    · simp [hm, lt_of_not_ge hm]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hF (u v : ℝ) : IntervalIntegrable F volume u v := hI _ _ _
  have hterm (i : ℕ) : IntervalIntegrable (fun y => F (r ^ i * y)) volume (Y / 2) (3 * Y) := by
    have hi := (pow_pos hr0 i).ne'
    simpa only [mul_div_cancel_left₀ _ hi] using
      (hF (r ^ i * (Y / 2)) (r ^ i * (3 * Y))).comp_mul_left (c := r ^ i)
  have hcap (i : ℕ) : (∫ y in (Y / 2)..(3 * Y), F (r ^ i * y)) ≤ E := by
    let c := r ^ i
    have hc1 : 1 ≤ c := one_le_pow₀ hr
    have hc : 0 < c := zero_lt_one.trans_le hc1
    have ha : Y / 2 ≤ c * (Y / 2) := le_mul_of_one_le_left (by positivity) hc1
    have hb : 3 * Y ≤ c * (3 * Y) := le_mul_of_one_le_left (by positivity) hc1
    have habc : c * (Y / 2) ≤ c * (3 * Y) := mul_le_mul_of_nonneg_left hab hc.le
    have hzero : (∫ y in (3 * Y)..(c * (3 * Y)), F y) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hb] at hy
      have hdis : S.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + y * (r - 1)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro m hm hh
        linarith only [hS m hm, hy.1, hh.1, hY]
      simp [F, W, hdis]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF (Y / 2) (3 * Y)) (hF (3 * Y) (c * (3 * Y)))
    rw [hzero, add_zero] at hadd
    have hmon := intervalIntegral.integral_add_adjacent_intervals
      (hF (Y / 2) (c * (Y / 2))) (hF (c * (Y / 2)) (c * (3 * Y)))
    have hnon := intervalIntegral.integral_nonneg (μ := volume) ha (fun y _ => sq_nonneg ‖W (r - 1) y‖)
    have hnon' := intervalIntegral.integral_nonneg (μ := volume) habc (fun y _ => sq_nonneg ‖W (r - 1) y‖)
    change (∫ y in (Y / 2)..(3 * Y), F (c * y)) ≤ E
    rw [intervalIntegral.integral_comp_mul_left F hc.ne', smul_eq_mul]
    calc
      _ ≤ 1 * (∫ y in (c * (Y / 2))..(c * (3 * Y)), F y) :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hc1) hnon'
      _ ≤ E := by dsimp only [E]; linarith only [hadd, hmon, hnon]
  have hrk : 1 ≤ r ^ k := one_le_pow₀ hr
  have hpoint (y : ℝ) (hy : y ∈ Icc (Y / 2) (3 * Y)) :
      ‖W (r ^ k - 1) y‖ ^ 2 ≤ (k : ℝ) * ∑ i ∈ Finset.range k, F (r ^ i * y) := by
    have hy0 : 0 ≤ y := (half_pos hY).le.trans hy.1
    have hstep (i : ℕ) :
        W (r - 1) (r ^ i * y) = P (r ^ (i + 1) * y) - P (r ^ i * y) := by
      have he : r ^ i * y + r ^ i * y * (r - 1) = r ^ (i + 1) * y := by
        rw [pow_succ]
        ring
      rw [hW _ _ (le_add_of_nonneg_right (by positivity : 0 ≤ r ^ i * y * (r - 1))), he]
    have hbig : W (r ^ k - 1) y = P (r ^ k * y) - P y := by
      rw [hW _ _ (le_add_of_nonneg_right (by positivity : 0 ≤ y * (r ^ k - 1)))]
      congr 2
      ring
    have ht : W (r ^ k - 1) y = ∑ i ∈ Finset.range k, W (r - 1) (r ^ i * y) := by
      simp_rw [hstep]
      rw [Finset.sum_range_sub (fun i : ℕ => P (r ^ i * y)) k]
      simpa only [pow_zero, one_mul] using hbig
    rw [ht]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [Finset.card_range, F] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i => ‖W (r - 1) (r ^ i * y)‖)
  rw [intervalIntegral.integral_congr_ae ((hAE _).mono fun y h _ => h),
    intervalIntegral.integral_congr_ae ((hAE _).mono fun y h _ => h)]
  have hright : IntervalIntegrable (fun y => ∑ i ∈ Finset.range k, F (r ^ i * y))
      volume (Y / 2) (3 * Y) := by
    rw [show (fun y => ∑ i ∈ Finset.range k, F (r ^ i * y)) =
        ∑ i ∈ Finset.range k, (fun y => F (r ^ i * y)) from by
      funext y
      exact (Finset.sum_apply y (Finset.range k) (fun i y => F (r ^ i * y))).symm]
    exact IntervalIntegrable.sum (Finset.range k) (fun i _ => hterm i)
  have h := intervalIntegral.integral_mono_on hab (hI _ _ _) (hright.const_mul k) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hterm i)] at h
  refine h.trans ?_
  calc
    _ ≤ (k : ℝ) * ∑ _i ∈ Finset.range k, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcap i) (Nat.cast_nonneg _)
    _ = _ := by simp [F, E, nsmul_eq_mul, sq, mul_assoc]

/-- Every admissible large-modulus window with parameter at most one
can be divided into at most q admissible modulus-one windows. -/
theorem short_window_ratio_subdivision {s z : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : 1 ≤ q) (hzlo : (q : ℝ) * s / 6 ≤ z)
    (hzhi : z ≤ 6 * (q : ℝ) * s) (hz1 : z ≤ 1) :
    ∃ k : ℕ, k ≤ q ∧ ∃ r : ℝ, 1 ≤ r ∧ r ^ k = 1 + z ∧
      s / 6 ≤ r - 1 ∧ r - 1 ≤ 6 * s := by
  let k := ⌈z / (6 * s)⌉₊
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hz : 0 < z := (div_pos (mul_pos hq0 hs) (by norm_num)).trans_le hzlo
  have h6s : 0 < 6 * s := by positivity
  have hk : 0 < k := Nat.lt_ceil.mpr (by simpa using div_pos hz h6s)
  have hkq : k ≤ q := Nat.ceil_le.mpr ((div_le_iff₀ h6s).2 (by linarith only [hzhi]))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hceil : z / (6 * s) ≤ (k : ℝ) := Nat.le_ceil _
  have hceil' : (k : ℝ) < z / (6 * s) + 1 := Nat.ceil_lt_add_one (by positivity)
  let r := (1 + z) ^ (1 / (k : ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by positivity)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrk : r ^ k = 1 + z := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 1 + z),
      div_mul_cancel₀ _ hk0.ne', Real.rpow_one]
  refine ⟨k, hkq, r, hr, hrk, ?_, ?_⟩
  · by_cases hk1 : k = 1
    · have hrz := hrk
      rw [hk1, pow_one] at hrz
      linarith only [hrz, hzlo, mul_nonneg (sub_nonneg.mpr hq1) hs.le]
    · have hk2 : 2 ≤ k := by omega
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hx : 1 ≤ z / (6 * s) := by linarith only [hk2', hceil']
      have hz6 : 6 * s ≤ z := by
        simpa only [one_mul] using (le_div_iff₀ h6s).mp hx
      have hk6 : (k : ℝ) * (6 * s) ≤ 2 * z := by
        have h := mul_le_mul_of_nonneg_right hceil'.le h6s.le
        rw [add_mul, div_mul_cancel₀ _ h6s.ne', one_mul] at h
        linarith only [h, hz6]
      have hdz : 0 < 1 + z := by linarith
      have hlog : z / 2 ≤ Real.log (1 + z) := by
        calc
          _ ≤ z / (1 + z) := div_le_div_of_nonneg_left hz.le hdz (by linarith)
          _ = 1 - (1 + z)⁻¹ := by field_simp; ring
          _ ≤ _ := Real.one_sub_inv_le_log_of_pos hdz
      have hlogr : Real.log (1 + z) = (k : ℝ) * Real.log r := by
        rw [← hrk, ← Real.rpow_natCast, Real.log_rpow hr0]
      apply le_of_mul_le_mul_left _ hk0
      calc
        _ ≤ z / 2 := by linarith only [hk6, hz]
        _ ≤ _ := hlog
        _ = (k : ℝ) * Real.log r := hlogr
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0) hk0.le
  · have hber := one_add_mul_le_pow (a := r - 1) (by linarith) k
    rw [show 1 + (r - 1) = r by ring, hrk] at hber
    have hzle := (div_le_iff₀ h6s).mp hceil
    apply le_of_mul_le_mul_left _ hk0
    linarith only [hzle, hber]

/-- A uniform untwisted bound at the modulus-one scale implies the
corresponding untwisted bound at scale q with the square factor q squared. -/
theorem short_window_bound_of_base_scale {Y s z M : ℝ} {q : ℕ}
    (hY : 0 < Y) (hs : 0 < s) (hq : 1 ≤ q) (hzlo : (q : ℝ) * s / 6 ≤ z)
    (hzhi : z ≤ 6 * (q : ℝ) * s) (hz1 : z ≤ 1) (hM : 0 ≤ M)
    (S : Finset ℕ) (hS : ∀ m ∈ S, (m : ℝ) ≤ 2 * Y) (a : ℕ → ℂ)
    (hbase : ∀ w : ℝ, s / 6 ≤ w → w ≤ 6 * s →
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), a m‖ ^ 2 ≤ M) :
    (∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m‖ ^ 2) ≤
      (q : ℝ) ^ 2 * M := by
  obtain ⟨k, hk, r, hr, hrk, hlo, hhi⟩ := short_window_ratio_subdivision hs hq hzlo hzhi hz1
  have he := short_window_multiplicative_dilation hY hr k S hS a
  rw [show r ^ k - 1 = z by rw [hrk]; ring] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hbase _ hlo hhi) (sq_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) 2) hM

end LeanLab.BHP1997.Task308
