/-
The finite floor window in the Saffari and Vaughan device.
Kumchev and Liu 2007 invoke it on page 6 before display 20.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SquareWindowPrefix628
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan
import LeanLab.KumchevLiu2007.SPLIT_saffari_vaughan_device
import Mathlib.MeasureTheory.Integral.IntervalAverage

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Real Set Eq33RouteD Task556a Prep1121KLMajor
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Saffari and Vaughan page 25 display 6.21. Select one relative window
that dominates the average, then subdivide the desired fixed window. -/
private theorem choose_relative_window {Y w K : ℝ} (hY : 0 < Y)
    (hw : 0 < w) (hwY : w ≤ Y) (F : ℝ → ℂ) (hF : Measurable F)
    (hFK : ∀ t, ‖F t‖ ≤ K) (hEnd : ∀ t, Y ≤ t → F t = F Y) :
    ∃ δ : ℝ, w / (12 * Y) ≤ δ ∧ δ ≤ 2 * w / Y ∧
      (∫ t in Y / 4..Y, ‖F (t + w) - F t‖ ^ 2) ≤
        1728 * ∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2 := by
  let h := w / 6
  let lo := h / (2 * Y)
  let hi := 2 * w / Y
  let e : ℝ → ℝ := fun δ => ∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hLo : 0 < lo := by dsimp [lo]; positivity
  have hLoHi : lo < hi := by
    dsimp [lo, hi, h]
    rw [div_lt_div_iff₀ (by positivity) hY]
    nlinarith
  have hEnonneg (δ : ℝ) : 0 ≤ e δ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hEBd (δ : ℝ) : ‖e δ‖ ≤ (Y - Y / 4) * (2 * K) ^ 2 := by
    dsimp [e]
    rw [mul_comm, ← abs_of_nonneg (show 0 ≤ Y - Y / 4 by linarith)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => ‖F (t + δ * t) - F t‖ ^ 2) (fun t _ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) ((norm_sub_le _ _).trans (by linarith [hFK (t + δ * t), hFK t])) 2
  have heMeas : Measurable e := by
    have heM : Measurable (fun p : ℝ × ℝ => ‖F (p.2 + p.1 * p.2) - F p.2‖ ^ 2) := by fun_prop
    change Measurable (fun δ => ∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2)
    simp_rw [intervalIntegral.integral_of_le (by linarith : Y / 4 ≤ Y)]
    exact heM.stronglyMeasurable.integral_prod_right'.measurable
  have heInt : IntegrableOn e (Ioc lo hi) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top heMeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall hEBd)
  have hVol : volume (Ioc lo hi) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hLoHi)
  obtain ⟨δ, hδ, hMean⟩ := exists_setAverage_le hVol measure_Ioc_lt_top.ne heInt
  have hlo_eq : lo = w / (12 * Y) := by dsimp [lo, h]; ring
  refine ⟨δ, hlo_eq ▸ hδ.1.le, hδ.2, ?_⟩
  have hAvg := fixed_window_average_le (a := Y / 4) (b := Y) (h := h)
    (by positivity) (by linarith) hh (by dsimp [h]; linarith) F hF hFK hEnd
  have hhi_eq : 3 * h / (Y / 4) = hi := by dsimp [h, hi]; field_simp; ring
  rw [hhi_eq] at hAvg
  change h * (∫ t in Y / 4..Y, ‖F (t + h) - F t‖ ^ 2) ≤ 4 * Y * (∫ s in lo..hi, e s) at hAvg
  have hM : (∫ s in lo..hi, e s) ≤ hi * e δ := by
    rw [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le hLoHi.le,
      ← intervalIntegral.integral_of_le hLoHi.le, smul_eq_mul, ← div_eq_inv_mul,
      div_le_iff₀ (sub_pos.mpr hLoHi)] at hMean
    exact hMean.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ hLo.le) (hEnonneg _)).trans_eq
      (mul_comm _ _))
  have hi_eval : 4 * Y * hi = 48 * h := by dsimp [hi,h]; field_simp; ring
  have hsmall : (∫ t in Y / 4..Y, ‖F (t + h) - F t‖ ^ 2) ≤ 48 * e δ := by
    have H := hAvg.trans (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 4 * Y))
    rw [← mul_assoc, hi_eval, mul_comm 48, mul_assoc] at H
    exact (mul_le_mul_iff_right₀ hh).mp H
  have h6 : ((6 : ℕ) : ℝ) * h = w := by dsimp [h]; ring
  have hlong := fixed_window_energy_multiple_le (a := Y / 4) (b := Y) (h := h)
    (by linarith) hh.le F hF hFK hEnd 6
  rw [h6] at hlong
  calc
    _ ≤ _ := hlong
    _ ≤ ((6 : ℕ) : ℝ) ^ 2 * (48 * e δ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by norm_num [e]; ring

/-- P0088 page 6 before display 20. Sum at the squared indices first
or at the square roots first. The two short window sums coincide. -/
private theorem square_pushforward_window (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hS : ∀ m ∈ S, m ^ 2 < N) (t w : ℝ) :
    (∑ n ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w),
      ∑ m ∈ S, if m ^ 2 = n then c m else 0) =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m := by
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmem (m : ℕ) : m ^ 2 ∈ (Finset.range N).filter
      (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w) ↔
        m ^ 2 < N ∧ (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) := by
    simp [Finset.mem_filter, Finset.mem_range, Nat.cast_pow]
  by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w
  · rw [ite_eq_left h, Finset.sum_eq_single (m ^ 2)]
    · simp
    · intro b _ hne
      simp [Ne.symm hne]
    · exact fun hnot => (hnot ((hmem m).mpr ⟨hS m hm, h⟩)).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    apply ite_eq_right
    intro hn'
    subst n
    exact h ((hmem m).mp hn).2

/-- P0088 page 6 before display 20. The fixed floor window on the interior
is controlled by the mean square of one relative window. -/
private theorem finite_square_window_choose_relative (S : Finset ℕ) (c : ℕ → ℂ)
    {Y w : ℝ} (hY : 0 < Y) (hw : 0 < w) (hwY : w ≤ Y)
    (hS : ∀ m ∈ S, (m : ℝ) ^ 2 ≤ Y) :
    ∃ δ : ℝ, w / (12 * Y) ≤ δ ∧ δ ≤ 2 * w / Y ∧
      (∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤
        1728 * ∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2 := by
  let F : ℝ → ℂ := fun t => ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t), c m
  have hF : Measurable F := by
    simp only [F, Finset.sum_filter]
    exact Finset.measurable_sum S (fun m _ => measurable_const.piecewise measurableSet_Ici measurable_const)
  have hFK (t : ℝ) : ‖F t‖ ≤ ∑ m ∈ S, ‖c m‖ := by
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  have hEnd (t : ℝ) (ht : Y ≤ t) : F t = F Y := by
    have e1 : S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t) = S :=
      Finset.filter_true_of_mem (fun m hm => (hS m hm).trans ht)
    have e2 : S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y) = S := Finset.filter_true_of_mem hS
    simp [F, e1, e2]
  have hsub {t u : ℝ} (htu : t ≤ u) : F u - F t =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ u), c m := by
    simp only [F, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : (m : ℝ) ^ 2 ≤ t
    · simp [h, h.trans htu, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  obtain ⟨δ, hLo, hHi, h⟩ := choose_relative_window hY hw hwY F hF hFK hEnd
  refine ⟨δ, hLo, hHi, ?_⟩
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ w / (12 * Y)).trans hLo
  convert h using 1
  · exact intervalIntegral.integral_congr (fun t _ => by
      rw [hsub (le_add_of_nonneg_right hw.le)])
  · congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (show Y / 4 ≤ Y by linarith)] at ht
    have htt : t ≤ t + δ * t := le_add_of_nonneg_right (mul_nonneg hδ (by linarith [ht.1]))
    rw [hsub htt]

/-- P0088 page 6 before display 20. Before the lower edge of the square
support the short sum vanishes. On the remaining edge use the square count. -/
private theorem lower_floor_window_energy (S : Finset ℕ) (c : ℕ → ℂ) {Y R w : ℝ}
    (hY : 0 < Y) (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ≤ R)
    (hRoot : Real.sqrt Y ≤ R)
    (hS : ∀ m ∈ S, Real.sqrt Y / 2 ≤ (m : ℝ)) (hc : ∀ m ∈ S, ‖c m‖ ≤ 3) :
    (∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤
      81 * R ^ 3 / Y := by
  let E := fun t : ℝ => ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  have low (m : ℕ) (hm : m ∈ S) : Y / 4 ≤ (m : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg Y) (by norm_num)) (hS m hm) 2
    rw [div_pow, Real.sq_sqrt hY.le] at hh
    norm_num at hh
    exact hh
  have hf : (∫ t in -w..Y / 4 - w, E t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -w) (b := Y / 4 - w)]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le (by linarith : -w ≤ Y / 4 - w)] at ht
    have hEmpty : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hm hm'
      linarith [low m hm, ht.2, hm'.2]
    simp [E, hEmpty]
  have hd := intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable S c w (-w) (Y / 4 - w))
    (short_sum_sq_intervalIntegrable S c w (Y / 4 - w) (Y / 4))
  change (∫ t in -w..Y / 4 - w, E t) + (∫ t in Y / 4 - w..Y / 4, E t) =
    ∫ t in -w..Y / 4, E t at hd
  rw [hf, zero_add] at hd
  change (∫ t in -w..Y / 4, E t) ≤ _
  rw [← hd]
  refine (square_lower_edge S c hY hw (by norm_num) hS hc).trans ?_
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have h1 : 1 ≤ R / Real.sqrt Y := (le_div_iff₀ hs).mpr (by simpa using hRoot)
  have hdR : w / Real.sqrt Y ≤ R / Real.sqrt Y := div_le_div_of_nonneg_right hwR hs.le
  have htop : (w / Real.sqrt Y + 2) * 3 ≤ 9 * (R / Real.sqrt Y) := by linarith
  calc
    _ ≤ R * (9 * (R / Real.sqrt Y)) ^ 2 :=
      mul_le_mul hwR (pow_le_pow_left₀ (by positivity) htop 2) (sq_nonneg _) hR.le
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt hY.le]; ring

/-- P0088 page 6 before display 20. After Y every retained squared
frequency lies below the left endpoint of the additive window. -/
private theorem floor_window_cut_top (S : Finset ℕ) (c : ℕ → ℂ) {Y T w s : ℝ}
    (hY : Y ≤ T) (hS : ∀ m ∈ S, (m : ℝ) ^ 2 ≤ Y) :
    (∫ t in s..T, ‖∑ m ∈ S.filter
       (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) =
    ∫ t in s..Y, ‖∑ m ∈ S.filter
       (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2 := by
  let E := fun t : ℝ => ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  have hz : (∫ t in Y..T, E t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := Y) (b := T)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hY] at ht
    have hEmpty : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hm hm'
      linarith [hS m hm, ht.1, hm'.1]
    simp [E, hEmpty]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable S c w s Y) (short_sum_sq_intervalIntegrable S c w Y T)
  change (∫ t in s..Y, E t) + (∫ t in Y..T, E t) = ∫ t in s..T, E t at h
  rw [hz, add_zero] at h
  exact h.symm

/-- P0088 page 4 display 14 and page 6 before display 20. The floor of
qQ over two is comparable to qQ, and qQ exceeds the square root scale. -/
private theorem floor_square_block_ranges (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      let Y := windowY X ε
      let R := (q : ℝ) * (H / Real.log X ^ B)
      let w : ℝ := ⌊R / 2⌋₊
      0 < Y ∧ Real.sqrt Y ≤ R ∧ 0 < w ∧ R / 4 ≤ w ∧ w ≤ R / 2 ∧ R ≤ Y := by
  obtain ⟨X1, hX13, hroot⟩ := Task628.block_root_eventually (5 * B / 4) ε hε
  refine ⟨max 16 X1, ?_⟩
  intro X H hX hlo hhi q hq hqP
  dsimp only
  have hX1 : X1 ≤ X := (le_max_right _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := hX13.trans hX1
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr
      (Real.exp_one_lt_three.le.trans hX3)
  have hL : 0 < Real.log X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hH : 0 < H := (mul_pos (Real.rpow_pos_of_pos hXpos _) (zpow_pos hP _)).trans_le hlo
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hPinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_rpow hL1 hB.le))
  have hRH : R ≤ H := by
    dsimp [R]
    rw [← mul_div_assoc, div_le_iff₀ hP]
    exact (mul_le_mul_of_nonneg_right hqP hH.le).trans_eq (mul_comm P H)
  have hRY : R ≤ Y := (hRH.trans hhi).trans
    ((mul_le_mul_of_nonneg_left hPinv hY.le).trans_eq (mul_one _))
  have hLog : (Real.log X ^ (5 * B / 4)) ^ (-4 : ℤ) * P = P ^ (-4 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL.le, ← Real.rpow_intCast,
      ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    push_cast
    congr 1
    ring
  have hRoot : Real.sqrt Y ≤ R := by
    have h := hroot X (H / P) hX1 (by
      rw [le_div_iff₀ hP, mul_assoc, hLog]
      exact hlo)
    exact h.trans ((one_mul (H / P)).symm ▸ mul_le_mul_of_nonneg_right hq' (div_pos hH hP).le)
  have hY4 : 4 ≤ Y := by
    have h1 := Real.sqrt_le_sqrt hX16
    rw [show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hR2 : 2 ≤ R := by
    have h := Real.sqrt_le_sqrt hY4
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    exact h.trans hRoot
  have hf := Prep1122KLGallagherCut.half_le_floor_of_one_le (show 1 ≤ R / 2 by linarith)
  have hRf : R / 4 ≤ (⌊R / 2⌋₊ : ℝ) := by linarith
  exact ⟨hY, hRoot, by linarith, hRf, Nat.floor_le (by linarith), hRY⟩

/-- P0088 page 6 before display 20. The pushforward of bounded square
coefficients obeys the integral form of the Saffari and Vaughan device. -/
theorem sv_device_integral_form_clean : type_of% @Prep1122KLGallagherCut.sv_device_integral_form := by
  intro B hB ε hε hε'
  obtain ⟨X1, hGeom⟩ := floor_square_block_ranges B ε hB hε
  obtain ⟨X2, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hε'
  refine ⟨3888, 1 / 48, max X1 X2, by norm_num, by norm_num, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℝ := ⌊R / 2⌋₊
  let N : ℕ := ⌊Y⌋₊ + 1
  let S := squareWindow Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
  obtain ⟨hY, hRoot, hw, hRw, hwR, hRY⟩ :=
    hGeom X H ((le_max_left _ _).trans hX) hlo hhi q hq hqP
  change 0 < Y at hY
  change Real.sqrt Y ≤ R at hRoot
  change 0 < w at hw
  change R / 4 ≤ w at hRw
  change w ≤ R / 2 at hwR
  change R ≤ Y at hRY
  have hR : 0 < R := by linarith
  have hS (m : ℕ) (hm : m ∈ S) : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨hm'.1, le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2) (Real.sq_sqrt hY.le).le⟩
  have hN : Y ≤ (N : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hSN (m : ℕ) (hm : m ∈ S) : m ^ 2 < N := by
    exact Nat.lt_succ_of_le (Nat.le_floor (by simpa only [Nat.cast_pow] using (hS m hm).2))
  obtain ⟨δ, hδ1, hδ2, hI⟩ := finite_square_window_choose_relative S c hY hw
    (by linarith) (fun m hm => (hS m hm).2)
  have hA : (1 / 48 : ℝ) * R / Y ≤ δ := by
    have hh : (1 / 48 : ℝ) * R / Y ≤ w / (12 * Y) := by
      rw [div_le_div_iff₀ hY (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hRw) hY.le]
    exact hh.trans hδ1
  have hB' : δ ≤ R / Y := hδ2.trans (div_le_div_of_nonneg_right (by linarith) hY.le)
  refine ⟨δ, hA, hB', ?_⟩
  let E := fun t : ℝ => ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  let I := ∫ t in Y / 4..Y, ‖roughDefect χ Y P δ t‖ ^ 2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  change (∫ t in -w..(N : ℝ), ‖∑ n ∈ (Finset.range N).filter
    (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w), ∑ m ∈ S, if m ^ 2 = n then c m else 0‖ ^ 2) ≤
      3888 * (I + δ * R ^ 2)
  simp_rw [square_pushforward_window S c N hSN]
  change (∫ t in -w..(N : ℝ), E t) ≤ _
  rw [floor_window_cut_top S c hN (fun m hm => (hS m hm).2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable S c w (-w) (Y / 4))
    (short_sum_sq_intervalIntegrable S c w (Y / 4) Y)]
  have hEdge := lower_floor_window_energy S c hY hR hw.le (by linarith) hRoot
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X ((le_max_right _ _).trans hX) χ m hm)
  have hErr : 81 * R ^ 3 / Y ≤ 3888 * (δ * R ^ 2) := by
    convert mul_le_mul_of_nonneg_right hA (show 0 ≤ 3888 * R ^ 2 by positivity) using 1 <;> ring
  have hIn : (∫ t in Y / 4..Y, E t) ≤ 1728 * I := hI
  change (∫ t in -w..Y / 4, E t) + (∫ t in Y / 4..Y, E t) ≤ _
  linarith

/-- P0088 page 6 before display 20. The fixed floor window has at
least one quarter of qQ. Its Gallagher normalization is at most four pi
squared over qQ squared. -/
private theorem floor_window_normalization_le {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hRw : R / 4 ≤ w) : (π / (2 * w)) ^ 2 ≤ 4 * π ^ 2 / R ^ 2 := by
  have h := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity : 0 < R / 2)
    (show R / 2 ≤ 2 * w by linarith)
  calc
    _ ≤ (π / (R / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by field_simp; ring

/-- P0088 page 6 before display 20. The real integral form gives the
exact discrete Gallagher window statement on main. -/
theorem saffari_vaughan_device_clean : type_of% @Prep1122KLGallagherCut.saffari_vaughan_device := by
  intro B hB ε hε hε'
  obtain ⟨C, k, X1, hC, hk, hIntegral⟩ := sv_device_integral_form_clean B hB ε hε hε'
  obtain ⟨X2, hGeom⟩ := floor_square_block_ranges B ε hB hε
  refine ⟨4 * π ^ 2 * C, k, max X1 X2, by positivity, hk, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  obtain ⟨δ, hδ1, hδ2, hδ⟩ := hIntegral X H ((le_max_left _ _).trans hX) hlo hhi q hq hqP χ
  refine ⟨δ, hδ1, hδ2, ?_⟩
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℕ := ⌊R / 2⌋₊
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let a : ℕ → ℂ := fun n => ∑ m ∈ squareWindow Y, if m ^ 2 = n then
    roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0) else 0
  let I := ∫ t in Y / 4..Y, ‖roughDefect χ Y P δ t‖ ^ 2
  let E := ∑ j ∈ Finset.range (⌊Y⌋₊ + 1 + w), ‖LeanLab.PNTPort.Gallagher.win a (⌊Y⌋₊ + 1) w j‖ ^ 2
  change (π / (2 * (w : ℝ))) ^ 2 * E ≤ 4 * π ^ 2 * C * (R ^ (-2 : ℤ) * I + δ)
  obtain ⟨hY, hRoot, hw, hRw, _, _⟩ := hGeom X H ((le_max_right _ _).trans hX) hlo hhi q hq hqP
  change Real.sqrt Y ≤ R at hRoot
  have hR : 0 < R := (Real.sqrt_pos.mpr hY).trans_le hRoot
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : E ≤ C * (I + δ * R ^ 2) := by
    dsimp only [E]
    rw [Prep1122KLGallagherCut.win_sum_eq_integral]
    exact hδ
  calc
    _ ≤ (4 * π ^ 2 / R ^ 2) * E :=
      mul_le_mul_of_nonneg_right (floor_window_normalization_le hR hw hRw) hE0
    _ ≤ (4 * π ^ 2 / R ^ 2) * (C * (I + δ * R ^ 2)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by rw [zpow_neg, zpow_ofNat]; field_simp

/-- P0088 page 6 before display 20. The normalized edge contribution
is at most a constant times qQ over Y. This has the old edge leaf type. -/
theorem edge_window_bound_clean : type_of% @Split1122KLSaffariVaughan.edge_window_bound := by
  intro B hB ε hε hε'
  obtain ⟨X1, hGeom⟩ := floor_square_block_ranges B ε hB hε
  obtain ⟨X2, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hε'
  refine ⟨324 * π ^ 2, max X1 X2, by positivity, ?_⟩
  intro X H hX hlo hhi q hq hqP χ Y' R' L' a' hYeq hReq hLeq haeq
  subst Y' R' L' a'
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℝ := ⌊R / 2⌋₊
  let N : ℕ := ⌊Y⌋₊ + 1
  let S := squareWindow Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
  obtain ⟨hY, hRoot, hw, hRw, hwR, _⟩ := hGeom X H ((le_max_left _ _).trans hX) hlo hhi q hq hqP
  change 0 < Y at hY
  change Real.sqrt Y ≤ R at hRoot
  change 0 < w at hw
  change w ≤ R / 2 at hwR
  have hR : 0 < R := (Real.sqrt_pos.mpr hY).trans_le hRoot
  have hS (m : ℕ) (hm : m ∈ S) : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨hm'.1, le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2) (Real.sq_sqrt hY.le).le⟩
  have hSN (m : ℕ) (hm : m ∈ S) : m ^ 2 < N := by
    exact Nat.lt_succ_of_le (Nat.le_floor (by simpa only [Nat.cast_pow] using (hS m hm).2))
  change (π / (2 * w)) ^ 2 * (∫ t in -w..(Y / 4), ‖∑ n ∈ (Finset.range N).filter
    (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w), ∑ m ∈ S, if m ^ 2 = n then c m else 0‖ ^ 2) ≤
      324 * π ^ 2 * (R / Y)
  simp_rw [square_pushforward_window S c N hSN]
  let E := ∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  change (π / (2 * w)) ^ 2 * E ≤ _
  have hE := lower_floor_window_energy S c hY hR hw.le (by linarith) hRoot
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X ((le_max_right _ _).trans hX) χ m hm)
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (4 * π ^ 2 / R ^ 2) * E :=
      mul_le_mul_of_nonneg_right (floor_window_normalization_le hR hw hRw) hE0
    _ ≤ (4 * π ^ 2 / R ^ 2) * (81 * R ^ 3 / Y) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

/-- P0088 page 6 before display 20 and Saffari and Vaughan page 25.
One relative window controls the discrete additive window on the interior. -/
theorem saffari_vaughan_average_clean : type_of% @Split1122KLSaffariVaughan.saffari_vaughan_average := by
  intro B hB ε hε _
  obtain ⟨X1, hGeom⟩ := floor_square_block_ranges B ε hB hε
  refine ⟨1728, 1 / 48, X1, by norm_num, by norm_num, ?_⟩
  intro X H hX hlo hhi q hq hqP χ Y' R' L' a' hYeq hReq hLeq haeq
  subst Y' R' L' a'
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℝ := ⌊R / 2⌋₊
  let N : ℕ := ⌊Y⌋₊ + 1
  let S := squareWindow Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
  obtain ⟨hY, hRoot, hw, hRw, hwR, hRY⟩ := hGeom X H hX hlo hhi q hq hqP
  change 0 < Y at hY
  change Real.sqrt Y ≤ R at hRoot
  change 0 < w at hw
  change R / 4 ≤ w at hRw
  change w ≤ R / 2 at hwR
  change R ≤ Y at hRY
  have hR : 0 < R := (Real.sqrt_pos.mpr hY).trans_le hRoot
  have hS (m : ℕ) (hm : m ∈ S) : (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2).trans (Real.sq_sqrt hY.le).le
  have hN : Y ≤ (N : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hSN (m : ℕ) (hm : m ∈ S) : m ^ 2 < N := by
    exact Nat.lt_succ_of_le (Nat.le_floor (by simpa only [Nat.cast_pow] using hS m hm))
  obtain ⟨δ, hδ1, hδ2, hI⟩ := finite_square_window_choose_relative S c hY hw (by linarith) hS
  have hA : (1 / 48 : ℝ) * R / Y ≤ δ := by
    have hh : (1 / 48 : ℝ) * R / Y ≤ w / (12 * Y) := by
      rw [div_le_div_iff₀ hY (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hRw) hY.le]
    exact hh.trans hδ1
  have hB' : δ ≤ R / Y := hδ2.trans (div_le_div_of_nonneg_right (by linarith) hY.le)
  refine ⟨δ, hA, hB', ?_⟩
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ w / (12 * Y)).trans hδ1
  change (∫ t in Y / 4..(N : ℝ), ‖∑ n ∈ (Finset.range N).filter
    (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w), ∑ m ∈ S, if m ^ 2 = n then c m else 0‖ ^ 2) ≤ _
  simp_rw [square_pushforward_window S c N hSN]
  rw [floor_window_cut_top S c hN hS]
  exact hI.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

#print axioms floor_square_block_ranges
#print axioms floor_window_normalization_le
#print axioms choose_relative_window
#print axioms square_pushforward_window
#print axioms finite_square_window_choose_relative
#print axioms lower_floor_window_energy
#print axioms floor_window_cut_top

end LeanLab.KumchevLiu2007.BlockSplit628
