import LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

namespace LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- A natural floor of a real y at least one is at least y/2. -/
private theorem half_le_floor_of_one_le_kl {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    have : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr hy
    exact_mod_cast this
  have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  linarith

/-- Saffari and Vaughan page 25 display 6.21. Select one relative window
that dominates the average, then subdivide the desired fixed window. -/
private theorem choose_relative_window_kl {Y w K : ℝ} (hY : 0 < Y)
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
  have heInt : IntegrableOn e (Set.Ioc lo hi) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top heMeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall hEBd)
  have hVol : volume (Set.Ioc lo hi) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hLoHi)
  obtain ⟨δ, hδ, hMean⟩ := exists_setAverage_le hVol measure_Ioc_lt_top.ne heInt
  have hlo_eq : lo = w / (12 * Y) := by dsimp [lo, h]; ring
  refine ⟨δ, hlo_eq ▸ hδ.1.le, hδ.2, ?_⟩
  have hAvg := LeanLab.KumchevLiu2007.BlockSplit628.fixed_window_average_le (a := Y / 4) (b := Y) (h := h)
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
  have hlong := LeanLab.KumchevLiu2007.BlockSplit628.fixed_window_energy_multiple_le (a := Y / 4) (b := Y) (h := h)
    (by linarith) hh.le F hF hFK hEnd 6
  rw [h6] at hlong
  calc
    _ ≤ _ := hlong
    _ ≤ ((6 : ℕ) : ℝ) ^ 2 * (48 * e δ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by norm_num [e]; ring

/-- LEAF: In the block range, choose a threshold after which the square scale is positive,
the floor window length is positive and comparable to R, and R lies between the square-root
scale and Y. This is the parameter-estimate step of the proof. -/
theorem floor_square_block_ranges_for_average (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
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
  have hf := half_le_floor_of_one_le_kl (show 1 ≤ R / 2 by linarith)
  have hRf : R / 4 ≤ (⌊R / 2⌋₊ : ℝ) := by linarith
  exact ⟨hY, hRoot, by linarith, hRf, Nat.floor_le (by linarith), hRY⟩

/-- LEAF: Average a finite square-indexed prefix over relative lengths and choose one length
whose relative-window energy dominates the fixed real window energy with factor 1728. This
is the relative-window averaging step of the proof. -/
theorem finite_square_window_choose_relative_for_average (S : Finset ℕ) (c : ℕ → ℂ)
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
  obtain ⟨δ, hLo, hHi, h⟩ := choose_relative_window_kl hY hw hwY F hF hFK hEnd
  refine ⟨δ, hLo, hHi, ?_⟩
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ w / (12 * Y)).trans hLo
  convert h using 1
  · exact intervalIntegral.integral_congr (fun t _ => by
      rw [hsub (le_add_of_nonneg_right hw.le)])
  · congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (show Y / 4 ≤ Y by linarith)] at ht
    have htt : t ≤ t + δ * t := le_add_of_nonneg_right (mul_nonneg hδ (by linarith [ht.1]))
    rw [hsub htt]

/-- LEAF: Rewrite a finite additive window sum over square indices as the corresponding sum
over square roots. This is the finite pushforward identity used before integration. -/
theorem square_pushforward_window_for_average (S : Finset ℕ) (c : ℕ → ℂ)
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

/-- LEAF: Remove the part of the integration interval above Y, where every square-supported
window sum is empty. This is the upper-endpoint truncation identity of the proof. -/
theorem floor_window_cut_top_for_average (S : Finset ℕ) (c : ℕ → ℂ) {Y T w s : ℝ}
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
    rw [Set.uIcc_of_le hY] at ht
    have hEmpty : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hm hm'
      linarith [hS m hm, ht.1, hm'.1]
    simp [E, hEmpty]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c w s Y)
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c w Y T)
  change (∫ t in s..Y, E t) + (∫ t in Y..T, E t) = ∫ t in s..T, E t at h
  rw [hz, add_zero] at h
  exact h.symm

theorem saffari_vaughan_average_split : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C c X0 : ℝ, 0 < C ∧ 0 < c ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, ∀ (Y R : ℝ) (L : ℕ) (a : ℕ → ℂ), Y = windowY X ε → R = (q : ℝ) * (H / Real.log X ^ B) → L = ⌊R / 2⌋₊ → a = (fun n => ∑ m ∈ squareWindow Y, if m ^ 2 = n then (roughWeight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m - (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)) else 0) → ∃ δ : ℝ, c * R / Y ≤ δ ∧ δ ≤ R / Y ∧ (∫ x in (Y / 4)..((⌊Y⌋₊ + 1 : ℕ) : ℝ), ‖∑ n ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2) ≤ C * ((∫ t in Y / 4..Y, ‖roughDefect χ Y (Real.log X ^ B) δ t‖ ^ 2) + R ^ 2 * δ) := by
  intro B hB ε hε _
  obtain ⟨X1, hGeom⟩ := floor_square_block_ranges_for_average B ε hB hε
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
  let c : ℕ → ℂ := fun m =>
    roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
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
  obtain ⟨δ, hδ1, hδ2, hI⟩ :=
    finite_square_window_choose_relative_for_average S c hY hw (by linarith) hS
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
  simp_rw [square_pushforward_window_for_average S c N hSN]
  rw [floor_window_cut_top_for_average S c hN hS]
  exact hI.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

#print axioms saffari_vaughan_average_split

end LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan
