import LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

namespace LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF The large-parameter range step makes the window positive, puts its square
root below R, and sandwiches the floor length between fixed multiples of R. -/
theorem edge_square_block_ranges (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      let Y := windowY X ε
      let R := (q : ℝ) * (H / Real.log X ^ B)
      let w : ℝ := ⌊R / 2⌋₊
      0 < Y ∧ Real.sqrt Y ≤ R ∧ 0 < w ∧ R / 4 ≤ w ∧ w ≤ R / 2 ∧ R ≤ Y := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (5 * B)
    (by linarith : (0 : ℝ) < 7 / 72 + 3 / 4 * ε)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Xa, hXa⟩ := Filter.eventually_atTop.mp (hlog.and
    (Filter.eventually_ge_atTop (Real.exp 1)))
  obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.Prep1122KLGallagherCut.eventually_big B)
  refine ⟨max Xa Xb, fun X H hX hlo hhi q hq hqP => ?_⟩
  obtain ⟨hlit, hXe⟩ := hXa X (le_trans (le_max_left _ _) hX)
  obtain ⟨hX1, hL1, hbig⟩ := hXb X (le_trans (le_max_right _ _) hX)
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have h1X : (1 : ℝ) < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hXe
  have hLpos : 0 < Real.log X := Real.log_pos h1X
  set P := Real.log X ^ B with hPdef
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hP1 : (1 : ℝ) ≤ P := Real.one_le_rpow hL1 hB.le
  have hstrip : Real.log X ^ (5 * B) ≤ X ^ (7 / 72 + 3 / 4 * ε) := by
    have h1 : Real.log X ^ (5 * B) ≤ (1 / 2 : ℝ) * X ^ (7 / 72 + 3 / 4 * ε) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
        abs_of_nonneg (Real.rpow_nonneg hX0.le _)] using hlit
    have hnn2 : 0 ≤ X ^ (7 / 72 + 3 / 4 * ε) := Real.rpow_nonneg hX0.le _
    linarith
  have hP5 : P ^ 5 ≤ X ^ (7 / 72 + 3 / 4 * ε) := by
    have h1 : P ^ 5 = Real.log X ^ (B * 5) := by
      rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      norm_num
    rw [h1]
    have h2 : B * 5 = 5 * B := by ring
    rw [h2]
    exact hstrip
  have hX7 : X ^ (7 / 18 : ℝ) ≤ X ^ (7 / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP2 : 2 * P ^ 2 ≤ H := by
    have hb : 2 * P ^ 2 * P ^ 4 ≤ X ^ (7 / 18 + ε) := by
      have he : 2 * P ^ 2 * P ^ 4 = 2 * P ^ 6 := by ring
      rw [he]
      linarith
    have hp4 : 0 < P ^ 4 := by positivity
    calc 2 * P ^ 2 = 2 * P ^ 2 * P ^ 4 * (P ^ 4)⁻¹ := by field_simp
      _ ≤ X ^ (7 / 18 + ε) * (P ^ 4)⁻¹ := by gcongr
      _ = X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) := by rw [zpow_neg]; norm_cast
      _ ≤ H := hlo
  have hHpos : 0 < H := lt_of_lt_of_le (by nlinarith) hP2
  have hHP0 : 0 ≤ H / P := div_nonneg hHpos.le hPpos.le
  have hR2 : (2 : ℝ) ≤ (q : ℝ) * (H / P) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hHP : 2 * P ≤ H / P := by
      rw [le_div_iff₀ hPpos]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right hq1 hHP0
    linarith
  have hwpos : 0 < ⌊(q : ℝ) * (H / P) / 2⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hwpos' : (0 : ℝ) < ((⌊(q : ℝ) * (H / P) / 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hwpos
  have hwle' : ⌊(q : ℝ) * (H / P) / 2⌋₊ ≤ (q : ℝ) * (H / P) / 2 :=
    Nat.floor_le (by linarith)
  have hw4 : (q : ℝ) * (H / P) / 4 ≤ ⌊(q : ℝ) * (H / P) / 2⌋₊ := by
    have h1' : (q : ℝ) * (H / P) / 2 < (⌊(q : ℝ) * (H / P) / 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2' : (1 : ℝ) ≤ (⌊(q : ℝ) * (H / P) / 2⌋₊ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hwpos
    linarith
  have hsqrt : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    have hexp : (7 / 12 + ε / 2) * (1 / 2) = 7 / 24 + ε / 4 := by ring
    simp only [windowY]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le, hexp]
  have hzp5 : P ^ (-5 : ℤ) = (P ^ 5)⁻¹ := by rw [zpow_neg]; norm_cast
  have hzp4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hstep : X ^ (7 / 24 + ε / 4) ≤ X ^ (7 / 18 + ε) * P ^ (-5 : ℤ) := by
    have hP5pos : 0 < P ^ 5 := lt_of_lt_of_le zero_lt_one (one_le_pow₀ hP1)
    have hinv : X ^ (-(7 / 72 + 3 / 4 * ε)) ≤ P ^ (-5 : ℤ) := by
      rw [Real.rpow_neg hX0.le, hzp5, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hP5pos hP5
    calc X ^ (7 / 24 + ε / 4)
        = X ^ ((7 / 18 + ε) + -(7 / 72 + 3 / 4 * ε)) := by
          congr 1
          ring
      _ = X ^ (7 / 18 + ε) * X ^ (-(7 / 72 + 3 / 4 * ε)) := by
          rw [Real.rpow_add hX0]
      _ ≤ X ^ (7 / 18 + ε) * P ^ (-5 : ℤ) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hX0.le _)
  have hRsqrt : Real.sqrt (windowY X ε) ≤ (q : ℝ) * (H / P) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : X ^ (7 / 18 + ε) * P ^ (-5 : ℤ) ≤ H / P := by
      rw [le_div_iff₀ hPpos]
      have h5 : X ^ (7 / 18 + ε) * P ^ (-5 : ℤ) * P = X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) := by
        rw [hzp5, hzp4]
        have hPne : P ≠ 0 := hPpos.ne'
        field_simp
      rw [h5]
      exact hlo
    calc Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := hsqrt
      _ ≤ X ^ (7 / 18 + ε) * P ^ (-5 : ℤ) := hstep
      _ ≤ H / P := h2
      _ ≤ (q : ℝ) * (H / P) := by
            linarith [mul_le_mul_of_nonneg_right hq1 hHP0]
  have hRY : (q : ℝ) * (H / P) ≤ windowY X ε := by
    have h3 : (q : ℝ) * (H / P) ≤ P * (H / P) := mul_le_mul_of_nonneg_right hqP hHP0
    have h4 : P * (H / P) = H := mul_div_cancel₀ _ hPpos.ne'
    have h5 : P ^ (-4 : ℤ) ≤ 1 := by
      rw [hzp4, inv_eq_one_div]
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ hP1)
    have hYpos : 0 ≤ windowY X ε := le_of_lt (Real.rpow_pos_of_pos hX0 _)
    calc (q : ℝ) * (H / P) ≤ P * (H / P) := h3
      _ = H := h4
      _ ≤ windowY X ε * P ^ (-4 : ℤ) := hhi
      _ ≤ windowY X ε * 1 := mul_le_mul_of_nonneg_left h5 hYpos
      _ = windowY X ε := by ring
  exact ⟨Real.rpow_pos_of_pos hX0 _, hRsqrt, hwpos', hw4, hwle', hRY⟩

/-- PROVED in BlockSplit628 and transplanted here: for e at most z0 at most sqrt u, the
integral of 1/(t log t log(u/t)) over [z0, sqrt u] is at most 1/log z0. -/
private theorem f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  set L := Real.log z0
  set M := Real.log (Real.sqrt u)
  have hLM : 0 < L * M := by nlinarith
  have hpt : ∀ t ∈ Set.Icc z0 (Real.sqrt u),
      1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (L * M) * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    have h1 : L ≤ Real.log t := Real.log_le_log hz0 ht.1
    have hut : Real.sqrt u ≤ u / t := by
      rw [le_div_iff₀ ht0]
      have hs := Real.mul_self_sqrt hu.le
      nlinarith [ht.2]
    have h2 : M ≤ Real.log (u / t) := Real.log_le_log hsu hut
    have hk : t * L * M ≤ t * Real.log t * Real.log (u / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) h2 (by linarith)
        (mul_nonneg ht0.le (by linarith))
    calc 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (t * L * M) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) hk
      _ = 1 / (L * M) * (1 / t) := by field_simp
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (L * M) * (1 / t)) MeasureTheory.volume
      z0 (Real.sqrt u) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hzu] at hx
    exact ne_of_gt (lt_of_lt_of_le hz0 hx.1)
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) ≤ 1 / L := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hLM (by linarith)]
    nlinarith
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg zero_le_one (by linarith)

/-- PROVED in BlockSplit628 and transplanted here: for e at most z0 at most sqrt u,
f2Weight z0 u is at most 2. -/
private theorem f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    f2Weight z0 u ≤ 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  have h1 : 1 / Real.log u ≤ 1 := by rw [div_le_one (by linarith)]; exact hlu
  have h2 : 1 / Real.log z0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
  have h3 := f2_integral_le z0 u hz hzu
  unfold f2Weight
  linarith

/-- PROVED in BlockSplit628 and transplanted here: for e at most z0 at most sqrt u,
f2Weight z0 u is nonnegative. -/
private theorem f2Weight_nonneg (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    0 ≤ f2Weight z0 u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  unfold f2Weight
  refine add_nonneg (div_nonneg zero_le_one (by linarith)) ?_
  refine intervalIntegral.integral_nonneg hzu (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
  have h1 : 1 ≤ Real.log t := hL.trans (Real.log_le_log hz0 ht.1)
  have hut : Real.sqrt u ≤ u / t := by
    rw [le_div_iff₀ ht0]
    have hs := Real.mul_self_sqrt hu.le
    nlinarith [ht.2]
  have h2 : 1 ≤ Real.log (u / t) := (hL.trans hM).trans (Real.log_le_log hsu hut)
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))

/-- PROVED in BlockSplit628 and transplanted here: |f2Weight z0 u| at most 2 for e at
most z0 at most sqrt u. -/
private theorem abs_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    |f2Weight z0 u| ≤ 2 := by
  rw [abs_of_nonneg (f2Weight_nonneg z0 u hz hzu)]
  exact f2Weight_le_two z0 u hz hzu

/-- PROVED in BlockSplit628 and transplanted here: P0088 page 7, the display before 27,
range check of z0 for the square window. For m2 in [sqrt Y / 2, sqrt Y) one has
sqrt m2 at least Y^(1/4)/sqrt 2, so e at most z0 = Y^(1/4) P^(-2) at most sqrt m2 once
P^2 at least sqrt 2 and Y^(1/4) at least e P^2, true for large X. -/
private theorem f2_ranges :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ m2 ∈ squareWindow (windowY X ε),
        Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ Real.sqrt (m2 : ℝ) := by
  intro B hB ε hε hε'
  have h1 := (isLittleO_log_rpow_rpow_atTop (B * 2) (by norm_num : (0:ℝ) < 7 / 48)).bound
    (by norm_num : (0:ℝ) < 1 / 3)
  have h2 := (tendsto_rpow_atTop hB).eventually_ge_atTop 2
  have h3 := Real.tendsto_log_atTop.eventually (h2)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 (h1.and h3)
  refine ⟨max X1 3, fun X hX m2 hm2 => ?_⟩
  obtain ⟨hA, hP2⟩ := hX1 X (le_trans (le_max_left _ _) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hlog _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP2' : (2 : ℝ) ≤ P := hP2
  have hz : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    rw [zpow_neg]; simp [div_eq_mul_inv]
  have hPsq : P ^ 2 = Real.log X ^ (B * 2) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hY4 : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hA
  have hY4nn : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY.le _
  rw [hz]
  constructor
  · rw [le_div_iff₀ (by positivity), hPsq]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hl0 : 0 ≤ Real.log X ^ (B * 2) := Real.rpow_nonneg hlog.le _
    nlinarith
  · have hm : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.1 hm2).2.1
    have hsq : Real.sqrt Y = (Y ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
    have hlhs : 0 ≤ Y ^ (1 / 4 : ℝ) / P ^ 2 := by positivity
    rw [Real.le_sqrt hlhs (by positivity : (0:ℝ) ≤ m2)]
    have hP4 : (4 : ℝ) ≤ P ^ 2 := by nlinarith
    rw [div_pow]
    have hden : 0 < (P ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have h16 : 16 ≤ (P ^ 2) ^ 2 := by nlinarith
    rw [hsq] at hm
    have hm0 : 0 ≤ (m2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 hm0]

/-- LEAF The coefficient step bounds every corrected square coefficient by three
once X is beyond a threshold depending on the two parameters. -/
theorem edge_square_coefficients_bounded (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) : ∃ X0 : ℝ, ∀ X ≥ X0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε),
        ‖roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
          (if χ = 1 then ((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
            (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
  obtain ⟨X0, hX0⟩ := f2_ranges B hB ε hε hε'
  refine ⟨X0, ?_⟩
  intro X hX q χ m hm
  obtain ⟨h1, h2⟩ := hX0 X hX m hm
  let z := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
  have hrough : ‖roughWeight z m * χ m‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (roughWeight_norm_le_one z m) (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hf2 : ‖(if χ = 1 then (f2Weight z m : ℂ) else 0)‖ ≤ 2 := by
    split_ifs
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_f2Weight_le_two z m h1 h2
    · simp
  exact (norm_sub_le _ _).trans (by linarith)

/-- LEAF The reindexing step converts a sum over squared indices in a window into
a filtered sum over their square roots. -/
theorem edge_square_pushforward_window (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hS : ∀ m ∈ S, m ^ 2 < N) (t w : ℝ) :
    (∑ n ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w),
      ∑ m ∈ S, if m ^ 2 = n then c m else 0) =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m := by
  have hmemiff : ∀ m ∈ S,
      (m ^ 2 ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w)) ↔
        (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩
      have h1' : t < (m : ℝ) ^ 2 := by simpa only [Nat.cast_pow] using h1
      have h2' : (m : ℝ) ^ 2 ≤ t + w := by simpa only [Nat.cast_pow] using h2
      exact ⟨h1', h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : t < ↑(m ^ 2) := by simpa only [← Nat.cast_pow] using h1
      have h2' : ↑(m ^ 2) ≤ t + w := by simpa only [← Nat.cast_pow] using h2
      exact ⟨hS m hm, h1', h2'⟩
  have hRf : (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m)
      = ∑ m ∈ S, (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w then c m else 0) :=
    Finset.sum_filter _ _
  rw [hRf, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  by_cases hA : m ^ 2 ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w)
  · rw [Finset.sum_eq_single_of_mem (m ^ 2) hA (fun n hn hne => if_neg (Ne.symm hne))]
    simp [(hmemiff m hm).symm, hA]
  · have h1 : ∑ n ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w),
      (if m ^ 2 = n then c m else 0) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      by_cases hcon : m ^ 2 = n
      · exact absurd (show m ^ 2 ∈ (Finset.range N).filter
          (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w) from by rw [hcon]; exact hn) hA
      · exact if_neg hcon
    rw [h1]
    simp [(hmemiff m hm).symm, hA]

/-- LEAF The lower-edge estimate splits off the vanishing initial interval and
bounds the remaining window energy by a cubic power of R divided by Y. -/
theorem edge_lower_window_energy (S : Finset ℕ) (c : ℕ → ℂ) {Y R w : ℝ}
    (hY : 0 < Y) (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ≤ R)
    (hRoot : Real.sqrt Y ≤ R)
    (hS : ∀ m ∈ S, Real.sqrt Y / 2 ≤ (m : ℝ)) (hc : ∀ m ∈ S, ‖c m‖ ≤ 3) :
    (∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤
      81 * R ^ 3 / Y := by
  have hy0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hsqrt1 : (Real.sqrt Y / 2) ^ 2 = Y / 4 := by
    rw [div_pow, Real.sq_sqrt hY.le]
    norm_num
  -- the window is empty below Y / 4 - w, since every m in S has m ^ 2 at least Y / 4
  have hzero : ∀ t : ℝ, t < Y / 4 - w →
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2 = 0 := by
    intro t ht
    have hempty : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w) = ∅ := by
      ext m
      constructor
      · intro hmem
        obtain ⟨hmemS, h1, h2⟩ := Finset.mem_filter.mp hmem
        have hm := hS m hmemS
        have hsq : Y / 4 ≤ (m : ℝ) ^ 2 := by
          calc Y / 4 = (Real.sqrt Y / 2) ^ 2 := hsqrt1.symm
            _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hm 2
        linarith
      · intro h
        exact absurd h (by simp : m ∉ (∅ : Finset ℕ))
    rw [hempty]
    simp
  -- the squares meeting the window are at least sqrt Y apart, so there are at most
  -- w / sqrt Y + 1 of them
  have hcount : ∀ t : ℝ,
      (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).card ≤
        w / Real.sqrt Y + 1 := by
    intro t
    have hAprops : ∀ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w),
        t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w := fun m hm => (Finset.mem_filter.mp hm).2
    have hAin : ∀ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w),
        m ∈ S := fun m hm => (Finset.mem_filter.mp hm).1
    have hgap : ∀ m1 ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w),
        ∀ m2 ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), m1 < m2 →
          (1 : ℝ) ≤ ((m2 : ℝ) ^ 2 - t) / Real.sqrt Y - ((m1 : ℝ) ^ 2 - t) / Real.sqrt Y := by
      intro m1 hm1 m2 hm2 hlt
      have h1 := hAprops m1 hm1
      have h2 := hAprops m2 hm2
      have hsqdiff : Real.sqrt Y ≤ (m2 : ℝ) ^ 2 - (m1 : ℝ) ^ 2 := by
        have hprod : (m2 : ℝ) ^ 2 - (m1 : ℝ) ^ 2
            = ((m2 : ℝ) - (m1 : ℝ)) * ((m1 : ℝ) + (m2 : ℝ)) := by ring
        have h1' : (1 : ℝ) ≤ (m2 : ℝ) - (m1 : ℝ) := by
          have h3 : (m1 : ℕ) + 1 ≤ m2 := Nat.succ_le_of_lt hlt
          have h5 : (((m1 : ℕ) + 1 : ℕ) : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast h3
          have h4 : (((m1 : ℕ) + 1 : ℕ) : ℝ) = (m1 : ℝ) + 1 := by push_cast; ring
          rw [h4] at h5
          linarith
        have h2' : Real.sqrt Y ≤ (m1 : ℝ) + (m2 : ℝ) := by
          have a1 := hS m1 (hAin m1 hm1)
          have a2 := hS m2 (hAin m2 hm2)
          linarith
        rw [hprod]
        have hkey : (1 : ℝ) * Real.sqrt Y ≤ ((m2 : ℝ) - (m1 : ℝ)) * ((m1 : ℝ) + (m2 : ℝ)) :=
          mul_le_mul h1' h2' (by linarith) (le_trans zero_le_one h1')
        rwa [one_mul] at hkey
      calc (1 : ℝ) ≤ ((m2 : ℝ) ^ 2 - (m1 : ℝ) ^ 2) / Real.sqrt Y := by
            rw [le_div_iff₀ hy0]
            linarith
        _ = ((m2 : ℝ) ^ 2 - t) / Real.sqrt Y - ((m1 : ℝ) ^ 2 - t) / Real.sqrt Y := by ring
    have hmon : ∀ m1 ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w),
        ∀ m2 ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), m1 < m2 →
          Nat.floor (((m1 : ℝ) ^ 2 - t) / Real.sqrt Y) <
            Nat.floor (((m2 : ℝ) ^ 2 - t) / Real.sqrt Y) := by
      intro m1 hm1 m2 hm2 hlt
      have h1 := hgap m1 hm1 m2 hm2 hlt
      have hx0 : 0 ≤ ((m1 : ℝ) ^ 2 - t) / Real.sqrt Y := by
        have h1 := hAprops m1 hm1
        have hpos : 0 ≤ (m1 : ℝ) ^ 2 - t := by linarith
        exact div_nonneg hpos hy0.le
      have hx1 : ((m1 : ℝ) ^ 2 - t) / Real.sqrt Y + 1
          ≤ ((m2 : ℝ) ^ 2 - t) / Real.sqrt Y := by linarith
      have h2 := Nat.floor_le_floor (a := ((m1 : ℝ) ^ 2 - t) / Real.sqrt Y + 1)
        (b := ((m2 : ℝ) ^ 2 - t) / Real.sqrt Y) hx1
      rw [Nat.floor_add_one hx0] at h2
      linarith
    have hinj : Set.InjOn
        (fun m : ℕ => Nat.floor (((m : ℝ) ^ 2 - t) / Real.sqrt Y))
        ↑(S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact absurd hab (ne_of_lt (hmon a ha b hb hlt))
      · exact heq
      · exact absurd hab (ne_of_gt (hmon b hb a ha hgt))
    have hK : (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).card ≤
        Nat.floor (w / Real.sqrt Y) + 1 := by
      have hsub : (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).image
          (fun m : ℕ => Nat.floor (((m : ℝ) ^ 2 - t) / Real.sqrt Y)) ⊆
          Finset.range (Nat.floor (w / Real.sqrt Y) + 1) := by
        intro b hb
        simp only [Finset.mem_image] at hb
        obtain ⟨m, hm, rfl⟩ := hb
        rw [Finset.mem_range]
        refine Nat.lt_succ_of_le ?_
        have h1 := hAprops m hm
        have hle : ((m : ℝ) ^ 2 - t) / Real.sqrt Y ≤ w / Real.sqrt Y := by
          rw [div_le_div_iff_of_pos_right hy0]
          linarith
        exact Nat.floor_le_floor hle
      calc (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).card
          = ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).image
              (fun m : ℕ => Nat.floor (((m : ℝ) ^ 2 - t) / Real.sqrt Y))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Nat.floor (w / Real.sqrt Y) + 1)).card := Finset.card_le_card hsub
        _ = Nat.floor (w / Real.sqrt Y) + 1 := Finset.card_range _
    have h1' : (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).card : ℕ) : ℝ)
        ≤ ((Nat.floor (w / Real.sqrt Y) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hK
    have h2' := Nat.floor_le (div_nonneg hw hy0.le)
    have h3' : ((Nat.floor (w / Real.sqrt Y) + 1 : ℕ) : ℝ)
        = ((Nat.floor (w / Real.sqrt Y) : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h3'] at h1'
    linarith
  -- the pointwise bounds
  have hpt : ∀ t : ℝ,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖
        ≤ 3 * (w / Real.sqrt Y + 1) := by
    intro t
    calc ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖
        ≤ ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), ‖c m‖ :=
          norm_sum_le _ c
      _ ≤ ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), 3 :=
          Finset.sum_le_sum (fun m hm => hc m (Finset.mem_filter.mp hm).1)
      _ = ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w)).card : ℝ) * 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (w / Real.sqrt Y + 1) := by
          linarith [hcount t]
  have hF : ∀ t : ℝ,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
        ≤ 9 * (w / Real.sqrt Y + 1) ^ 2 := by
    intro t
    calc ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
        ≤ (3 * (w / Real.sqrt Y + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2
      _ = 9 * (w / Real.sqrt Y + 1) ^ 2 := by ring
  -- the integral
  by_cases hI : IntervalIntegrable
      (fun t : ℝ => ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) volume (-w) (Y / 4)
  · have hc1 : -(w : ℝ) ≤ Y / 4 - w := by linarith
    have hc2 : Y / 4 - w ≤ Y / 4 := by linarith
    have hI1 : IntervalIntegrable
        (fun t : ℝ => ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2)
        volume (-w) (Y / 4 - w) := by
      refine hI.mono_set ?_
      rw [Set.uIcc_of_le hc1, Set.uIcc_of_le (by linarith : -w ≤ Y / 4)]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hI2 : IntervalIntegrable
        (fun t : ℝ => ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2)
        volume (Y / 4 - w) (Y / 4) := by
      refine hI.mono_set ?_
      rw [Set.uIcc_of_le hc2, Set.uIcc_of_le (by linarith : -w ≤ Y / 4)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have hEq : Set.EqOn
        (fun t : ℝ => ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2)
        (fun _ => (0 : ℝ)) (Set.uIoo (-(w : ℝ)) (Y / 4 - w)) := by
      intro t ht
      rw [Set.uIoo_of_le hc1] at ht
      exact hzero t ht.2
    have hz : ∫ t in (-(w : ℝ))..(Y / 4 - w),
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr_uIoo hEq, intervalIntegral.integral_const]
      simp
    have hclear : (w / Real.sqrt Y + 1) * Real.sqrt Y ≤ 2 * R := by
      rw [add_mul, div_mul_cancel₀ w (ne_of_gt hy0)]
      linarith
    have hsq2 : (w / Real.sqrt Y + 1) ^ 2 ≤ 4 * R ^ 2 / Y := by
      have hnn : 0 ≤ w / Real.sqrt Y + 1 := by positivity
      have h1 : w / Real.sqrt Y + 1 ≤ 2 * R / Real.sqrt Y := by
        rw [le_div_iff₀ hy0]
        exact hclear
      calc (w / Real.sqrt Y + 1) ^ 2 ≤ (2 * R / Real.sqrt Y) ^ 2 :=
            pow_le_pow_left₀ hnn h1 2
        _ = (2 * R) ^ 2 / (Real.sqrt Y) ^ 2 := by rw [div_pow]
        _ = 4 * R ^ 2 / Y := by rw [Real.sq_sqrt hY.le]; ring
    have hfinal : 9 * (w / Real.sqrt Y + 1) ^ 2 * w ≤ 81 * R ^ 3 / Y := by
      have hstep' : (w / Real.sqrt Y + 1) ^ 2 * w ≤ (4 * R ^ 2 / Y) * w :=
        mul_le_mul_of_nonneg_right hsq2 hw
      have h9 : (0 : ℝ) ≤ 9 := by norm_num
      have h42 : (0 : ℝ) ≤ 4 * R ^ 2 := by positivity
      calc 9 * (w / Real.sqrt Y + 1) ^ 2 * w
          = 9 * ((w / Real.sqrt Y + 1) ^ 2 * w) := by ring
        _ ≤ 9 * ((4 * R ^ 2 / Y) * w) := mul_le_mul_of_nonneg_left hstep' h9
        _ ≤ 9 * ((4 * R ^ 2 / Y) * R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwR
                (div_nonneg h42 hY.le)) h9
        _ = 9 * (4 * R ^ 3 / Y) := by ring
        _ ≤ 81 * R ^ 3 / Y := by
              rw [show (9 * (4 * R ^ 3 / Y) : ℝ) = 36 * R ^ 3 / Y from by ring,
                div_le_div_iff_of_pos_right hY]
              exact mul_le_mul_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 81)
                (pow_nonneg hR.le 3)
    calc ∫ t in (-(w : ℝ))..(Y / 4),
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
        = (∫ t in (-(w : ℝ))..(Y / 4 - w),
            ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2)
          + (∫ t in (Y / 4 - w)..(Y / 4),
            ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) :=
          hsplit.symm
      _ = ∫ t in (Y / 4 - w)..(Y / 4),
            ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2 := by
          rw [hz, zero_add]
      _ ≤ 9 * (w / Real.sqrt Y + 1) ^ 2 * (Y / 4 - (Y / 4 - w)) := by
          have hint := intervalIntegral.integral_mono_on (by linarith) hI2
            intervalIntegrable_const (fun t _ => hF t)
          have hconst : ∫ t in (Y / 4 - w)..(Y / 4), (9 * (w / Real.sqrt Y + 1) ^ 2 : ℝ)
              = 9 * (w / Real.sqrt Y + 1) ^ 2 * (Y / 4 - (Y / 4 - w)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          rw [← hconst]
          exact hint
      _ ≤ 81 * R ^ 3 / Y := by
          rw [show Y / 4 - (Y / 4 - w) = w from by ring]
          exact hfinal
  · rw [intervalIntegral.integral_undef hI]
    exact div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 81) (pow_nonneg hR.le 3)) hY.le

/-- LEAF The normalization step uses the positive floor length and its quarter-R
lower bound to replace the squared Gallagher factor by four pi squared over R squared. -/
theorem edge_window_normalization {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hRw : R / 4 ≤ w) : (π / (2 * w)) ^ 2 ≤ 4 * π ^ 2 / R ^ 2 := by
  have h4 : R ≤ 4 * w := by linear_combination 4 * hRw
  have h1 : π * R ≤ 2 * π * (2 * w) := by
    calc π * R ≤ π * (4 * w) := mul_le_mul_of_nonneg_left h4 (le_of_lt Real.pi_pos)
      _ = 2 * π * (2 * w) := by ring
  have h2 : (π : ℝ) / (2 * w) ≤ 2 * π / R := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * w), div_mul_eq_mul_div, le_div_iff₀ hR]
    exact h1
  have h3 : 0 ≤ (π : ℝ) / (2 * w) := div_nonneg (le_of_lt Real.pi_pos) (by linarith)
  calc (π / (2 * w)) ^ 2 ≤ (2 * π / R) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 4 * π ^ 2 / R ^ 2 := by rw [div_pow, mul_pow]; norm_num

theorem edge_window_bound_split : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, ∀ (Y R : ℝ) (L : ℕ) (a : ℕ → ℂ), Y = windowY X ε → R = (q : ℝ) * (H / Real.log X ^ B) → L = ⌊R / 2⌋₊ → a = (fun n => ∑ m ∈ squareWindow Y, if m ^ 2 = n then (roughWeight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m - (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)) else 0) → (π / (2 * (L : ℝ))) ^ 2 * (∫ x in (-(L : ℝ))..(Y / 4), ‖∑ n ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2) ≤ C * (R / Y) := by
  intro B hB ε hε hε'
  obtain ⟨X1, hGeom⟩ := edge_square_block_ranges B ε hB hε
  obtain ⟨X2, hcoeff⟩ := edge_square_coefficients_bounded B ε hB hε hε'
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
  simp_rw [edge_square_pushforward_window S c N hSN]
  let E := ∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  change (π / (2 * w)) ^ 2 * E ≤ _
  have hE := edge_lower_window_energy S c hY hR hw.le (by linarith) hRoot
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X ((le_max_right _ _).trans hX) χ m hm)
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (4 * π ^ 2 / R ^ 2) * E :=
      mul_le_mul_of_nonneg_right (edge_window_normalization hR hw hRw) hE0
    _ ≤ (4 * π ^ 2 / R ^ 2) * (81 * R ^ 3 / Y) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

end LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan
