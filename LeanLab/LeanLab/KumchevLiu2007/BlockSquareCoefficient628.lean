/-
The size of the corrected square coefficients on page 15 of P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.KumchevLiu2007.Decomp506bBase

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real MeasureTheory Filter Asymptotics Task556a
attribute [local instance] Classical.propDecidable

/-- The semiprime integral retains the logarithmic span of its limits. -/
private theorem f2_integral_le_log_span (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) :
    (∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))) ≤
      (Real.log (Real.sqrt u) - Real.log z0) / (Real.log z0 * Real.log (Real.sqrt u)) := by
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
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) =
      (M - L) / (L * M) := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    ring
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans_eq hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg (sub_nonneg.mpr hM) hLM.le

/-- PROVED. For e at most z0 at most sqrt u, the integral of 1/(t log t log(u/t)) over
[z0, sqrt u] is at most 1/log z0. -/
private theorem f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have hz0 : 0 < z0 := (Real.exp_pos 1).trans_le hz
  have hL : 1 ≤ Real.log z0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hz
  have hM := Real.log_le_log hz0 hzu
  have hden : 0 < Real.log z0 * Real.log (Real.sqrt u) := by
    exact mul_pos (by linarith) (by linarith)
  refine (f2_integral_le_log_span z0 u hz hzu).trans ?_
  rw [div_le_div_iff₀ hden (by linarith : 0 < Real.log z0), one_mul]
  nlinarith

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is at most 2. -/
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

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is nonnegative. -/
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

/-- PROVED. |f2Weight z0 u| at most 2 for e at most z0 at most sqrt u. -/
private theorem abs_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    |f2Weight z0 u| ≤ 2 := by
  rw [abs_of_nonneg (f2Weight_nonneg z0 u hz hzu)]
  exact f2Weight_le_two z0 u hz hzu

/-- PROVED: P0088 page 7, the display before 27, range check of z0 for outer_square_bound.
For m2 in [Y^(1/2)/2, Y^(1/2)) one has sqrt m2 at least Y^(1/4)/sqrt 2, so
e at most z0 = Y^(1/4) P^(-2) at most sqrt m2 once P^2 at least sqrt 2 and Y^(1/4) at least
e P^2, true for large X. -/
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
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (h1.and h3)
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
  · -- m2 at least sqrt Y / 2, so sqrt m2 at least sqrt (sqrt Y / 2)
    have hm : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.1 hm2).2.1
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

/-- P0088 page 15. The corrected square defect coefficients have norm
at most three on the square window for all sufficiently large X. -/
theorem eventual_square_defect_bound (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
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

/-- P0088 page 15. The smooth semiprime term has norm at most three
on the square window for all sufficiently large X. -/
theorem eventual_semiprime_model_norm_bound (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) :
    ∃ X0 : ℝ, ∀ X ≥ X0, ∀ m ∈ squareWindow (windowY X ε),
      ‖((f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
          (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 3 := by
  obtain ⟨X0, hX0⟩ := f2_ranges B hB ε hε hε'
  refine ⟨X0, ?_⟩
  intro X hX m hm
  obtain ⟨hz, hzm⟩ := hX0 X hX m hm
  set z := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
  have hs : Real.exp 1 ≤ Real.sqrt (m : ℝ) := hz.trans hzm
  have hm1 : (1 : ℝ) ≤ m := Real.one_le_sqrt.mp (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog : 1 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hm1)))
  have hrecip : ‖((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr hlog
  have hf : ‖(f2Weight z (m : ℝ) : ℂ)‖ ≤ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_f2Weight_le_two _ _ hz hzm
  rw [Complex.ofReal_sub]
  exact (norm_sub_le _ _).trans (by linarith)


/-- The smooth semiprime term retains the two logarithms in the denominator
and the short logarithmic span of the prime-factor window. -/
theorem eventual_semiprime_model_norm_log_span (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, ∀ m ∈ squareWindow (windowY X ε),
      ‖((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
        1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤
          2048 * B * Real.log (Real.log X) / (Real.log X) ^ 2 := by
  obtain ⟨X0, hX0⟩ := f2_ranges B hB ε hε hε'
  filter_upwards [eventually_ge_atTop X0, Task506b.prime_window_parameters B ε hB hε,
    eventually_gt_atTop (1 : ℝ)] with X hX hparams hX1 m hm
  obtain ⟨hL, hLL, hfloor, _, hlogfloor, _, _⟩ := hparams
  obtain ⟨hz, hzm⟩ := hX0 X hX m hm
  let Y := windowY X ε
  let U := Y ^ (1 / 4 : ℝ)
  let z := Task506b.z0 X B ε
  let L := Real.log X
  change Real.exp 1 ≤ z at hz
  change z ≤ Real.sqrt (m : ℝ) at hzm
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hU : 0 < U := Real.rpow_pos_of_pos hY _
  have hz0 : 0 < z := (Real.exp_pos 1).trans_le hz
  have hs0 : 0 < Real.sqrt (m : ℝ) := hz0.trans_le hzm
  change 2 ≤ ⌊z / 2⌋₊ at hfloor
  have hlogz : L / 32 ≤ Real.log z := hlogfloor.trans (Real.log_le_log
    (by exact_mod_cast (by omega : 0 < ⌊z / 2⌋₊))
    ((Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)))
  have hlogm := hlogz.trans (Real.log_le_log hz0 hzm)
  have hsqrt : Real.sqrt (m : ℝ) ≤ U := calc
    _ ≤ Real.sqrt (Real.sqrt Y) := Real.sqrt_le_sqrt (Finset.mem_filter.mp hm).2.2.le
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
      norm_num [U]
  have hzlog : Real.log U - Real.log z = 2 * B * Real.log L := by
    change Real.log U - Real.log (U * (L ^ B) ^ (-2 : ℤ)) = _
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      Real.log_div hU.ne' (pow_pos (Real.rpow_pos_of_pos hL B) 2).ne',
      Real.log_pow, Real.log_rpow hL]
    push_cast
    ring
  have hspan : Real.log (Real.sqrt (m : ℝ)) - Real.log z ≤ 2 * B * Real.log L := by
    rw [← hzlog]
    exact sub_le_sub_right (Real.log_le_log hs0 hsqrt) _
  let f (t : ℝ) := 1 / (t * Real.log t * Real.log ((m : ℝ) / t))
  have hnonneg : 0 ≤ ∫ t in z..Real.sqrt (m : ℝ), f t := by
    apply intervalIntegral.integral_nonneg hzm
    intro t ht
    have ht0 : 0 < t := hz0.trans_le ht.1
    have hh : Real.sqrt (m : ℝ) ≤ (m : ℝ) / t := by
      rw [le_div_iff₀ ht0]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg m), ht.2]
    have htlog := hlogz.trans (Real.log_le_log hz0 ht.1)
    have hqlog := hlogm.trans (Real.log_le_log hs0 hh)
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))
  have hdef : f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) =
      ∫ t in z..Real.sqrt (m : ℝ), f t := by unfold f2Weight f; ring
  change ‖((f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [hdef, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hL32 : 0 < L / 32 := by positivity
  have hd : (L / 32) ^ 2 ≤ Real.log z * Real.log (Real.sqrt (m : ℝ)) := by
    rw [pow_two]
    exact mul_le_mul hlogz hlogm (by positivity) (by linarith)
  calc
    _ ≤ (Real.log (Real.sqrt (m : ℝ)) - Real.log z) /
        (Real.log z * Real.log (Real.sqrt (m : ℝ))) :=
      f2_integral_le_log_span z m hz hzm
    _ ≤ (2 * B * Real.log L) / (L / 32) ^ 2 :=
      (div_le_div_of_nonneg_right hspan ((sq_pos_of_pos hL32).trans_le hd).le).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL32) hd)
    _ = _ := by dsimp [L]; field_simp; ring

#print axioms f2_integral_le
#print axioms f2Weight_le_two
#print axioms f2Weight_nonneg
#print axioms abs_f2Weight_le_two
#print axioms f2_ranges

end LeanLab.KumchevLiu2007.BlockSplit628
