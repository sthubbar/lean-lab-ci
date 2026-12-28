/-
Split of the target semiprime primitive energy upper estimate into two leaves.
For logarithmic power B above one half the bound is reduced to the nonprincipal
and principal distinct semiprime window energy estimates with the epsilon cap
widened to five sixths. For B at most one half the branch uses the upper sieve
bound already proved in the imported modules.
-/
import LeanLab.KumchevLiu2007.SPLIT_P13_termB
import LeanLab.KumchevLiu2007.SemiprimeSieveEnergy858
import LeanLab.KumchevLiu2007.Eq33RouteC

namespace LeanLab.KumchevLiu2007.P13

open Real Complex MeasureTheory Filter Asymptotics Set LeanLab.KumchevLiu2007 Task556a Task556d
  BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The semiprime integral retains the logarithmic span of its limits. -/
private theorem f2_integral_le_log_span_t13071 (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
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

/-- The smooth semiprime term retains the two logarithms in the denominator
and the short logarithmic span of the prime-factor window, with no upper cap on epsilon. -/
theorem eventual_semiprime_model_norm_log_span_wide_t13071 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ m ∈ squareWindow (windowY X ε),
      ‖((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
        1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤
          2048 * B * Real.log (Real.log X) / (Real.log X) ^ 2 := by
  obtain ⟨X0, hX0⟩ := f2_ranges_wide B ε hB hε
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
      f2_integral_le_log_span_t13071 z m hz hzm
    _ ≤ (2 * B * Real.log L) / (L / 32) ^ 2 :=
      (div_le_div_of_nonneg_right hspan ((sq_pos_of_pos hL32).trans_le hd).le).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL32) hd)
    _ = _ := by dsimp [L]; field_simp; ring

/-- The upper sieve and the total support size bound the distinct-semiprime
energy by the squared width times log log X over log X cubed, with no upper cap on epsilon. -/
theorem distinct_semiprime_energy_le_sieve_scale_wide_t13071 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (δ * windowY X ε) ^ 2 * Real.log (Real.log X) / (Real.log X) ^ 3 := by
  classical
  obtain ⟨C, X0, hC, hGlobal⟩ := semiprime_window_card_le_mass_scale B ε hB hε
  let D : ℝ := 2048 * B
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp
    ((semiprime_relative_window_card_le B ε hB hε).and
      ((eventual_semiprime_model_norm_log_span_wide_t13071 B ε hB hε).and
        ((Task506b.prime_window_parameters B ε hB hε).and
          (eventually_gt_atTop (1 : ℝ)))))
  refine ⟨2 * (580 * C + 4 * D ^ 2), max X0 X1, by positivity, ?_⟩
  intro X hX q χ δ hδ hδlo
  obtain ⟨hLocal, hModel, hp, hXbig⟩ := hX1 X ((le_max_right _ _).trans hX)
  obtain ⟨hL0, hLL, _, _, _, _, _⟩ := hp
  let Y := windowY X ε
  let R := Real.sqrt Y
  let L := Real.log X
  let V := δ * Y
  let S := (Task506b.semiprimes X B ε).filter (fun m => ¬ IsSquare m)
  let model (m : ℕ) : ℂ :=
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let a (m : ℕ) : ℂ := if m ∈ S then χ m else 0
  let b (m : ℕ) : ℂ := -(if χ = 1 then model m else 0)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hXbig.le (by linarith)
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hV : 0 < V := mul_pos hδ hY
  have hL : 0 < L := hL0
  have hS : S ⊆ squareWindow Y := by
    intro m hm
    obtain ⟨hrange, hlo, hhi, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_filter.mpr ⟨hrange, hlo, hhi⟩
  have hSize : (S.card : ℝ) ≤ C * (R * (L ^ 2)⁻¹ * Real.log L) := by
    have h := hGlobal X ((le_max_left _ _).trans hX)
    rw [Task506b.massScale, ← Real.sqrt_eq_rpow,
      show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_two] at h
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (Task506b.semiprimes X B ε)) :
      (S.card : ℝ) ≤ ((Task506b.semiprimes X B ε).card : ℝ)).trans h
  have hCount (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) :
      (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card) : ℝ) ≤
        580 * (δ * R) / L := by
    refine le_trans ?_ (hLocal δ hδlo t ht)
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ (Task506b.semiprimes X B ε)))
  have hRV : R ≤ V := calc
    _ ≤ Y ^ (3 / 5 : ℝ) := by
      rw [show R = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow Y]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ ≤ V := hδlo
  have hUR : (δ * R) * R = V := by
    rw [mul_assoc, show R * R = Y from Real.mul_self_sqrt hY.le]
  have hA : relativeSquareEnergy Y δ a ≤ 580 * C * V ^ 2 * Real.log L / L ^ 3 := calc
    _ ≤ (580 * (δ * R) / L) * (S.card : ℝ) * V :=
      relative_square_energy_le_of_support_count hY.le hδ.le (by positivity) S hS
        (fun m _ => DirichletCharacter.norm_le_one χ _) hCount
    _ ≤ (580 * (δ * R) / L) * (C * (R * (L ^ 2)⁻¹ * Real.log L)) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity)) hV.le
    _ = 580 * C * (((δ * R) * R) * V) * (Real.log L / L ^ 3) := by ring
    _ = _ := by rw [hUR]; ring
  let K := D * Real.log L / L ^ 2
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  have hBnorm (m : ℕ) (hm : m ∈ squareWindow Y) : ‖b m‖ ≤ K := by
    rw [show b m = -(if χ = 1 then model m else 0) from rfl, norm_neg]
    split_ifs
    · exact hModel m hm
    · simpa only [norm_zero] using hK
  have hLogDiv : Real.log L ^ 2 / L ^ 4 ≤ Real.log L / L ^ 3 := by
    have hlog := Real.log_le_sub_one_of_pos hL
    have hlog0 : 0 ≤ Real.log L := by linarith
    calc
      _ ≤ (Real.log L * L) / L ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith) hlog0
      _ = _ := by field_simp
  have hBnd : relativeSquareEnergy Y δ b ≤ 4 * D ^ 2 * V ^ 2 * Real.log L / L ^ 3 := calc
    _ ≤ 4 * K ^ 2 * V ^ 2 := by
      simpa only [pow_one, one_pow, div_one, one_mul, mul_one, one_zpow] using
        (relative_square_energy_le_of_scaled_width (c := b) (P := 1) (W := V)
          hY hδ.le (by norm_num) hK (by simp [V]) (by simpa [R] using hRV) hBnorm)
    _ = (4 * D ^ 2 * V ^ 2) * (Real.log L ^ 2 / L ^ 4) := by dsimp [K]; ring
    _ ≤ (4 * D ^ 2 * V ^ 2) * (Real.log L / L ^ 3) :=
      mul_le_mul_of_nonneg_left hLogDiv (by positivity)
    _ = _ := by ring
  have hident (m : ℕ) :
      squareCharacterCoefficient χ
        (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) model m =
          a m + b m := by
    by_cases hm : m ∈ Task506b.semiprimes X B ε <;> by_cases hs : IsSquare m <;>
      simp [squareCharacterCoefficient, blockSquareSemiprimeWeight, a, b, S, hm, hs, sub_eq_add_neg]
  change relativeSquareEnergy Y δ _ ≤ _
  rw [relativeSquareEnergy_congr (fun m _ => hident m)]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ a + 2 * relativeSquareEnergy Y δ b :=
      relativeSquareEnergy_add_le hY.le a b
    _ ≤ 2 * (580 * C * V ^ 2 * Real.log L / L ^ 3) +
        2 * (4 * D ^ 2 * V ^ 2 * Real.log L / L ^ 3) := by gcongr
    _ = _ := by ring

/-- The target energy scale holds for every positive cutoff exponent when
the relative width is at most W times the logarithmic width factor, with no upper cap on epsilon. -/
theorem distinct_semiprime_energy_logarithmic_width_wide_t13071 (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ * windowY X ε * (Real.log X ^ B) ^ 2 ≤ W * Real.log X ^ (3 / 2 - η) →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := distinct_semiprime_energy_le_sieve_scale_wide_t13071 B ε hB hε
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually
    (Eq33RouteC.log_rpow_le_eventually 1 (2 * η) 1 (by positivity) one_pos)).and
      (eventually_gt_atTop (1 : ℝ)))
  refine ⟨C, max X0 X1, hC, ?_⟩
  intro X hX W q χ δ hδ hδlo hwidth
  obtain ⟨hlog, hX1'⟩ := hX1 X ((le_max_right _ _).trans hX)
  let L := Real.log X
  let P := L ^ B
  let V := δ * windowY X ε
  have hL : 0 < L := Real.log_pos hX1'
  have hV : 0 ≤ V := mul_nonneg hδ.le (Real.rpow_nonneg (zero_lt_one.trans hX1').le _)
  have hG : Real.log L ≤ L ^ (2 * η) := by simpa only [Real.rpow_one, one_mul] using hlog
  have hwidth' : V * P ^ 2 ≤ W * L ^ (3 / 2 - η) := hwidth
  have hpowers : (L ^ (3 / 2 - η)) ^ (2 : ℕ) * L ^ (2 * η) = L ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hscale : V ^ 2 * Real.log L / L ^ 3 ≤ W ^ 2 * P ^ (-4 : ℤ) := by
    have hP : 0 < P := Real.rpow_pos_of_pos hL _
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hL _) (pow_pos hP _)]
    calc
      _ = (V * P ^ 2) ^ 2 * Real.log L := by ring
      _ ≤ (V * P ^ 2) ^ 2 * L ^ (2 * η) :=
        mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ ≤ (W * L ^ (3 / 2 - η)) ^ 2 * L ^ (2 * η) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hwidth' 2)
          (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [mul_pow, mul_assoc, hpowers]
  exact (h X ((le_max_left _ _).trans hX) χ δ hδ hδlo).trans (by
    rw [mul_assoc C, mul_div_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_left hscale hC.le)

/-- The full relative-width bound for cutoff exponent B strictly below three quarters,
with no upper cap on epsilon. -/
theorem distinct_semiprime_energy_log_power_lt_three_quarters_wide_t13071 (B ε : ℝ)
    (hB : 0 < B) (hBhi : B < 3 / 4) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let η : ℝ := 3 / 2 - 2 * B
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C, X0, hC, h⟩ :=
    distinct_semiprime_energy_logarithmic_width_wide_t13071 B ε η hB hε hη
  refine ⟨C, max X0 2, hC, ?_⟩
  intro X hX W q χ δ hδ hδlo hδhi
  have hX' : 1 < X := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hX)
  have hL := Real.log_pos hX'
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (zero_lt_one.trans hX') _
  refine h X ((le_max_left _ _).trans hX) W χ δ hδ hδlo ?_
  have hpower : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (3 / 2 - η) := by
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    dsimp [η]
    ring
  rw [← hpower]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hY).1 hδhi) (sq_nonneg _)

/-- LEAF. The nonprincipal distinct semiprime window energy estimate with the epsilon cap widened to five sixths. For B above one half and positive epsilon at most five sixths, a primitive character of conductor at least two has the relative window mean square bound for the distinct semiprime indicator twisted by the character. This is the nonprincipal estimate feeding the large B branch of the assembly. -/
theorem leaf_distinct_semiprime_nonprincipal_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  by_cases h34 : B < 3 / 4
  · obtain ⟨C, X0, hC, h⟩ :=
      distinct_semiprime_energy_log_power_lt_three_quarters_wide_t13071 B ε hB h34 hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _hWlo _hWhi q hq _hqP χ hχ δ hδ hδlo hδhi
    have hne : χ ≠ 1 := isPrimitive_ne_one_of_two_le hq χ hχ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m * χ m) =
      relativeSquareEnergy (windowY X ε) δ
        (squareCharacterCoefficient χ
          (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ))) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp [squareCharacterCoefficient, distinctSemiprimeWeight, hne]
    rw [hcongr]
    exact h X hX W χ δ hδ hδlo hδhi
  · sorry

/-- LEAF. The principal distinct semiprime window energy estimate with the epsilon cap widened to five sixths. For B above one half and positive epsilon at most five sixths, the distinct semiprime indicator minus the smooth integral model has the relative window mean square bound at conductor one. This is the principal estimate feeding the large B branch of the assembly. -/
theorem leaf_distinct_semiprime_principal_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  by_cases h34 : B < 3 / 4
  · obtain ⟨C, X0, hC, h⟩ :=
      distinct_semiprime_energy_log_power_lt_three_quarters_wide_t13071 B ε hB h34 hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _hWlo _hWhi δ hδ hδlo hδhi
    let χ : DirichletCharacter ℂ 1 := 1
    obtain ⟨hχ1, hval⟩ := level_one_eq_one_and_apply χ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) =
      relativeSquareEnergy (windowY X ε) δ
        (squareCharacterCoefficient χ
          (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ))) := by
      apply relativeSquareEnergy_congr
      intro m _
      rw [distinctSemiprimeWeight, semiprimeModel, squareCharacterCoefficient, hχ1, ite_eq_left rfl,
        hval m, mul_one]
    rw [hcongr]
    exact h X hX W χ δ hδ hδlo hδhi
  · sorry

/-- Assembly of the distinct semiprime estimate from the nonprincipal and principal estimates. A primitive character of conductor at least two is nonprincipal, so no model is subtracted; at conductor one the character is trivial and the twisted sum is the untwisted defect against the model. -/

private theorem split_distinct_semiprime_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hNP : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ))
    (hP : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C₁, X₁, hC₁, h₁⟩ := hNP
  obtain ⟨C₂, X₂, hC₂, h₂⟩ := hP
  refine ⟨C₁ + C₂, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  have hnn : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (logPower_zpow_neg_four_nonneg X B)
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    obtain ⟨hχ1, hval⟩ := level_one_eq_one_and_apply χ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [hval m, mul_one, ite_eq_left hχ1, distinctSemiprimeWeight, semiprimeModel]
    rw [hcongr]
    calc
      _ ≤ C₂ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₂ X ((le_max_right _ _).trans hX) W hWlo hWhi δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
  · have hne : χ ≠ 1 := isPrimitive_ne_one_of_two_le hq2 χ hχ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [ite_eq_right hne, sub_zero, distinctSemiprimeWeight]
    rw [hcongr]
    calc
      _ ≤ C₁ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₁ X ((le_max_left _ _).trans hX) W hWlo hWhi q hq2 hqP χ hχ δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn

private theorem split_semiprime_energy_from_inputs (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hNP : ∀ hBig : 1 / 2 < B, ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ))
    (hP : ∀ hBig : 1 / 2 < B, ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt B (1 / 2) with hSmall | hBig
  · obtain ⟨C, X0, hC, hEnergy⟩ := block_square_semiprime_energy_small_log_power B ε hB hSmall hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _ _ q _ _ χ _ δ hδ hlo hhi
    exact hEnergy X hX W q χ δ hδ hlo hhi
  obtain ⟨C, X₁, hC, henergy⟩ := split_distinct_semiprime_energy B ε hB hBig hε hε' (hNP hBig) (hP hBig)
  obtain ⟨X₂, hparams⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  refine ⟨2 * C + 8, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  obtain ⟨hX₁, hX₂⟩ := max_le_iff.mp hX
  obtain ⟨hX3, hlog, _⟩ := hparams X hX₂
  let Y := windowY X ε
  let P := Real.log X ^ B
  let w := blockSquareSemiprimeWeight X B ε
  let model : ℕ → ℂ := fun m =>
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let distinct := squareCharacterCoefficient χ (fun m => if IsSquare m then 0 else w m) model
  let repeated : ℕ → ℂ := fun m => if IsSquare m then w m * χ m else 0
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYpos : 0 < Y := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  have hW : 0 ≤ W := (Real.rpow_nonneg hYpos.le _).trans hWlo
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) =
      relativeSquareEnergy Y δ (fun m => distinct m + repeated m) := by
    apply relativeSquareEnergy_congr
    intro m _
    unfold distinct repeated squareCharacterCoefficient
    by_cases hm : IsSquare m
    · simp [hm, sub_eq_add_neg, add_comm]
    · simp [hm]
  have hcoeff (m : ℕ) (_ : m ∈ squareWindow Y) : ‖w m * χ m‖ ≤ 1 := by
    have hw : ‖w m‖ ≤ 1 := by
      unfold w blockSquareSemiprimeWeight
      split_ifs <;> simp
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hscale : Real.sqrt Y * P ^ 4 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = Y ^ (11 / 20 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
    _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ ≤ _ := hWlo
  have hrep : relativeSquareEnergy Y δ repeated ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := by
    calc
      _ ≤ 4 * Real.sqrt Y * W := relativeSquareEnergy_square_inputs_le hY hδ.le
        ((le_div_iff₀ hYpos).mp hδhi) hcoeff
      _ ≤ _ := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
        calc
          _ = (4 * W) * (Real.sqrt Y * P ^ 4) := by ring
          _ ≤ (4 * W) * W := mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring
  have hdist : relativeSquareEnergy Y δ distinct ≤ C * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ = relativeSquareEnergy Y δ (fun m =>
        ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) :=
      relativeSquareEnergy_congr fun m _ =>
        squareCharacterCoefficient_eq_paper_of_isPrimitive (by omega) χ hχ _ _ m
    _ ≤ _ := henergy X hX₁ W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) ≤ _
  rw [hsplit]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ distinct + 2 * relativeSquareEnergy Y δ repeated :=
      relativeSquareEnergy_add_le hYpos.le distinct repeated
    _ ≤ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) + 2 * (4 * W ^ 2 * P ^ (-4 : ℤ)) := by
      gcongr
    _ = _ := by ring

/-- LEAF-SPLIT assembly: the target statement follows from the two leaves above with no new sorry. -/
theorem leaf_semiprime_primitive_energy_upper_split (B ε : ℝ) (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W → W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε → δ ≤ W / windowY X ε → relativeSquareEnergy (windowY X ε) δ (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε) (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hε : 0 < ε := lt_trans (by norm_num) hεlo
  exact split_semiprime_energy_from_inputs B ε hB hε hεhi
    (fun hBig => leaf_distinct_semiprime_nonprincipal_energy_wide B ε hB hBig hε hεhi)
    (fun hBig => leaf_distinct_semiprime_principal_energy_wide B ε hB hBig hε hεhi)

end LeanLab.KumchevLiu2007.P13
