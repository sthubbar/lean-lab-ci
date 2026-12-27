/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130. Job P13.
The split of Task768e.leaf_termB_low_theta, page 6 display 20 on the low
theta2 slice. The target follows from two named open leaves, the primitive
prime and the primitive semiprime window mean squares of hypothesis A2.2 for
epsilon above seven eighteenths. For epsilon at most seven eighteenths the
existing leaves of BlockSplit628 are used. Everything else in this file is
proved here: the coefficient bound, the relative window energy for every
character, the mean square of the square discrepancy on the major arcs and
the bound for the second term of display 28.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs_leaves
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_assembly

namespace LeanLab.KumchevLiu2007.P13

open Real Complex MeasureTheory Filter Asymptotics LeanLab.KumchevLiu2007 Task556a Task556d
  BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Private copies for the prime leaf at every epsilon up to five sixths

The six private theorems below repeat proved theorems of BlockSplit628 with
the cap on epsilon widened from seven eighteenths to five sixths. The transfer
of the Liu and Zhan fixed window estimate uses its cap in one place only, to
see that the window Y = X ^ (7/12 + eps / 2) is at most X, and that needs
epsilon at most five sixths. The other five proofs use no cap of their own: two of
them never mention theirs, and three assemble results and only hand the cap on.
The transfer takes the cited input short_dyadic_mean_of_leaves of BlockSplit628.P10,
so every theorem proved from it is thin through the four leaves of P10. -/

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The original proof never mentions its cap, so the proof is the original one.
   Original docstring follows.

 Removal of the factor 1 / log m, exact twin of leaf_vonMangoldt_div_log_energy.
CONDITIONAL ON leaf_log_freeze_pointwise. Pointwise the frozen sum has
1 / log sqrt t at most 7 / (log X), squared at most 48 / log^2 X; the freezing
error integrates to (3Y/2) R^2, at most 497664 W^2 P^(-4). -/
private theorem vonMangoldt_div_log_energy_of_freeze_wide_sl01q (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
            ((Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨X1, h1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B) (by norm_num : (0 : ℝ) < 7 / 12)).bound
      (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X3, h3⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨497664, max (max X1 X3) 4096, by norm_num, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX4 : 4096 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log X with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  have hYp : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY16 : 16 ≤ Y := by
    have h1' : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
    have h3' : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < P := zpow_pos hLB _
  have hPeq : P * L ^ (4 * B) = 1 := by
    rw [hPdef, zpow_neg, zpow_ofNat, mul_comm (4 : ℝ) B, Real.rpow_mul hL0.le,
      Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hLB 4).ne'
  have hP16 : P ≤ 1 / 16 := by
    rw [hPdef, zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (L ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) (h3 X hx3) 4
  have hYP : 1 ≤ Y * P := by
    have hlo : L ^ (4 * B) ≤ X ^ (7 / 12 : ℝ) := by
      have := h1 X hx1
      rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at this
    have hXY : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have := mul_le_mul_of_nonneg_left (hlo.trans hXY) hP0.le
    linarith
  have hlogY : (7 / 12) * L ≤ Real.log Y := by
    rw [hYdef, windowY, Real.log_rpow hX0]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ ε / 2) hL0.le
    linarith only [this]
  have hlog16 : Real.log 16 ≤ Real.log Y := Real.log_le_log (by norm_num) hY16
  have hlog16' : 2 * Real.log 4 = Real.log 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlgY1 : 1 ≤ Real.log Y := by
    have : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hYp.le _).trans hu1
  have hW0 : 0 ≤ W := by linarith
  have huYP : u ≤ 3 * (Y * P) := by linarith
  have huY : u ≤ Y := by
    have := mul_le_mul_of_nonneg_left hP16 hYp.le; linarith
  set a := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) with ha
  set R := 96 * u * (u / Real.sqrt Y + 1) / (Y * Real.log Y) with hR
  have hI : ∀ c : ℕ → ℂ, IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) volume (Y / 4) Y := by
    intro c
    have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
      simp_rw [Finset.sum_filter]
      refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  -- pointwise
  have hpt : ∀ t ∈ Set.Icc (Y / 4) Y,
      ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        a m / ((Real.log (m : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      96 / L ^ 2 * ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m‖ ^ 2 + 2 * R ^ 2 := by
    intro t ht
    set D := ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
      a m / ((Real.log (m : ℝ) : ℝ) : ℂ)
    set A := ∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
    set c := Real.log (Real.sqrt t)
    have ht0 : 0 < t := by linarith [ht.1]
    have hc : Real.log Y / 4 ≤ c := by
      have e : c = Real.log t / 2 := Real.log_sqrt ht0.le
      have : Real.log (Y / 4) ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      rw [Real.log_div hYp.ne' (by norm_num)] at this
      rw [e]; linarith
    have hc0 : 0 < c := by linarith
    have hcL : 7 / 48 * L ≤ c := by linarith
    have hfr := leaf_log_freeze_pointwise χ Y t u hY16 ht.1 hu0 huY
    have hAc : ‖A / ((c : ℝ) : ℂ)‖ = ‖A‖ / c := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hsplit : ‖D‖ ≤ ‖A‖ / c + R := by
      have := norm_le_insert' D (A / ((c : ℝ) : ℂ))
      rw [hAc] at this
      linarith
    have hAcL : (‖A‖ / c) ^ 2 ≤ 48 / L ^ 2 * ‖A‖ ^ 2 := by
      have hc2 : (7 / 48 * L) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hcL 2
      calc (‖A‖ / c) ^ 2 = ‖A‖ ^ 2 / c ^ 2 := div_pow _ _ _
        _ ≤ ‖A‖ ^ 2 / (7 / 48 * L) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hc2
        _ = 2304 / 49 * (‖A‖ ^ 2 / L ^ 2) := by field_simp; ring
        _ ≤ 48 * (‖A‖ ^ 2 / L ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 48 / L ^ 2 * ‖A‖ ^ 2 := by ring
    have hR0 : 0 ≤ R := by
      rw [hR]; apply div_nonneg (by positivity) (by positivity)
    calc ‖D‖ ^ 2 ≤ (‖A‖ / c + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsplit 2
      _ ≤ 2 * (‖A‖ / c) ^ 2 + 2 * R ^ 2 := by
          have h2 := two_mul_le_add_sq (‖A‖ / c) R
          have e : (‖A‖ / c + R) ^ 2 = (‖A‖ / c) ^ 2 + R ^ 2 + 2 * (‖A‖ / c) * R := by ring
          rw [e]; linarith only [h2]
      _ ≤ 2 * (48 / L ^ 2 * ‖A‖ ^ 2) + 2 * R ^ 2 := by linarith
      _ = 96 / L ^ 2 * ‖A‖ ^ 2 + 2 * R ^ 2 := by ring
  have hE := intervalIntegral.integral_mono_on (by linarith) (hI _)
    (((hI a).const_mul (96 / L ^ 2)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add ((hI a).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hE
  -- size of the freezing error
  set v := u / Y with hv
  have hYv : Y * v = u := by rw [hv]; field_simp
  set s := u / Real.sqrt Y with hs
  have hs2 : s ^ 2 = u * v := by
    rw [hs, hv, div_pow, Real.sq_sqrt hYp.le]; ring
  have hRle : R ≤ 96 * (s + 1) * v := by
    rw [hR, show 96 * (s + 1) * v = 96 * u * (s + 1) / (Y * 1) by rw [hv]; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hlgY1 hYp.le
  have hR0 : 0 ≤ R := by rw [hR]; apply div_nonneg (by positivity) (by positivity)
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv3 : v ≤ 3 * P := by rw [hv, div_le_iff₀ hYp]; linarith
  have hvv : v ^ 2 ≤ P := by
    have h9 : v ^ 2 ≤ (3 * P) ^ 2 := pow_le_pow_left₀ hv0 hv3 2
    have hP9 : 9 * P ^ 2 ≤ P := by nlinarith only [hP16, hP0]
    linarith only [h9, hP9]
  have hvP : v ≤ u * P := by
    rw [hv, div_le_iff₀ hYp]
    have := mul_le_mul_of_nonneg_left hYP hu0
    linarith only [this]
  have hsize : (Y - Y / 4) * (2 * R ^ 2) ≤ 497664 * (W ^ 2 * P) := by
    have hR2 : R ^ 2 ≤ (96 * (s + 1) * v) ^ 2 := pow_le_pow_left₀ hR0 hRle 2
    have hsq : (s + 1) ^ 2 ≤ 2 * (u * v + 1) := by
      have h := two_mul_le_add_sq s 1
      have e : (s + 1) ^ 2 = s ^ 2 + 1 + 2 * s * 1 := by ring
      rw [e, hs2]; linarith only [h, hs2]
    have step1 : (Y - Y / 4) * (2 * R ^ 2) ≤ 3 / 2 * 9216 * (s + 1) ^ 2 * v * u := by
      have : (Y - Y / 4) * (2 * (96 * (s + 1) * v) ^ 2) =
          3 / 2 * 9216 * (s + 1) ^ 2 * v * (Y * v) := by ring
      rw [hYv] at this
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have step2 : 3 / 2 * 9216 * (s + 1) ^ 2 * v * u ≤ 3 / 2 * 9216 * (2 * (u * v + 1)) * v * u := by
      have : 0 ≤ v * u := mul_nonneg hv0 hu0
      have := mul_le_mul_of_nonneg_right hsq this
      linarith only [this]
    have step3 : 3 / 2 * 9216 * (2 * (u * v + 1)) * v * u = 27648 * (u ^ 2 * v ^ 2 + u * v) := by
      ring
    have hu2W : u ^ 2 ≤ 9 * W ^ 2 := by
      have := pow_le_pow_left₀ hu0 hu2 2; linarith only [this]
    have t1 : u ^ 2 * v ^ 2 ≤ u ^ 2 * P := mul_le_mul_of_nonneg_left hvv (sq_nonneg u)
    have t2 : u * v ≤ u ^ 2 * P := by
      have := mul_le_mul_of_nonneg_left hvP hu0
      linarith only [this]
    have t3 : u ^ 2 * P ≤ 9 * W ^ 2 * P := mul_le_mul_of_nonneg_right hu2W hP0.le
    linarith
  have hEA : 0 ≤ additiveSquareEnergy Y u a :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hEA' : 96 / L ^ 2 * additiveSquareEnergy Y u a ≤
      497664 * (additiveSquareEnergy Y u a / L ^ 2) := by
    rw [show 96 / L ^ 2 * additiveSquareEnergy Y u a = 96 * (additiveSquareEnergy Y u a / L ^ 2)
      by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hEA (sq_nonneg _))
  calc additiveSquareEnergy Y u (fun m => a m / ((Real.log (m : ℝ) : ℝ) : ℂ))
      ≤ 96 / L ^ 2 * additiveSquareEnergy Y u a + (Y - Y / 4) * (2 * R ^ 2) := hE
    _ ≤ 497664 * (additiveSquareEnergy Y u a / L ^ 2) + 497664 * (W ^ 2 * P) := by linarith
    _ = _ := by ring

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The original proof never mentions its cap, so the proof is the original one.
   Original docstring follows.

 The prime power energy, exact twin of leaf_prime_power_energy.
CONDITIONAL ON leaf_prime_power_pointwise. The termwise bound squared times
3 Y / 4 is below 20 W^2 P^(-4), since log X ^ (4B + 2) is at most X ^ (7/48),
at most Y ^ (1/4), and W is at least Y ^ (5/8). -/
private theorem prime_power_energy_of_pointwise_wide_sl01q (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X1, h1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B + 2) (by norm_num : (0 : ℝ) < 7 / 48)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨20, max X1 4096, by norm_num, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4096 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log X with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  have hYp : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY16 : 16 ≤ Y := by
    have h1' : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
    have h3 : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set r := Y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hYp _
  have hr4 : r ^ 4 = Y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]; norm_num
  have hr3 : Y ^ (3 / 4 : ℝ) = r ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]; norm_num
  have hr1 : 1 ≤ r := by
    by_contra h; push_neg at h
    have := pow_lt_one₀ hr0.le h (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hW5 : r ^ 5 ≤ W ^ 2 := by
    have hw : Y ^ (5 / 8 : ℝ) ≥ 0 := Real.rpow_nonneg hYp.le _
    have e : (Y ^ (5 / 8 : ℝ)) ^ 2 = r ^ 5 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hYp.le]; norm_num
    rw [← e]; exact pow_le_pow_left₀ hw hW1 2
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < P := zpow_pos hLB _
  have hPeq : P * L ^ (4 * B) = 1 := by
    rw [hPdef, zpow_neg, zpow_ofNat, mul_comm (4 : ℝ) B, Real.rpow_mul hL0.le,
      Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hLB 4).ne'
  have hlo : L ^ (4 * B + 2) ≤ X ^ (7 / 48 : ℝ) := by
    have := h1 X hx1
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at this
  have hXr : X ^ (7 / 48 : ℝ) ≤ r := by
    rw [hr, hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have hPL : L ^ 2 ≤ r * P := by
    have e : L ^ (4 * B + 2) = L ^ (4 * B) * L ^ 2 := by
      rw [Real.rpow_add hL0, Real.rpow_two]
    have h := (hlo.trans hXr)
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hP0.le
    rw [← mul_assoc, hPeq, one_mul] at this
    linarith
  have hlogY : Real.log Y ≤ L := by
    rw [hYdef, windowY, Real.log_rpow hX0]
    nlinarith
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hYp.le _).trans hu1
  set K := (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y with hK
  have hpt : ∀ t ∈ Set.Icc (Y / 4) Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        (if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2 ≤
        K ^ 2 := fun t ht =>
    pow_le_pow_left₀ (norm_nonneg _) (leaf_prime_power_pointwise χ Y t u hY16 ht.1 hu0) 2
  have hE : additiveSquareEnergy Y u
      (fun m => if IsPrimePow m ∧ ¬ m.Prime then
        ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
      (Y - Y / 4) * K ^ 2 := by
    have hint : IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2)
        volume (Y / 4) Y := by
      have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            (if IsPrimePow m ∧ ¬ m.Prime then
              ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2) := by
        simp_rw [Finset.sum_filter]
        refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))
      refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖(if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖) ^ 2)).mono_fun'
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    have hm := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  -- size: (3Y/4) K^2 ≤ 20 W^2 P
  have hKr : K = (u / r ^ 3 + 2) * Real.log Y := by rw [hK, hr3]
  have hY' : Y = r ^ 4 := hr4.symm
  have hlg : Real.log Y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogY0 hlogY 2
  have hlgr : Real.log Y ^ 2 ≤ r * P := hlg.trans hPL
  have hu2 : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have key : (Y - Y / 4) * K ^ 2 ≤ 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := by
    rw [hKr, show Y - Y / 4 = r ^ 4 - r ^ 4 / 4 by rw [hY']]
    have e : (r ^ 4 - r ^ 4 / 4) * ((u / r ^ 3 + 2) * Real.log Y) ^ 2 =
        3 / 4 * (u / r + 2 * r ^ 2) ^ 2 * Real.log Y ^ 2 := by
      field_simp; ring
    rw [e]
    have hdv : (u / r) ^ 2 = u ^ 2 / r ^ 2 := div_pow _ _ _
    have hsq0 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have h := two_mul_le_add_sq a b
      have e : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
      rw [e]; linarith only [h]
    have hsq : (u / r + 2 * r ^ 2) ^ 2 ≤ 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) := by
      calc (u / r + 2 * r ^ 2) ^ 2 ≤ 2 * ((u / r) ^ 2 + (2 * r ^ 2) ^ 2) := hsq0 _ _
        _ = 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) := by rw [hdv]; ring
    have hl0 : 0 ≤ Real.log Y ^ 2 := sq_nonneg _
    calc 3 / 4 * (u / r + 2 * r ^ 2) ^ 2 * Real.log Y ^ 2
        ≤ 3 / 4 * (2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4)) * Real.log Y ^ 2 := by gcongr
      _ = 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := by ring
  have k1 : u ^ 2 / r ^ 2 * Real.log Y ^ 2 ≤ u ^ 2 * P := by
    have hq : Real.log Y ^ 2 / r ^ 2 ≤ P := by
      rw [div_le_iff₀ (pow_pos hr0 2)]
      have hrr : r ≤ r ^ 2 := by nlinarith only [hr1]
      have h' := mul_le_mul_of_nonneg_right hrr hP0.le
      linarith only [hlgr, h']
    calc u ^ 2 / r ^ 2 * Real.log Y ^ 2 = u ^ 2 * (Real.log Y ^ 2 / r ^ 2) := by ring
      _ ≤ u ^ 2 * P := mul_le_mul_of_nonneg_left hq (sq_nonneg u)
  have k2 : r ^ 4 * Real.log Y ^ 2 ≤ W ^ 2 * P := by
    calc r ^ 4 * Real.log Y ^ 2 ≤ r ^ 4 * (r * P) :=
          mul_le_mul_of_nonneg_left hlgr (pow_nonneg hr0.le 4)
      _ = r ^ 5 * P := by ring
      _ ≤ W ^ 2 * P := mul_le_mul_of_nonneg_right hW5 hP0.le
  have k3 : u ^ 2 * P ≤ 9 * W ^ 2 * P := by
    have := mul_le_mul_of_nonneg_right hu2 hP0.le; linarith
  have k4 : 0 ≤ W ^ 2 * P := mul_nonneg (sq_nonneg _) hP0.le
  calc _ ≤ (Y - Y / 4) * K ^ 2 := hE
    _ ≤ 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := key
    _ = 3 / 2 * (u ^ 2 / r ^ 2 * Real.log Y ^ 2 + 4 * (r ^ 4 * Real.log Y ^ 2)) := by ring
    _ ≤ 20 * W ^ 2 * P := by linarith

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The one step of the proof that needs a cap is Y at most X, and that step
   needs only epsilon at most five sixths. Every other step is the original one.
   Original docstring follows.

 The fixed window estimate is conditional on the primitive character
restriction of Liu and Zhan 1997, Lemma 5.1, pages 388 and 389. The exponent
71 / 120 uses their epsilon equal to 1 / 60 before passing from sqrt y to y. -/
private theorem liu_zhan_fixed_window_wide_sl01q
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hLZ : ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
            K * u ^ 2 / Real.log y ^ (4 * B)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  classical
  obtain ⟨K, y0, hK, hLZ⟩ := hLZ
  have log_large : ∀ᶠ X : ℝ in Filter.atTop,
      max (12 * Real.log 4) (2 ^ (B + 1)) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have modulus_large : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have scale_large : ∀ᶠ X : ℝ in Filter.atTop, 4 * max y0 2 ≤ windowY X ε :=
    (tendsto_rpow_atTop (by linarith : 0 < 7 / 12 + ε / 2)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (log_large.and (modulus_large.and (scale_large.and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))))
  refine ⟨2 * K * (2 : ℝ) ^ (4 * B) + 48, max X0 2, by positivity, ?_⟩
  intro X hX W _hWlo hW q hq hqP χ hχ u hul huu
  obtain ⟨hlog, hP2, hscale, hL1⟩ := hX0 X ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε
  set L := Real.log X
  set P := (L ^ B) ^ (-4 : ℤ)
  set c := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)
  have hY8 : 8 ≤ Y := by
    have h := mul_le_mul_of_nonneg_left (le_max_right y0 (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [h, hscale]
  have hY : 0 < Y := by linarith
  have hL : 0 < L := by linarith
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL _
  have hP0 : 0 < P := zpow_pos hLP _
  have hP16 : P ≤ 1 / 16 := by
    change (L ^ B) ^ (-4 : ℤ) ≤ _
    rw [zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (L ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
  have hP_inv : P = (L ^ (4 * B))⁻¹ := by
    change (L ^ B) ^ (-4 : ℤ) = _
    rw [zpow_neg, zpow_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num [mul_comm]
  have huP : u ≤ 3 * (Y * P) := le_trans huu (mul_le_mul_of_nonneg_left hW (by norm_num))
  have huY : u ≤ Y / 4 := by
    have h := mul_le_mul_of_nonneg_left hP16 hY.le
    linarith only [huP, h, hY]
  have hs : Real.sqrt Y ≤ u := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)).trans hul
  have hu : 0 ≤ u := (Real.sqrt_nonneg Y).trans hs
  have hlog_left : L ≤ 2 * Real.log (Y / 4) := by
    rw [Real.log_div hY.ne' (by norm_num), show Real.log Y = (7 / 12 + ε / 2) * L by
      exact Real.log_rpow (by linarith : 0 < X) _]
    have h := (le_max_left (12 * Real.log 4) (2 ^ (B + 1))).trans hlog
    nlinarith only [h, mul_nonneg hε.le hL.le]
  have hq_div : L ^ B ≤ (L / 2) ^ (B + 1) := by
    rw [Real.div_rpow hL.le (by norm_num), Real.rpow_add hL, Real.rpow_one,
      le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlog) hLP.le
  have dyadic_bound (y : ℝ) (hy1 : Y / 4 ≤ y) (hy2 : y ≤ Y) :
      dyadicSquareEnergy y u c ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P := by
    have hy : 0 < y := by linarith
    have hy0 : y0 ≤ y := by
      have h := mul_le_mul_of_nonneg_left (le_max_left y0 (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h, hscale, hy1]
    have hly : L ≤ 2 * Real.log y := by
      have h := Real.log_le_log (by positivity : 0 < Y / 4) hy1
      linarith
    have hly0 : 0 < Real.log y := by linarith
    have huy : y ^ (71 / 120 : ℝ) < u :=
      ((Real.rpow_le_rpow hy.le hy2 (by norm_num)).trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < Y)
          (by norm_num : (71 / 120 : ℝ) < 3 / 5))).trans_le hul
    have hqy : (q : ℝ) ≤ Real.log y ^ (B + 1) :=
      hqP.trans (hq_div.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)))
    calc
      _ ≤ K * u ^ 2 / Real.log y ^ (4 * B) :=
        hLZ y hy0 u huy (huY.trans hy1) q hq hqy χ hχ
      _ ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 / L ^ (4 * B) :=
        LeanLab.KumchevLiu2007.Split1122KLLemma34M1.log_saving_conv K u y L (4 * B) hK.le (by positivity) hL hly0 hly
      _ = K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P := by rw [hP_inv, div_eq_mul_inv]
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 2 * L := by
    intro m hm
    have hmem := (Finset.mem_filter.mp hm).2
    have hm0 : 0 < (m : ℝ) := (by positivity : 0 < Real.sqrt Y / 2).trans_le hmem.1
    have hmX : (m : ℝ) ≤ X := by
      have hYX : Y ≤ X := by
        calc
          Y ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = X := Real.rpow_one X
      have hprod : 0 ≤ (X - 1) * X := mul_nonneg (by linarith) (by linarith)
      have hroot : Real.sqrt Y ≤ X :=
        (Real.sqrt_le_left (by linarith)).2 (hYX.trans (by nlinarith only [hprod]))
      exact hmem.2.le.trans hroot
    unfold c squareCharacterCoefficient
    have hweight : ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ L := calc
      _ ≤ ArithmeticFunction.vonMangoldt m * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log m := by simpa only [mul_one] using ArithmeticFunction.vonMangoldt_le_log
      _ ≤ L := Real.log_le_log hm0 hmX
    have hcenter : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have edge : u * (2 * L * (u / Real.sqrt Y + 1)) ^ 2 ≤ 48 * u ^ 2 * P * L ^ 2 := by
    have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hunit : 1 ≤ u / Real.sqrt Y := (le_div_iff₀ hroot).2 (by simpa using hs)
    have hsquare :
        (2 * L * (u / Real.sqrt Y + 1)) ^ 2 ≤ (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
    calc
      _ ≤ u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 := mul_le_mul_of_nonneg_left hsquare hu
      _ = 16 * u ^ 2 * L ^ 2 * (u / Y) := by
        rw [show u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 =
          16 * u * L ^ 2 * (u / Real.sqrt Y) ^ 2 by ring,
          div_pow, Real.sq_sqrt hY.le]
        ring
      _ ≤ 16 * u ^ 2 * L ^ 2 * (3 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hY]
        linarith only [huP]
      _ = _ := by ring
  have hl := dyadic_bound (Y / 4) le_rfl (by linarith)
  have hr := dyadic_bound (Y / 2) (by linarith) (by linarith)
  have hdyadic : K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P ≤
      K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 := by
    nth_rw 1 [← mul_one (K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  refine (additiveSquareEnergy_le_dyadic_add_tail hY hu huY (by positivity) c hc).trans ?_
  calc
    _ ≤ K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 +
        K * (2 : ℝ) ^ (4 * B) * u ^ 2 * P * L ^ 2 +
        48 * u ^ 2 * P * L ^ 2 :=
      add_le_add (add_le_add (hl.trans hdyadic) (hr.trans hdyadic)) edge
    _ = _ := by ring

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The cited input is the same one, short_dyadic_mean_of_leaves of BlockSplit628.P10.
   Original docstring follows.

 LEAF: Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, one primitive character. Class HARD.
CITED, quoted by P0088 page 15 for A2.2 with primes. Lemma 5.1: for q at most
L ^ C and (sqrt y) ^ (1/6 + eps) < Q / sqrt y at most sqrt y, the sum over chi
mod q of the integral over (y, 2y] of the squared sum over t < m^2 at most
t + Q of Lambda(m, chi) chi(m) is O(Q^2 L^(-A)), Lambda(m, chi0) = Lambda(m) - 1.
Take one term, two dyadic ranges, A = 4B - 2. The cap m below sqrt Y is the
trivial bound u^3 log^2 X / Y. Proof omitted there, after Saffari and Vaughan. -/
private theorem vonMangoldt_primitive_energy_wide_sl01q (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 :=
  -- Job P10: split into four cited leaves in SPLIT_P10_vonMangoldt_energy.
  -- CONDITIONAL ON P10.leaf_P10_explicit_formula_difference,
  -- P10.leaf_P10_unit_height_count, P10.leaf_P10_zero_free_log_power and
  -- P10.leaf_P10_huxley_density.
  liu_zhan_fixed_window_wide_sl01q B ε hB hε hε'
    (LeanLab.KumchevLiu2007.BlockSplit628.P10.short_dyadic_mean_of_leaves B hB)

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The original proof never mentions its cap, so the proof is the original one.
   Original docstring follows.

 P0088 page 15, the removal of the von Mangoldt weight, exact twin of
leaf_block_square_prime_weight_removal. CONDITIONAL ON
leaf_vonMangoldt_div_log_energy and leaf_prime_power_energy. -/
private theorem block_square_prime_weight_removal_of_parts_wide_sl01q (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨C1, X1, hC1, h1⟩ := vonMangoldt_div_log_energy_of_freeze_wide_sl01q B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := prime_power_energy_of_pointwise_wide_sl01q B ε hB hε hε'
  obtain ⟨X3, h3⟩ := eventually_z0_le_squareWindow B ε hB hε
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) (max X3 1), by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hx4 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  rw [additiveSquareEnergy_congr (fun m hm => prime_coefficient_eq_vonMangoldt_div_log χ X B ε m
    (h3 X hx3 m hm).1 (h3 X hx3 m hm).2)]
  have hs := additiveSquareEnergy_sub_le hY0 u
    (fun m => squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
      ((Real.log (m : ℝ) : ℝ) : ℂ))
    (fun m => if IsPrimePow m ∧ ¬ m.Prime then
      ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)
  have e1 := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have e2 := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hE : 0 ≤ additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 :=
    div_nonneg (additiveSquareEnergy_nonneg hY0 _ _) (sq_nonneg _)
  have hP : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hx4) _) _)
  refine hs.trans ?_
  nlinarith

/- Private copy for job P13 of the theorem named below, made for
   the prime leaf, with the cap on epsilon moved from seven eighteenths to five
   sixths. The original proof never mentions its cap, so the proof is the original one.
   Original docstring follows.

 P0088 page 5 hypothesis A2.2 and page 15, the fixed window primitive
prime energy of leaf_block_square_prime_primitive_energy, assembled from
leaf_block_square_vonMangoldt_primitive_energy and
leaf_block_square_prime_weight_removal, using u at most 3 W. -/
private theorem block_square_prime_primitive_energy_of_parts_wide_sl01q (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := vonMangoldt_primitive_energy_wide_sl01q B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := block_square_prime_weight_removal_of_parts_wide_sl01q B ε hB hε hε'
  refine ⟨C2 * (9 * C1 + 1), max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log X ^ 2 := by positivity
  set P := (Real.log X ^ B) ^ (-4 : ℤ) with hPdef
  have hP : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg hL.le _) _
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have huW : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hR := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hdiv : additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 ≤ C1 * u ^ 2 * P := by
    rw [div_le_iff₀ hL2]
    exact hA
  calc _ ≤ C2 * (C1 * u ^ 2 * P + W ^ 2 * P) := hR.trans
        (mul_le_mul_of_nonneg_left (by linarith) hC2.le)
    _ ≤ C2 * (C1 * (9 * W ^ 2) * P + W ^ 2 * P) := by
        gcongr
    _ = C2 * (9 * C1 + 1) * W ^ 2 * P := by ring


/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15. CITED.
The statement of BlockSplit628.leaf_block_square_prime_primitive_energy for
epsilon above seven eighteenths and at most five sixths. The corrected prime
defect has the fixed window mean square bound for one primitive character.
Liu and Zhan Lemma 5.1 on pages 388 and 389 is the cited estimate before
removal of the von Mangoldt weight. PROVED here, thin. CONDITIONAL ON the
four leaves of BlockSplit628.P10 through short_dyadic_mean_of_leaves. -/
theorem leaf_prime_primitive_energy_upper (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  exact block_square_prime_primitive_energy_of_parts_wide_sl01q B ε hB (lt_trans (by norm_num) hεlo) hεhi

/-! ### Reduction of the semiprime leaf to its two cited inputs

The second leaf is open. For B at most one half it follows from the proved
sieve bound, which has no cap on epsilon. For B above one half it needs the two
leaves of SPLIT_P09_semiprime_energy, the nonprincipal and the principal energy of
the distinct semiprime indicator, and both are stated there with epsilon at most
seven eighteenths and are proved by sorry there. The two private theorems below
repeat the two proved assemblies of that chain with the cap widened to five
sixths. They take the two inputs as hypotheses, so they show that widening the
cap of those two leaves is the one step that closes the second leaf. -/

/- Private copy for job P13 of the theorem named below, made for
   the semiprime leaf. Its two cited inputs are hypotheses here, stated with the cap on
   epsilon widened from seven eighteenths to five sixths. The proof is the original one.
   Original docstring follows.

 P0088 page 5 hypothesis A2.2 and page 15. Assembly of the exact sealed
distinct semiprime statement from the nonprincipal and principal leaves.
A primitive character of conductor at least two is nonprincipal, so no model
is subtracted; at conductor one the character is trivial and the twisted sum is
the untwisted defect against the model. CONDITIONAL ON the two leaves above. -/
private theorem distinct_semiprime_of_p09_inputs_sl01q (B ε : ℝ)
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

/- Private copy for job P13 of the theorem named below, made for
   the semiprime leaf. Its input for B above one half is the theorem just above, and the
   bound for B at most one half is block_square_semiprime_energy_small_log_power,
   which has no cap on epsilon. The proof is the original one.
   Original docstring follows.

 LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 15.
Use the upper sieve for B at most one half. For larger B add the equal-factor
bound to the distinct prime energy. CONDITIONAL ON the distinct prime estimate. -/
private theorem semiprime_leaf_of_p09_inputs_sl01q (B ε : ℝ)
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
  obtain ⟨C, X₁, hC, henergy⟩ := distinct_semiprime_of_p09_inputs_sl01q B ε hB hBig hε hε' (hNP hBig) (hP hBig)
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

/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15. CITED.
The statement of BlockSplit628.leaf_block_square_semiprime_primitive_energy
for epsilon above seven eighteenths and at most five sixths. The semiprime
defect has the relative window mean square bound for one primitive
character, with the integral term of the page 15 model. OPEN. The private
theorem semiprime_leaf_of_p09_inputs_sl01q just above proves this statement from
the two leaves of SPLIT_P09_semiprime_energy with their cap on epsilon widened
from seven eighteenths to five sixths. -/
theorem leaf_semiprime_primitive_energy_upper (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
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
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-! ### The two primitive estimates on the whole range of epsilon -/

/-- P0088 page 5 hypothesis A2.2. The primitive prime estimate for every
epsilon at most five sixths. CONDITIONAL ON the existing leaf below seven
eighteenths and on leaf_prime_primitive_energy_upper above it. -/
theorem prime_primitive_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt ε (7 / 18) with h | h
  · exact leaf_block_square_prime_primitive_energy B ε hB hε h
  · exact leaf_prime_primitive_energy_upper B ε hB h hε'

/-- P0088 page 5 hypothesis A2.2. The primitive semiprime estimate for every
epsilon at most five sixths. CONDITIONAL ON the existing leaf below seven
eighteenths and on leaf_semiprime_primitive_energy_upper above it. -/
theorem semiprime_primitive_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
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
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt ε (7 / 18) with h | h
  · exact leaf_block_square_semiprime_primitive_energy B ε hB hε h
  · exact leaf_semiprime_primitive_energy_upper B ε hB h hε'

/-! ### The coefficient bound with no upper limit on epsilon -/

/-- P0088 page 7, the display before 27. The cutoff z0 lies between e and the
square root of each member of the square window, for all large X and every
positive epsilon. The proof of BlockSquareCoefficient628 does not use its
upper limit on epsilon. -/
theorem f2_ranges_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ m2 ∈ squareWindow (windowY X ε),
        Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ Real.sqrt (m2 : ℝ) := by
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

/-- P0088 page 15. The corrected square defect coefficients have norm at
most three on the square window for all large X and every positive epsilon. -/
theorem square_defect_bound_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X ≥ X0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε),
        ‖roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
          (if χ = 1 then ((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
            (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
  obtain ⟨X0, hX0⟩ := f2_ranges_wide B ε hB hε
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

/-! ### The relative window energy of one character -/

/-- P0088 page 5 hypothesis A2.2 and page 15. The corrected square defect of
one character has bounded relative window mean square at every width W
between Y to the five eighths and Y times P to the minus fourth, for every
epsilon at most five sixths. Counting handles the windows up to Y to the
three fifths. CONDITIONAL ON the two primitive estimates. -/
theorem square_relative_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ → δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (roughWeight (Task506b.z0 X B ε))
            (fun m => (f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, hprime⟩ := prime_primitive_energy_wide B ε hB hε hε'
  obtain ⟨C2, X2, hC2, hsemiprime⟩ := semiprime_primitive_energy_wide B ε hB hε hε'
  obtain ⟨X3, hwidth⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  obtain ⟨X4, hweights⟩ := Filter.eventually_atTop.mp
    ((blockSquareParts_eventually B ε hB hε).and (roughWeight_eventually_coprime B ε hε))
  obtain ⟨X5, hcoeff⟩ := square_defect_bound_wide B ε hB hε
  have hC : 0 < max 36 (2 * (8 * C1 + C2)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨max 36 (2 * (8 * C1 + C2)), max X1 (max X2 (max X3 (max X4 X5))), hC, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ δ hδ hδmax
  simp only [max_le_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4, hX5⟩ := hX
  obtain ⟨hX, hlog, -⟩ := hwidth X hX3
  obtain ⟨hparts, hcoprime⟩ := hweights X hX4
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Task506b.z0 X B ε
  let rough := roughWeight z
  let model : ℕ → ℂ := fun m => (f2Weight z (m : ℝ) : ℂ)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ rough model) ≤
    max 36 (2 * (8 * C1 + C2)) * W ^ 2 * P ^ (-4 : ℤ)
  by_cases hshort : δ * Y ≤ Y ^ (3 / 5 : ℝ)
  · calc
      _ ≤ 36 * W ^ 2 * P ^ (-4 : ℤ) :=
        relativeSquareEnergy_short_le hY hδ.le hshort hWlo hP hlog (hcoeff X hX5 χ)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (zpow_nonneg hP.le _)
  have hδlo : Y ^ (3 / 5 : ℝ) ≤ δ * Y := (lt_of_not_ge hshort).le
  let w1 := blockSquarePrimeWeight X B ε
  let w2 := blockSquareSemiprimeWeight X B ε
  let f1 : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let f2 : ℕ → ℂ := fun m => ((f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ rough model) =
      relativeSquareEnergy Y δ (fun m =>
        squareCharacterCoefficient χ w1 f1 m + squareCharacterCoefficient χ w2 f2 m) := by
    apply relativeSquareEnergy_congr
    intro m hm
    have hw : rough m = w1 m + w2 m := hparts m hm
    unfold squareCharacterCoefficient
    rw [hw]
    by_cases hχ : χ = 1
    · simp only [ite_eq_left hχ, f1, f2, model, Complex.ofReal_sub]
      ring
    · simp only [ite_eq_right hχ, sub_zero, add_mul]
  have hsupp (m : ℕ) (hm : m ∈ squareWindow Y) (hne : w1 m ≠ 0 ∨ w2 m ≠ 0) :
      m.Coprime q := by
    apply hcoprime q (by omega) hqP m
    change roughWeight (Task506b.z0 X B ε) m ≠ 0
    rw [hparts m hm]
    change w1 m + w2 m ≠ 0
    have h1 : w1 m = 0 ∨ w1 m = 1 := by
      unfold w1 blockSquarePrimeWeight
      split_ifs <;> simp
    have h2 : w2 m = 0 ∨ w2 m = 1 := by
      unfold w2 blockSquareSemiprimeWeight
      split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [h1, h2] at hne
    · simp [h1, h2]
    · simp [h1, h2]
    · norm_num [h1, h2]
  have : NeZero q := ⟨by omega⟩
  have hprimitive (w f : ℕ → ℂ) (hw : ∀ m ∈ squareWindow Y, w m ≠ 0 → m.Coprime q) :
      relativeSquareEnergy Y δ (squareCharacterCoefficient χ w f) =
        relativeSquareEnergy Y δ (squareCharacterCoefficient χ.primitiveCharacter w f) :=
    relativeSquareEnergy_congr fun m hm => squareCharacterCoefficient_primitive χ w f m (hw m hm)
  have hd : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hdP : (χ.conductor : ℝ) ≤ P :=
    (by exact_mod_cast Nat.le_of_dvd (show 0 < q by omega) χ.conductor_dvd_level :
      (χ.conductor : ℝ) ≤ q).trans hqP
  have hY0 : 0 < Y := by linarith
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδmax
  have h1 : relativeSquareEnergy Y δ (squareCharacterCoefficient χ.primitiveCharacter w1 f1) ≤
      8 * (C1 * W ^ 2 * P ^ (-4 : ℤ)) := by
    apply relativeSquareEnergy_le_additive hY0 hδ
    intro u hu
    exact hprime X hX1 W hWlo hWhi χ.conductor hd hdP χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive u (hδlo.trans hu.1)
      (hu.2.trans (mul_le_mul_of_nonneg_left hδW (by norm_num)))
  have h2 := hsemiprime X hX2 W hWlo hWhi χ.conductor hd hdP χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive δ hδ hδlo hδmax
  calc
    _ = _ := hsplit
    _ ≤ 2 * relativeSquareEnergy Y δ (squareCharacterCoefficient χ w1 f1) +
          2 * relativeSquareEnergy Y δ (squareCharacterCoefficient χ w2 f2) :=
      relativeSquareEnergy_add_le (by linarith) _ _
    _ ≤ 2 * (8 * (C1 * W ^ 2 * P ^ (-4 : ℤ))) + 2 * (C2 * W ^ 2 * P ^ (-4 : ℤ)) := by
      rw [hprimitive w1 f1 (fun m hm h => hsupp m hm (Or.inl h)),
        hprimitive w2 f2 (fun m hm h => hsupp m hm (Or.inr h))]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = (2 * (8 * C1 + C2)) * W ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (zpow_nonneg hP.le _)

/-! ### Displays 18 to 20 on the low slice -/

/-- P0088 pages 5 and 6, hypothesis A2.2 and displays 18 to 20, on the low
theta2 slice for every epsilon at most five sixths. Gallagher smoothing and
character orthogonality turn the relative window energy into the mean square
of the square discrepancy on the major arcs. CONDITIONAL ON the two primitive
estimates. -/
theorem square_major_mean_square_low_theta (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α -
          S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
        C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨D, X1, hD, hrel⟩ := square_relative_energy_wide B ε hB hε hε'
  obtain ⟨X0, hcoeff⟩ := square_defect_bound_wide B ε hB hε
  refine ⟨2 * (π ^ 2 * (81 + 1728 * D)), by positivity, ?_⟩
  filter_upwards [Task800.low_theta_major_widths B ε η hB.le hε hη,
    Task800.low_theta_square_widths B ε η hB hε hη,
    roughWeight_eventually_coprime B ε hε, eventually_ge_atTop X0, eventually_ge_atTop X1]
    with X hwidth hRbounds hcop hX0 hX1
  intro H hlo hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hX : 3 ≤ X := hwidth.1
  have hXpos : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hP : 1 ≤ P := Real.one_le_rpow
    ((Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX)) hB.le
  have hH := (hwidth.2 H hlo hhi).2.2.2.1
  refine Task800.square_major_energy_of_character_energy hP hH (by positivity)
    (fun q hq hqP => hcop q (by omega) hqP) fun q hq hqP χ => ?_
  let R := (q : ℝ) * (H / P)
  let c := squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ))
  obtain ⟨hRlo, hRhi⟩ := hRbounds.2.2 H hlo hhi q hq hqP
  have hR : Real.sqrt Y ≤ R := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)).trans hRlo
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3 := hcoeff X hX0 χ
  exact Task800.square_fourier_energy_of_relative c hY hP hR hRhi hD.le hc
    fun δ hδ hδR => hrel X hX1 R hRlo hRhi q hq hqP χ δ hδ hδR

/-- P0088 page 6 display 20, the second term of display 28, on the low
theta2 slice. This is the statement of Task768e.leaf_termB_low_theta.
Cauchy and Parseval reduce it to the mean square of the square discrepancy.
CONDITIONAL ON the two primitive estimates, with no sorry of its own. -/
theorem termB_low_theta_of_leaves :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨D, hD, hE⟩ := square_major_mean_square_low_theta B ε η hB hε hε56 hη
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hE
  refine ⟨Real.sqrt (2 * D), max a 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXa : a ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact Task800.major_termB_of_square_mean_square hYX hY1 hP hD.le n (ha X hXa H hlo hhi)

#print axioms f2_ranges_wide
#print axioms square_defect_bound_wide
#print axioms square_relative_energy_wide
#print axioms square_major_mean_square_low_theta
#print axioms termB_low_theta_of_leaves

end LeanLab.KumchevLiu2007.P13
