import LeanLab.BHP1997.WindowIntegrability308
import LeanLab.BHP1997.Route1129MeanSquareModulusOne
import LeanLab.BHP1997.S64PerronBase

/-!
P0069 page 3, display 1.9. Integrating the moving windows against the
reciprocal of the center recovers the total mass on the dyadic interval.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Task308

open MeasureTheory Set

/-- Each coefficient enters the moving windows for the same logarithmic
length. The reciprocal weight makes the integrated sum a constant multiple
of the total coefficient mass. -/
theorem short_window_weighted_integral {Y z : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (S : Finset ℕ) (hS : ∀ m ∈ S, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) (a : ℕ → ℝ) :
    (∫ y in (Y / 2)..(3 * Y),
      y⁻¹ * ∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m) =
      Real.log (1 + z) * ∑ m ∈ S, a m := by
  classical
  let I (m : ℕ) := Icc ((m : ℝ) / (1 + z)) (m : ℝ)
  let f (m : ℕ) := (I m).indicator (fun y : ℝ => y⁻¹ * a m)
  have hdiv : 0 < 1 + z := by linarith
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hweight : ContinuousOn (fun y : ℝ => y⁻¹) (uIcc (Y / 2) (3 * Y)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ (fun y hy => (lt_of_lt_of_le (half_pos hY) hy.1).ne')
  have hint (m : ℕ) : IntervalIntegrable (f m) volume (Y / 2) (3 * Y) := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp
      ((hweight.mul continuousOn_const).intervalIntegrable)).indicator measurableSet_Icc
  have hsum (y : ℝ) :
      y⁻¹ * (∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m) =
        ∑ m ∈ S, f m y := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmem : y ∈ I m ↔ y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z := by
      simp only [I, mem_Icc, div_le_iff₀ hdiv]
      rw [mul_add, mul_one, and_comm]
    by_cases hy : y ∈ I m
    · simp [f, hy, hmem.mp hy]
    · have hfalse := mt hmem.mpr hy
      simp only [ite_eq_right hfalse, mul_zero, f, Set.indicator_of_notMem hy]
  have hterm (m : ℕ) (hm : m ∈ S) :
      (∫ y in (Y / 2)..(3 * Y), f m y) = Real.log (1 + z) * a m := by
    obtain ⟨hlo, hhi⟩ := hS m hm
    have hm0 := hY.trans hlo
    have hlow : Y / 2 < (m : ℝ) / (1 + z) := by
      apply (lt_div_iff₀ hdiv).2
      nlinarith only [hlo, mul_nonneg hY.le (sub_nonneg.mpr hz1)]
    have hup : (m : ℝ) / (1 + z) ≤ (m : ℝ) := div_le_self hm0.le (by linarith)
    have hsub : I m ⊆ Ioc (Y / 2) (3 * Y) := by
      intro y hy
      exact ⟨hlow.trans_le hy.1, hy.2.trans (hhi.trans (by linarith))⟩
    calc
      (∫ y in (Y / 2)..(3 * Y), f m y) = ∫ y in I m, y⁻¹ * a m := by
        change (∫ y in (Y / 2)..(3 * Y), (I m).indicator (fun u : ℝ => u⁻¹ * a m) y) = _
        rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Icc,
          Measure.restrict_restrict_of_subset hsub]
      _ = ∫ y in ((m : ℝ) / (1 + z))..(m : ℝ), y⁻¹ * a m := by
        change (∫ y in Icc ((m : ℝ) / (1 + z)) (m : ℝ), y⁻¹ * a m) = _
        rw [intervalIntegral.integral_of_le hup, integral_Icc_eq_integral_Ioc]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_inv_of_pos (by positivity) hm0]
        congr 2
        field_simp
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (fun m _ => hint m), Finset.mul_sum]
  exact Finset.sum_congr rfl hterm

/-- Cauchy-Schwarz bounds the recovered total mass by the moving-window
second moment and the square of the logarithmic window length. -/
theorem short_window_total_mass_sq {Y z : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (S : Finset ℕ) (hS : ∀ m ∈ S, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) (a : ℕ → ℝ) :
    (Real.log (1 + z) * ∑ m ∈ S, a m) ^ 2 ≤
      (10 / Y) * ∫ y in (Y / 2)..(3 * Y),
        (∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m) ^ 2 := by
  classical
  let F (y : ℝ) := ∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m
  let μ := volume.restrict (Ioc (Y / 2) (3 * Y))
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hmeas : Measurable F := by
    have h := Complex.continuous_re.measurable.comp
      (window_sum_measurable S (fun m => (a m : ℂ)) z)
    convert h using 1
    funext y
    simp only [Function.comp_apply, ← Complex.ofReal_sum, Complex.ofReal_re, F]
  have hF2 : IntervalIntegrable (fun y => F y ^ 2) volume (Y / 2) (3 * Y) := by
    simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, F] using
      window_sum_sq_intervalIntegrable S (fun m => (a m : ℂ)) z (Y / 2) (3 * Y)
  have hLp : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    exact (intervalIntegrable_iff.mp hF2).mono_set (by rw [uIoc_of_le hab])
  have hF : IntervalIntegrable F volume (Y / 2) (3 * Y) := by
    rw [intervalIntegrable_iff, uIoc_of_le hab]
    exact hLp.integrable (by norm_num)
  have hweight : ContinuousOn (fun y : ℝ => y⁻¹) (uIcc (Y / 2) (3 * Y)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ (fun y hy => (lt_of_lt_of_le (half_pos hY) hy.1).ne')
  have hi := hF.continuousOn_mul hweight
  have hle := intervalIntegral.integral_mono_on hab hi.abs (hF.abs.const_mul (2 / Y))
    (fun y (hy : y ∈ Icc (Y / 2) (3 * Y)) => by
      have hy0 := (half_pos hY).trans_le hy.1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hy0)]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hy0 (half_pos hY)).2 hy.1 |>.trans_eq (by ring)) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hle
  have htotal := (intervalIntegral.abs_integral_le_integral_abs hab).trans hle
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr (by norm_num)) (by simpa using hLp)
    (show MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ from memLp_const 1)
  have hpowTwo (u : ℝ) : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_natCast u 2
  simp only [Real.norm_eq_abs, abs_one, mul_one, hpowTwo,
    sq_abs, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul] at hCS
  have hvol : μ.real univ = 5 * Y / 2 := by
    dsimp only [μ]
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab)]
    ring
  have hCS' : (∫ y in (Y / 2)..(3 * Y), |F y|) ≤
      Real.sqrt (∫ y in (Y / 2)..(3 * Y), F y ^ 2) * Real.sqrt (5 * Y / 2) := by
    simp only [intervalIntegral.integral_of_le hab]
    change (∫ y, |F y| ∂μ) ≤ Real.sqrt (∫ y, F y ^ 2 ∂μ) * Real.sqrt (5 * Y / 2)
    simpa only [hvol, one_pow, mul_one] using hCS
  have hE : 0 ≤ ∫ y in (Y / 2)..(3 * Y), F y ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have h := htotal.trans (mul_le_mul_of_nonneg_left hCS' (by positivity))
  rw [show (∫ y in (Y / 2)..(3 * Y), y⁻¹ * F y) = _ from
    short_window_weighted_integral hY hz hz1 S hS a] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt (by positivity)]
  change (2 / Y) ^ 2 * ((∫ y in (Y / 2)..(3 * Y), F y ^ 2) * (5 * Y / 2)) =
    (10 / Y) * (∫ y in (Y / 2)..(3 * Y), F y ^ 2)
  field_simp
  ring

/-- Display 1.9 controls the full centered sum on the reference interval
at modulus one. Use a window parameter equal to Q divided by Y. -/
theorem short_mean_square_total_mass {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (hθ : 0 < 11 / 20 + ε) (hms : ShortMeanSquare ε v b) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ DecompC165b.sieveQ ε x →
      |∑ m ∈ DecompC165b.rightInterval ε x, (b x m - v / Real.log (x ^ (11 / 20 + ε)))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀⟩ := short_mean_square_modulus_one hms (show 0 < 2 * A by linarith)
  let C := max (max C₀ 2) (Real.sqrt (40 * max C₀ 0))
  refine ⟨C, fun x hx hq => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let Q : ℝ := DecompC165b.sieveQ ε x
  let J := DecompC165b.rightInterval ε x
  let a (m : ℕ) := b x m - v / Real.log Y
  let z := Q / Y
  let L := Real.log x
  have hx2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) hθ.le
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hQ : 0 < Q := by
    change (0 : ℝ) < ↑(DecompC165b.sieveQ ε x)
    exact_mod_cast (show 0 < DecompC165b.sieveQ ε x by omega)
  have hz : 0 < z := div_pos hQ hY
  have hQY : Q ≤ Y :=
    (S64LowExcCharNP.sieveQ_le_sixteenth hY1).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 16 : ℝ) ≤ 1))
  have hz1 : z ≤ 1 := (div_le_one hY).2 hQY
  have hJ (m : ℕ) (hm : m ∈ J) : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact ⟨Nat.lt_of_floor_lt hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩
  have hA' : L ^ (-(2 * A)) = (L ^ (-A)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (Real.log_nonneg (by linarith))]
    congr 1
    push_cast
    ring
  have hC₀x : C₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hE := hC₀ x hC₀x hq z
    (by change Q / (6 * Y) ≤ Q / Y
        exact div_le_div_of_nonneg_left hQ.le hY (by linarith))
    (by change Q / Y ≤ 6 * Q / Y
        exact div_le_div_of_nonneg_right (by linarith) hY.le)
  rw [show Real.log x ^ (-(2 * A)) = (L ^ (-A)) ^ 2 from hA'] at hE
  have hE' : (∫ y in (Y / 2)..(3 * Y),
      (∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m) ^ 2) ≤
      C₀ * Q ^ 2 * Y * (L ^ (-A)) ^ 2 := by
    simpa only [Y, Q, J, a, L, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hE
  have hlog : z / 2 ≤ Real.log (1 + z) := by
    have hd : 0 < 1 + z := by linarith
    have hp : z / 2 ≤ 1 - (1 + z)⁻¹ := by
      rw [show 1 - (1 + z)⁻¹ = z / (1 + z) by field_simp; ring]
      exact div_le_div_of_nonneg_left hz.le hd (by linarith)
    exact hp.trans (Real.one_sub_inv_le_log_of_pos hd)
  have hmass := (short_window_total_mass_sq hY hz.le hz1 J hJ a).trans
    (mul_le_mul_of_nonneg_left hE' (by positivity))
  have hlogmass : z / 2 * |∑ m ∈ J, a m| ≤ Real.log (1 + z) * |∑ m ∈ J, a m| :=
    mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
  have hsq := (pow_le_pow_left₀ (by positivity : 0 ≤ z / 2 * |∑ m ∈ J, a m|) hlogmass 2)
  rw [mul_pow, sq_abs, mul_pow, sq_abs] at hsq
  rw [mul_pow] at hmass
  have hbound := hsq.trans hmass
  have hres : (∑ m ∈ J, a m) ^ 2 ≤ 40 * max C₀ 0 * Y ^ 2 * (L ^ (-A)) ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (half_pos hz) 2)
    refine hbound.trans ?_
    calc
      _ ≤ 10 / Y * (max C₀ 0 * Q ^ 2 * Y * (L ^ (-A)) ^ 2) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by dsimp [z]; field_simp; ring
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hp : 0 ≤ Real.sqrt (40 * max C₀ 0) * Y * L ^ (-A) := by positivity
  have hs : |∑ m ∈ J, a m| ≤ Real.sqrt (40 * max C₀ 0) * Y * L ^ (-A) := by
    apply (sq_le_sq₀ (abs_nonneg _) hp).1
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 40 * max C₀ 0)]
    exact hres
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hY.le) (Real.rpow_nonneg hL _))

end LeanLab.BHP1997.Task308
