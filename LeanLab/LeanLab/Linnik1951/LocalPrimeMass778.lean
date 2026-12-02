/-
P0093 page 166 equation 9.1. Audit of the reduced denominator condition.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Audit1622
import LeanLab.Linnik1951.Decomp519a
import LeanLab.Linnik1951.HalfPhase453
import LeanLab.Linnik1951.PROOF_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

open Filter MeasureTheory
open scoped Topology

/-- P0093 page 155 equation 2.3 at denominator two. The contribution from the prime
two stays bounded. The arc of radius one over N at one half has square mass
at least a positive constant times N over log squared N. This audits the
principal term in equation 9.1 on page 166. -/
theorem half_arc_core_mass778 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ∫ α in Set.Icc ((1 : ℝ) / 2 - 1 / (N : ℝ)) (1 / 2 + 1 / (N : ℝ)),
          ‖primeFourier111 N α‖ ^ 2 := by
  obtain ⟨c, hc, N0, hcore⟩ := unit_core_lower_proved1129p3
  have hsmall := Real.isLittleO_log_id_atTop.bound
    (show 0 < Real.sqrt (c / 32) by positivity)
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (max N0 1),
    tendsto_natCast_atTop_atTop.eventually hsmall] with N hN hlogSmall
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos hNr
  let r := 1 / (N : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hab : -r ≤ r := by linarith
  have hunit : c * (N : ℝ) / Real.log N ^ 2 ≤
      ∫ z in -r..r, ‖primeFourier111 N z‖ ^ 2 := by
    refine (hcore N (by omega)).trans
      ((intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab).trans_eq ?_)
    apply intervalIntegral.integral_congr
    intro z _
    beta_reduce
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpoint (z : ℝ) : ‖primeFourier111 N z‖ ^ 2 ≤
      2 * ‖primeFourier111 N (z + 1 / 2)‖ ^ 2 + 8 := by
    have he : Real.exp (-(2 : ℝ) / N) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hNp.le)
    have hnorm : ‖primeFourier111 N (z + 1 / 2) + primeFourier111 N z‖ ≤ 2 := by
      rw [prime_half_shift453 N hN1 z, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2 by norm_num)
    have htri := norm_sub_le (primeFourier111 N (z + 1 / 2) + primeFourier111 N z)
      (primeFourier111 N (z + 1 / 2))
    rw [add_sub_cancel_left] at htri
    have hnormShift : ‖primeFourier111 N z‖ ≤ ‖primeFourier111 N (z + 1 / 2)‖ + 2 :=
      htri.trans (by linarith)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnormShift 2).trans
      (by nlinarith [sq_nonneg (‖primeFourier111 N (z + 1 / 2)‖ - 2)])
  have hcont := continuous_prime_fourier111 N hN1
  have hcontShift : Continuous (fun z : ℝ => ‖primeFourier111 N (z + 1 / 2)‖ ^ 2) :=
    (hcont.comp (continuous_id.add continuous_const)).norm.pow 2
  have hdouble : IntervalIntegrable (fun z : ℝ => 2 * ‖primeFourier111 N (z + 1 / 2)‖ ^ 2)
      volume (-r) r := (continuous_const.mul hcontShift).intervalIntegrable _ _
  have hconstant : IntervalIntegrable (fun _ : ℝ => (8 : ℝ)) volume (-r) r := intervalIntegrable_const
  have hcompare : (∫ z in -r..r, ‖primeFourier111 N z‖ ^ 2) ≤
      ∫ z in -r..r, 2 * ‖primeFourier111 N (z + 1 / 2)‖ ^ 2 + 8 :=
    intervalIntegral.integral_mono_on hab ((hcont.norm.pow 2).intervalIntegrable _ _)
      (hdouble.add hconstant) (fun z _ => hpoint z)
  rw [intervalIntegral.integral_add hdouble hconstant, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hcompare
  rw [intervalIntegral.integral_comp_add_right (fun z : ℝ => ‖primeFourier111 N z‖ ^ 2) (1 / 2),
    show -r + 1 / 2 = 1 / 2 - r by ring,
    show r + 1 / 2 = 1 / 2 + r by ring,
    intervalIntegral.integral_of_le (by linarith : 1 / 2 - r ≤ 1 / 2 + r),
    ← integral_Icc_eq_integral_Ioc] at hcompare
  have hl : Real.log N ≤ Real.sqrt (c / 32) * (N : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos hNp, id_eq] using hlogSmall
  have hlsq : Real.log N ^ 2 ≤ (c / 32) * (N : ℝ) ^ 2 := by
    calc _ ≤ (Real.sqrt (c / 32) * (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlog.le hl 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have herror : (16 : ℝ) / N ≤ c * (N : ℝ) / Real.log N ^ 2 / 2 := by
    rw [div_div, div_le_div_iff₀ hNp (by positivity)]
    nlinarith [hlsq]
  have herr : (r - -r) * 8 = 16 / (N : ℝ) := by dsimp [r]; ring
  rw [herr] at hcompare
  have hscale : c / 4 * (N : ℝ) / Real.log N ^ 2 =
      (c * (N : ℝ) / Real.log N ^ 2) / 4 := by ring
  rw [hscale]
  change _ ≤ ∫ α in Set.Icc ((1 : ℝ) / 2 - r) (1 / 2 + r), ‖primeFourier111 N α‖ ^ 2
  linarith only [hunit.trans hcompare, herror]

set_option maxHeartbeats 800000 in
/-- Audit of the reduced rational requirement before P0093 page 166 equation 9.1.
Even with the strict minor bound on the written denominator, the old pure error
bound fails when the fraction is allowed to reduce to one half. -/
theorem strict_denominator_half_arc_counterexample778 (B : ℝ) (N0 : ℕ) :
    ∃ N q : ℕ, ∃ a : ℤ, N0 < N ∧ 2 ≤ q ∧
      (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) ∧
      ¬ ((q : ℤ) ∣ a) ∧ (a : ℝ) / (q : ℝ) = 1 / 2 ∧
      B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 <
        ∫ α in Set.Icc ((a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))
            ((a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖primeFourier111 N α‖ ^ 2 := by
  obtain ⟨c, hc, hcore⟩ := half_arc_core_mass778
  let K := max B 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hcore.and (Audit1622.eventual_facts (K / c) (by positivity)))
  have hwitness : ∃ N q a : ℕ, max N0 T < N ∧ 2 ≤ q ∧ q = 2 * a ∧
      (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    let k := max (max N0 T) 1 + 1
    let x := 2 * k
    have hx : 2 ≤ x := by dsimp [x, k]; omega
    have hxLarge : max N0 T < x := by dsimp [x, k]; omega
    have hxN : x ≤ x ^ 70 := Nat.le_self_pow (by decide) x
    have hxq : x ≤ x ^ 9 := Nat.le_self_pow (by decide) x
    obtain ⟨hqQ, hqτ⟩ := Task519.denominator_range519 x hx
    exact ⟨x ^ 70, x ^ 9, k * x ^ 8, hxLarge.trans_le hxN, hx.trans hxq,
      by dsimp [x]; ring, hqQ, hqτ⟩
  obtain ⟨N, q, a, hsize, hq2, haq, hqQ, hqτ⟩ := hwitness
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have haqZ : (q : ℤ) = 2 * (a : ℤ) := by exact_mod_cast haq
  have haZ : (0 : ℤ) < a := by
    exact_mod_cast (show 0 < a by omega)
  have hndvd : ¬ ((q : ℤ) ∣ (a : ℤ)) := by
    intro hd
    have := Int.le_of_dvd haZ hd
    omega
  have hfrac : (((a : ℤ) : ℝ) / (q : ℝ)) = 1 / 2 := by
    have he : (q : ℝ) = 2 * (a : ℝ) := by exact_mod_cast haq
    push_cast
    apply (div_eq_iff hqpos.ne').mpr
    linarith
  obtain ⟨hlower, hl1, _, _, _, hfast⟩ := hT N (by omega)
  let τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ)
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hqτN : (q : ℝ) * τ ≤ N := calc
    _ ≤ τ * τ := mul_le_mul_of_nonneg_right hqτ hτpos.le
    _ = (N : ℝ) ^ (2 / 7 : ℝ) := by
      change (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) = _
      rw [← Real.rpow_add hNpos, show (1 / 7 : ℝ) + 1 / 7 = 2 / 7 by norm_num]
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num)
    _ = N := Real.rpow_one _
  have hradius : 1 / (N : ℝ) ≤ 1 / ((q : ℝ) * τ) :=
    one_div_le_one_div_of_le (mul_pos hqpos hτpos) hqτN
  have hcont := (continuous_prime_fourier111 N hN1).norm.pow 2
  have hmono : (∫ α in Set.Icc ((1 : ℝ) / 2 - 1 / (N : ℝ)) (1 / 2 + 1 / (N : ℝ)),
      ‖primeFourier111 N α‖ ^ 2) ≤
        ∫ α in Set.Icc (1 / 2 - 1 / ((q : ℝ) * τ)) (1 / 2 + 1 / ((q : ℝ) * τ)),
          ‖primeFourier111 N α‖ ^ 2 :=
    setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ h => Set.Icc_subset_Icc (by linarith only [hradius]) (by linarith only [hradius]) h)
  have hlog : 0 < Real.log N := zero_lt_one.trans_le hl1
  have hpow := pow_le_pow_right₀ hl1 (show 15 ≤ 16 by decide)
  have hfast' : (K / c) * Real.log N ^ 15 < τ := by
    calc
      _ ≤ (K / c) * Real.log N ^ 16 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 6912 * (K / c) * Real.log N ^ 16 := by
        nlinarith [mul_nonneg (show 0 ≤ K / c by positivity) (show 0 ≤ Real.log N ^ 16 by positivity)]
      _ < τ := hfast
  have hscale : K * Real.log N ^ 15 < c * τ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hfast'
    simpa only [mul_comm τ c] using hfast'
  have hbound : K * (N : ℝ) / ((q : ℝ) * τ) * Real.log N ^ 13 <
      c * (N : ℝ) / Real.log N ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (mul_pos hqpos hτpos) (by positivity)]
    calc
      _ = (K * Real.log N ^ 15) * (N : ℝ) := by ring
      _ < (c * τ) * (N : ℝ) := mul_lt_mul_of_pos_right hscale hNpos
      _ = 1 * (c * (N : ℝ) * τ) := by ring
      _ ≤ (q : ℝ) * (c * (N : ℝ) * τ) := mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ = _ := by ring
  have hBK : B * (N : ℝ) / ((q : ℝ) * τ) * Real.log N ^ 13 ≤
      K * (N : ℝ) / ((q : ℝ) * τ) * Real.log N ^ 13 := by
    gcongr
    exact le_max_left _ _
  refine ⟨N, q, (a : ℤ), by omega, hq2, hqQ, hqτ, hndvd, hfrac, ?_⟩
  rw [hfrac]
  exact (hBK.trans_lt hbound).trans_le (hlower.trans hmono)

end LeanLab.Linnik1951
