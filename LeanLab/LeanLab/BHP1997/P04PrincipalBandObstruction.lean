/-
P0069 page 43 display 5.2. Bounded coefficients with small prefixes
can retain a fixed proportion of the weighted band energy.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.DecompC165d

open Complex MeasureTheory

/-- A logarithmic modulation has small unweighted prefixes. The integral
and the unit-step quadrature error give the two terms.
Auxiliary to P0069 page 43 display 5.2. -/
theorem p04_modulated_prefix_bound {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (hM : M ≤ 2 * N)
    {U : ℝ} (hU : 0 < U) :
    ‖∑ m ∈ Finset.Ioc N M, (m : ℂ) ^ ((U : ℂ) * I)‖ ≤ 3 * (N : ℝ) / U + U := by
  let s : ℂ := (U : ℂ) * I
  let f (x : ℝ) : ℂ := (x : ℂ) ^ s
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsRe : s.re = 0 := by simp [s]
  have hsNorm : ‖s‖ = U := by simp [s, Complex.norm_real, Real.norm_eq_abs, hU.le]
  have hsNe : s ≠ 0 := norm_pos_iff.mp (hsNorm ▸ hU)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (s * (t : ℂ) ^ (s - 1)) t :=
    hasDerivAt_ofReal_cpow_const ht.ne' hsNe
  have hInt {a b : ℝ} (ha : (N : ℝ) ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    exact (hd t (hN'.trans_le (ha.trans ht.1))).continuousAt.continuousWithinAt
  have hLocal (a : ℝ) (ha : (N : ℝ) ≤ a) :
      ‖f (a + 1) - ∫ t in a..(a + 1), f t‖ ≤ U / (N : ℝ) := by
    have hInterval : a ≤ a + 1 := by linarith
    have hIconst : (∫ t in a..(a + 1), f (a + 1)) = f (a + 1) := by
      simp [intervalIntegral.integral_const]
    rw [← hIconst, ← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hInt ha hInterval)]
    have hbound (t : ℝ) (ht : t ∈ Set.uIoc a (a + 1)) :
        ‖f (a + 1) - f t‖ ≤ U / (N : ℝ) := by
      rw [Set.uIoc_of_le hInterval] at ht
      have hderiv (x : ℝ) (hx : x ∈ Set.Icc t (a + 1)) :
          HasDerivWithinAt f (s * (x : ℂ) ^ (s - 1)) (Set.Icc t (a + 1)) x :=
        (hd x (hN'.trans_le (ha.trans (ht.1.le.trans hx.1)))).hasDerivWithinAt
      have hderivBound (x : ℝ) (hx : x ∈ Set.Ico t (a + 1)) :
          ‖s * (x : ℂ) ^ (s - 1)‖ ≤ U / (N : ℝ) := by
        have hxN : (N : ℝ) ≤ x := ha.trans (ht.1.le.trans hx.1)
        rw [norm_mul, hsNorm, Complex.norm_cpow_eq_rpow_re_of_pos (hN'.trans_le hxN)]
        have hr : (s - 1).re = -1 := by simp [hsRe]
        rw [hr, Real.rpow_neg_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hN' hxN) hU.le
      have hh := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hderivBound (a + 1)
        ⟨ht.2, le_rfl⟩
      have hlen : a + 1 - t ≤ 1 := by linarith [ht.1]
      exact hh.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlen (div_nonneg hU.le hN'.le))
    simpa only [add_sub_cancel_left, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hApprox (m : ℕ) (hm : N ≤ m) :
      ‖(∑ k ∈ Finset.Ioc N m, f k) - ∫ t in (N : ℝ)..(m : ℝ), f t‖ ≤
        ((m : ℝ) - N) * (U / N) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
      have hplus : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hm,
        Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one,
        ← intervalIntegral.integral_add_adjacent_intervals (hInt le_rfl hm') (hInt hm' hplus)]
      calc
        _ = ‖((∑ k ∈ Finset.Ioc N m, f k) - ∫ t in (N : ℝ)..(m : ℝ), f t) +
            (f ((m : ℝ) + 1) - ∫ t in (m : ℝ)..((m : ℝ) + 1), f t)‖ := by congr 1; ring
        _ ≤ ((m : ℝ) - N) * (U / N) + U / N :=
          (norm_add_le _ _).trans (add_le_add ih (hLocal m hm'))
        _ = _ := by ring
  have hM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hM'' : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hM
  have hQuadr : ‖(∑ m ∈ Finset.Ioc N M, f m) - ∫ t in (N : ℝ)..(M : ℝ), f t‖ ≤ U := by
    refine (hApprox M hNM).trans ?_
    calc
      _ ≤ (N : ℝ) * (U / N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U := by field_simp
  have hIntegral : ‖∫ t in (N : ℝ)..(M : ℝ), f t‖ ≤ 3 * (N : ℝ) / U := by
    have hsRe' : (s + 1).re = 1 := by simp [hsRe]
    have hsIm : (s + 1).im = U := by simp [s]
    have hsDen : U ≤ ‖s + 1‖ := by simpa [hsIm, abs_of_pos hU] using Complex.abs_im_le_norm (s + 1)
    have he : (∫ t in (N : ℝ)..(M : ℝ), f t) =
        (((M : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)) / (s + 1) :=
      integral_cpow (r := s) (Or.inl (by linarith [hsRe]))
    rw [he, norm_div]
    calc
      _ ≤ (‖((M : ℝ) : ℂ) ^ (s + 1)‖ + ‖((N : ℝ) : ℂ) ^ (s + 1)‖) / ‖s + 1‖ :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ = ((M : ℝ) + N) / ‖s + 1‖ := by
        simp only [Complex.norm_cpow_eq_rpow_re_of_pos (hN'.trans_le hM'),
          Complex.norm_cpow_eq_rpow_re_of_pos hN', hsRe', Real.rpow_one]
      _ ≤ (3 * (N : ℝ)) / U :=
        (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hU hsDen)
  have hSum : ‖∑ m ∈ Finset.Ioc N M, f m‖ ≤ U + 3 * (N : ℝ) / U := by
    have hn := norm_add_le ((∑ m ∈ Finset.Ioc N M, f m) - ∫ t in (N : ℝ)..(M : ℝ), f t)
      (∫ t in (N : ℝ)..(M : ℝ), f t)
    rw [sub_add_cancel] at hn
    exact hn.trans (add_le_add hQuadr hIntegral)
  simpa only [f, s, Complex.ofReal_natCast, add_comm] using hSum

/-- These complex coefficients have both small prefixes and a fixed fraction
of the weighted energy on a unit band. Auxiliary to P0069 page 43 display 5.2. -/
theorem p04_bounded_band_lower {N : ℕ} (hN : 0 < N) {U R : ℝ}
    (hU : 0 < U) (hR : U + 1 ≤ R) :
    ∃ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) ∧
      (∫ t in U..(U + 1), ‖∑ m ∈ Finset.Ioc N (2 * N),
        a m * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)‖ ^ 2 / (R ^ 2 + t ^ 2)) ≥
        (N : ℝ) / (16 * R ^ 2) ∧
      ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
        ‖∑ m ∈ Finset.Ioc N M, a m‖ ≤ 3 * (N : ℝ) / U + U := by
  let S := Finset.Ioc N (2 * N)
  let δ : ℕ → ℝ := fun m => Real.log ((m : ℝ) / N)
  let a : ℕ → ℂ := fun m => Complex.exp ((U * δ m : ℝ) * I)
  let F : ℝ → ℂ := fun t => ∑ m ∈ S,
    a m * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) * Complex.exp (-(t * δ m : ℝ) * I)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hRpos : 0 < R := by linarith
  have hS : S.card = N := by
    dsimp [S]
    rw [Nat.card_Ioc]
    omega
  have hPrefix (M : ℕ) (hNM : N ≤ M) (hM : M ≤ 2 * N) :
      ‖∑ m ∈ Finset.Ioc N M, a m‖ ≤ 3 * (N : ℝ) / U + U := by
    let w := Complex.exp ((-(U * Real.log (N : ℝ)) : ℝ) * I)
    have hw : ‖w‖ = 1 := by
      simp only [w, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, Real.exp_zero]
    have he (m : ℕ) (hm : m ∈ Finset.Ioc N M) :
        a m = w * (m : ℂ) ^ ((U : ℂ) * I) := by
      have hm' : (0 : ℝ) < m := hNpos.trans (by exact_mod_cast (Finset.mem_Ioc.mp hm).1)
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
      dsimp [a, δ, w]
      rw [Real.log_div hm'.ne' hNpos.ne', Complex.cpow_def_of_ne_zero hmc,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm'.le, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, norm_mul, hw, one_mul]
    exact p04_modulated_prefix_bound hN hNM hM hU
  refine ⟨a, fun m => by simp [a, Complex.norm_exp], ?_, hPrefix⟩
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc U (U + 1)) :
      (N : ℝ) / 8 ≤ ‖F t‖ ^ 2 := by
    let w : ℝ := (2 * (N : ℝ)) ^ (-(1 / 2) : ℝ)
    have hw : 0 ≤ w := by positivity
    have hTerm (m : ℕ) (hm : m ∈ S) :
        w / 2 ≤ (a m * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * δ m : ℝ) * I)).re := by
      obtain ⟨hmL, hmU⟩ := Finset.mem_Ioc.mp hm
      have hmL' : (N : ℝ) < m := by exact_mod_cast hmL
      have hmU' : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hmU
      have hratio : (m : ℝ) / N ≤ 2 := (div_le_iff₀ hNpos).mpr hmU'
      have hratio1 : 1 ≤ (m : ℝ) / N := (one_le_div hNpos).mpr hmL'.le
      have hδ0 : 0 ≤ δ m := Real.log_nonneg hratio1
      have hδ1 : δ m ≤ 1 := by
        have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < (m : ℝ) / N)
        dsimp [δ]
        linarith
      have hdiff : |U - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hphase : |(U - t) * δ m| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hδ0]
        simpa using mul_le_mul hdiff hδ1 hδ0 (by norm_num : (0 : ℝ) ≤ 1)
      have hcos : 1 / 2 ≤ Real.cos ((U - t) * δ m) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hphase 2
        rw [sq_abs] at hsq
        linarith [Real.one_sub_sq_div_two_le_cos (x := (U - t) * δ m)]
      have hphaseEq :
          (a m * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
            Complex.exp (-(t * δ m : ℝ) * I)) =
          Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
            Complex.exp ((((U - t) * δ m : ℝ) : ℂ) * I) := by
        dsimp only [a]
        rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hphaseEq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hwt : w ≤ (m : ℝ) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (hNpos.trans hmL') hmU' (by norm_num)
      nlinarith [mul_le_mul hwt hcos (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Real.rpow_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) _)]
    have hsum : (N : ℝ) * (w / 2) ≤ (F t).re := by
      change _ ≤ Complex.re (∑ m ∈ S, _)
      rw [Complex.re_sum]
      simpa only [Finset.sum_const, nsmul_eq_mul, hS] using Finset.sum_le_sum hTerm
    have hnorm : (N : ℝ) * (w / 2) ≤ ‖F t‖ := hsum.trans (Complex.re_le_norm _)
    have hw2 : w ^ 2 = (2 * (N : ℝ))⁻¹ := by
      rw [show (w ^ 2 : ℝ) = w ^ (2 : ℝ) by norm_num [Real.rpow_two]]
      dsimp [w]
      rw [← Real.rpow_mul (by positivity)]
      rw [show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
    have hval : ((N : ℝ) * (w / 2)) ^ 2 = (N : ℝ) / 8 := by
      calc
        _ = (N : ℝ) ^ 2 * w ^ 2 / 4 := by ring
        _ = _ := by rw [hw2]; field_simp; norm_num
    rw [← hval]
    exact pow_le_pow_left₀ (by positivity) hnorm 2
  have hC : Continuous F := by
    unfold F
    refine continuous_finsetSum _ (fun m _ => ?_)
    fun_prop
  have hI : IntervalIntegrable (fun t : ℝ => ‖F t‖ ^ 2 / (R ^ 2 + t ^ 2)) volume U (U + 1) :=
    ((hC.norm.pow 2).div (by fun_prop) (fun t => ne_of_gt (by positivity))).intervalIntegrable _ _
  calc
    _ = ∫ t in U..(U + 1), (N : ℝ) / (16 * R ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in U..(U + 1), ‖F t‖ ^ 2 / (R ^ 2 + t ^ 2) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) hI
      intro t ht
      have ht0 : 0 ≤ t := hU.le.trans ht.1
      have htR : t ≤ R := ht.2.trans hR
      have hDen : 0 < R ^ 2 + t ^ 2 := by positivity
      have hDenLe : R ^ 2 + t ^ 2 ≤ 2 * R ^ 2 := by
        have := pow_le_pow_left₀ ht0 htR 2
        linarith
      calc
        _ = ((N : ℝ) / 8) / (2 * R ^ 2) := by ring
        _ ≤ ((N : ℝ) / 8) / (R ^ 2 + t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hDen hDenLe
        _ ≤ _ := div_le_div_of_nonneg_right (hPoint t ht) hDen.le

/-- The same obstruction holds for real coefficients. Splitting the complex
coefficients into real and imaginary parts loses at most a factor of four.
Auxiliary to the weighted moment in P0069 page 43 display 5.2. -/
theorem p04_real_bounded_band_lower {N : ℕ} (hN : 0 < N) {U R : ℝ}
    (hU : 0 < U) (hR : U + 1 ≤ R) :
    ∃ a : ℕ → ℝ, (∀ m, |a m| ≤ 1) ∧
      (∫ t in U..(U + 1), ‖∑ m ∈ Finset.Ioc N (2 * N),
        (a m : ℂ) * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)‖ ^ 2 / (R ^ 2 + t ^ 2)) ≥
        (N : ℝ) / (64 * R ^ 2) ∧
      ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
        |∑ m ∈ Finset.Ioc N M, a m| ≤ 3 * (N : ℝ) / U + U := by
  let S := Finset.Ioc N (2 * N)
  let F (a : ℕ → ℂ) (t : ℝ) : ℂ := ∑ m ∈ S,
    a m * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
      Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)
  let E (a : ℕ → ℂ) := ∫ t in U..(U + 1), ‖F a t‖ ^ 2 / (R ^ 2 + t ^ 2)
  obtain ⟨a, ha, hlarge, hPrefix⟩ := p04_bounded_band_lower hN hU hR
  change (N : ℝ) / (16 * R ^ 2) ≤ E a at hlarge
  let ar (m : ℕ) : ℂ := (a m).re
  let ai (m : ℕ) : ℂ := (a m).im
  have hF (t : ℝ) : F a t = F ar t + I * F ai t := by
    dsimp only [F]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [← Complex.re_add_im (a m)]
    dsimp only [ar, ai]
    ring
  have hRpos : 0 < R := by linarith
  have hInt (b : ℕ → ℂ) :
      IntervalIntegrable (fun t => ‖F b t‖ ^ 2 / (R ^ 2 + t ^ 2)) volume U (U + 1) := by
    have hcont : Continuous (F b) := by
      unfold F
      refine continuous_finsetSum _ (fun m _ => ?_)
      fun_prop
    exact ((hcont.norm.pow 2).div (by fun_prop)
      (fun t => ne_of_gt (by positivity))).intervalIntegrable _ _
  have hEnergy : E a ≤ 2 * (E ar + E ai) := by
    have he : 2 * (E ar + E ai) =
        ∫ t in U..(U + 1), (2 : ℝ) * (‖F ar t‖ ^ 2 / (R ^ 2 + t ^ 2) +
          ‖F ai t‖ ^ 2 / (R ^ 2 + t ^ 2)) := by
      dsimp only [E]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hInt ar) (hInt ai)]
    rw [he]
    apply intervalIntegral.integral_mono_on (by linarith) (hInt a)
      (((hInt ar).add (hInt ai)).const_mul 2)
    intro t _
    have hnorm := norm_add_le (F ar t) (I * F ai t)
    rw [← hF, norm_mul, norm_I, one_mul] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hpt : ‖F a t‖ ^ 2 ≤ 2 * (‖F ar t‖ ^ 2 + ‖F ai t‖ ^ 2) := by
      nlinarith [sq_nonneg (‖F ar t‖ - ‖F ai t‖)]
    simpa only [← add_div, ← mul_div_assoc] using
      div_le_div_of_nonneg_right hpt (by positivity : 0 ≤ R ^ 2 + t ^ 2)
  have hrate : (N : ℝ) / (16 * R ^ 2) = 4 * ((N : ℝ) / (64 * R ^ 2)) := by ring
  by_cases har : (N : ℝ) / (64 * R ^ 2) ≤ E ar
  · refine ⟨fun m => (a m).re, fun m => (Complex.abs_re_le_norm _).trans (ha m), har, ?_⟩
    intro M hNM hM
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (hPrefix M hNM hM)
  · refine ⟨fun m => (a m).im, fun m => (Complex.abs_im_le_norm _).trans (ha m), ?_, ?_⟩
    · change (N : ℝ) / (64 * R ^ 2) ≤ E ai
      linarith
    · intro M hNM hM
      rw [← Complex.im_sum]
      exact (Complex.abs_im_le_norm _).trans (hPrefix M hNM hM)

/-- A bound by one on real coefficients gives no positive logarithmic saving
uniformly over the unit bands in this example. Auxiliary to P0069 page 43 display 5.2. -/
theorem p04_no_uniform_bounded_band_saving {A : ℝ} (hA : 0 < A) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 4 ≤ N → ∀ a : ℕ → ℝ, (∀ m, |a m| ≤ 1) →
      let R := Real.sqrt (N : ℝ)
      let U := R / 2
      (∀ M : ℕ, N ≤ M → M ≤ 2 * N →
        |∑ m ∈ Finset.Ioc N M, a m| ≤ 3 * (N : ℝ) / U + U) →
      (∫ t in U..(U + 1), ‖∑ m ∈ Finset.Ioc N (2 * N),
        (a m : ℂ) * Complex.ofReal ((m : ℝ) ^ (-(1 / 2) : ℝ)) *
          Complex.exp (-(t * Real.log ((m : ℝ) / N) : ℝ) * I)‖ ^ 2 / (R ^ 2 + t ^ 2)) ≤
        C * (N : ℝ) / R ^ 2 * Real.log (N : ℝ) ^ (-A) := by
  rintro ⟨C, hC⟩
  have hDecay : Filter.Tendsto (fun x : ℝ => C * Real.log x ^ (-A)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := C)).mul ((tendsto_rpow_neg_atTop hA).comp Real.tendsto_log_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hDecay.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 64 by norm_num)))
  let N := max 4 ⌈M⌉₊
  have hN4 : 4 ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans
    (Nat.cast_le.mpr (le_max_right 4 ⌈M⌉₊))
  let R := Real.sqrt (N : ℝ)
  let U := R / 2
  have hR2 : 2 ≤ R := by
    have hfour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hfour]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN4)
  obtain ⟨a, ha, hLower, hPrefix⟩ := p04_real_bounded_band_lower hNpos
    (U := U) (R := R) (by dsimp [U]; positivity) (by dsimp [U]; linarith)
  have hlog := hM (N : ℝ) hNM
  have hUpper := hC N hN4 a ha hPrefix
  apply (not_lt_of_ge hLower)
  calc
    _ ≤ C * (N : ℝ) / R ^ 2 * Real.log (N : ℝ) ^ (-A) := hUpper
    _ = (C * Real.log (N : ℝ) ^ (-A)) * ((N : ℝ) / R ^ 2) := by ring
    _ < (1 / 64) * ((N : ℝ) / R ^ 2) := mul_lt_mul_of_pos_right hlog (by positivity)
    _ = _ := by ring



end LeanLab.BHP1997.DecompC165d
