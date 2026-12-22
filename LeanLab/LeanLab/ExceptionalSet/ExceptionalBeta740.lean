import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SumIntegralComparisons

/-!
Bhowmik and Grimmelt page 20, display 5.4.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open MeasureTheory Real Finset

/-- The continuous main term for the exceptional character contribution in display 5.4. -/
theorem archimedean_beta_main_term {N β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    (∫ t in (0 : ℝ)..N, t ^ (β - 1) * (N - t) ^ (β - 1)) =
      Real.Gamma β ^ 2 / Real.Gamma (2 * β) * N ^ (2 * β - 1) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in (0 : ℝ)..N, (t : ℂ) ^ ((β : ℂ) - 1) *
          ((N : ℂ) - t) ^ ((β : ℂ) - 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hN.le
      intro t ht
      dsimp only
      rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
      push_cast
      rfl
    _ = _ := by
      rw [Complex.betaIntegral_scaled _ _ hN,
        Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
      rw [two_mul, pow_two, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_cpow hN.le, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast
      ring

/-- For even N = 2k the positive integer sum in display 5.4 is strictly
below the gamma expression. The midpoint gives a lower bound for the gap.
Twice the integral on the first unit interval gives an upper bound. -/
theorem discrete_beta_error_bounds (k : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    let D := Real.Gamma β ^ 2 / Real.Gamma (2 * β) * (2 * (k : ℝ)) ^ (2 * β - 1) -
      ∑ j ∈ Ico 1 (2 * k), (j : ℝ) ^ (β - 1) * (2 * (k : ℝ) - j) ^ (β - 1)
    ((k : ℝ) ^ (β - 1)) ^ 2 ≤ D ∧ D ≤ 2 * (k : ℝ) ^ (β - 1) / β := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let f (t : ℝ) := t ^ (β - 1) * (2 * (k : ℝ) - t) ^ (β - 1)
  have hsym (t : ℝ) : f (2 * (k : ℝ) - t) = f t := by
    dsimp [f]
    rw [sub_sub_cancel, mul_comm]
  have hint : IntervalIntegrable f volume 0 k := by
    apply (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)).mul_continuousOn
    apply ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
    intro t ht
    rw [Set.uIcc_of_le hkpos.le] at ht
    exact Or.inl (ne_of_gt (show 0 < 2 * (k : ℝ) - t by linarith [ht.2]))
  have hant : AntitoneOn f (Set.Ioc 0 k) := by
    intro a ha b hb hab
    dsimp [f]
    rw [← Real.mul_rpow hb.1.le (by linarith [hb.2] : 0 ≤ 2 * (k : ℝ) - b),
        ← Real.mul_rpow ha.1.le (by linarith [ha.2] : 0 ≤ 2 * (k : ℝ) - a)]
    apply Real.rpow_le_rpow_of_nonpos (mul_pos ha.1 (by linarith [ha.2]))
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab)
          (show 0 ≤ 2 * (k : ℝ) - a - b by linarith [ha.2, hb.2])]
    · linarith
  have hquad : ∑ j ∈ Ico 1 (k + 1), f j ≤ ∫ t in (0 : ℝ)..k, f t := by
    have h := AntitoneOn.sum_le_integral_of_integrableOn (x₀ := 0) (a := k)
      (by simpa using hant) (by simpa using
        (intervalIntegrable_iff_integrableOn_Icc_of_le hkpos.le).mp hint)
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [Nat.add_comm] using h
  have hother : IntervalIntegrable f volume k (2 * k) := by
    have h := (hint.comp_sub_left (2 * (k : ℝ))).symm
    simpa only [hsym, sub_zero, show 2 * (k : ℝ) - k = k by ring] using h
  have hparts : (∫ t in (0 : ℝ)..(2 * k), f t) = 2 * ∫ t in (0 : ℝ)..k, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint hother]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (k : ℝ)) f (2 * k)
    simp only [hsym, sub_zero, show 2 * (k : ℝ) - k = k by ring] at h
    linarith
  have href : ∑ j ∈ Ico 1 k, f j = ∑ j ∈ Ico (k + 1) (2 * k), f j := by
    have h := Finset.sum_Ico_reflect (fun j : ℕ => f j) 1 (m := k) (n := 2 * k) (by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega, Nat.add_sub_cancel] at h
    rw [← h]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (by have := (mem_Ico.mp hj).2; omega), Nat.cast_mul, Nat.cast_ofNat, hsym]
  have hsplit := Finset.sum_Ico_consecutive (f := fun j : ℕ => f j)
    (show 1 ≤ k + 1 by omega) (show k + 1 ≤ 2 * k by omega)
  have hmid : f k = ((k : ℝ) ^ (β - 1)) ^ 2 := by
    simp only [f, show 2 * (k : ℝ) - k = k by ring, pow_two]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hf01 : IntervalIntegrable f volume 0 1 := hint.mono_set (by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hkpos.le]
    exact Set.Icc_subset_Icc le_rfl hk1)
  have hf1k : IntervalIntegrable f volume 1 k := hint.mono_set (by
    rw [Set.uIcc_of_le hk1, Set.uIcc_of_le hkpos.le]
    exact Set.Icc_subset_Icc zero_le_one le_rfl)
  have hleft : (∫ t in (1 : ℝ)..k, f t) ≤ ∑ j ∈ Ico 1 k, f j := by
    have hdec : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) k) :=
      hant.mono fun t ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩
    simpa using hdec.integral_le_sum_Ico hk
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (β - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hend : (∫ t in (0 : ℝ)..1, f t) ≤ (k : ℝ) ^ (β - 1) / β := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, t ^ (β - 1) * (k : ℝ) ^ (β - 1) := by
        apply intervalIntegral.integral_mono_on zero_le_one hf01 (hpow.mul_const _)
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1 _)
        apply Real.rpow_le_rpow_of_nonpos hkpos _ (by linarith)
        linarith [ht.2]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, Real.one_rpow, Real.zero_rpow hβ.ne', sub_zero]
        ring
  have hhalf := intervalIntegral.integral_add_adjacent_intervals hf01 hf1k
  dsimp only
  rw [← archimedean_beta_main_term (by positivity) hβ]
  change _ ≤ (∫ t in (0 : ℝ)..(2 * k), f t) - (∑ j ∈ Ico 1 (2*k), f j) ∧
    (∫ t in (0 : ℝ)..(2 * k), f t) - (∑ j ∈ Ico 1 (2*k), f j) ≤ _
  rw [hparts, ← hsplit, ← href, ← hmid, Finset.sum_Ico_succ_top hk]
  rw [Finset.sum_Ico_succ_top hk] at hquad
  have hnon : 0 ≤ f k := by rw [hmid]; positivity
  rw [mul_div_assoc]
  constructor <;> linarith only [hquad, hleft, hend, hhalf, hnon]

/-- Without replacing the discrete sum by an integral, equal opposite coefficients
leave a remainder between one and one plus twice the relative zero gap times N log N. -/
theorem exceptional_discrete_cancellation {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≤ 1) :
    let D := (N : ℝ) - ∑ j ∈ Ico 1 N, (j : ℝ) ^ (β - 1) * ((N : ℝ) - j) ^ (β - 1)
    1 ≤ D ∧ D ≤ 1 + 2 * (1 - β) * N * Real.log N := by
  dsimp only
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  let f (j : ℕ) := (j : ℝ) ^ (β - 1) * ((N : ℝ) - j) ^ (β - 1)
  let d := 2 * (1 - β) * Real.log N
  have hd : 0 ≤ d := by
    dsimp [d]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hβ)) (Real.log_nonneg hN1)
  have hweight (j : ℕ) (hj : j ∈ Ico 1 N) : 1 - d ≤ f j ∧ f j ≤ 1 := by
    obtain ⟨hj1, hjN⟩ := mem_Ico.mp hj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjNr : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    have hcompl : (1 : ℝ) ≤ (N : ℝ) - j := by linarith
    have hexp : (N : ℝ) ^ (β - 1) * (N : ℝ) ^ (β - 1) = exp (-d) := by
      rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
      dsimp [d]
      congr 1
      ring
    constructor
    · calc
        1 - d ≤ exp (-d) := by linarith only [Real.add_one_le_exp (-d)]
        _ = _ := hexp.symm
        _ ≤ f j := mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (j : ℝ)) (by linarith) (by linarith))
          (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (N : ℝ) - j)
            (by linarith) (by linarith)) (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg (by linarith) _)
    · exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hjr (by linarith))
        (Real.rpow_le_one_of_one_le_of_nonpos hcompl (by linarith))
        (Real.rpow_nonneg (by linarith) _)
        zero_le_one).trans_eq (one_mul 1)
  have hc : ((Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by rw [Nat.card_Ico, Nat.cast_sub hN]; norm_num
  have hlow := sum_le_sum (fun j hj => (hweight j hj).1)
  have hupp := sum_le_sum (fun j hj => (hweight j hj).2)
  simp only [sum_const, nsmul_eq_mul, hc, mul_one] at hlow hupp
  change 1 ≤ (N : ℝ) - ∑ j ∈ Ico 1 N, f j ∧ (N : ℝ) - ∑ j ∈ Ico 1 N, f j ≤ _
  have he : 2 * (1 - β) * (N : ℝ) * Real.log N = N * d := by dsimp [d]; ring
  rw [he]
  constructor <;> nlinarith only [hlow, hupp, hd]

end LeanLab.ExceptionalSet.BG2026
