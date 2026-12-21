/- AI wrote this Lean code. Bordignon and Starichkova, journal p. 1234.
   Binary Goldbach is open. -/
import Mathlib.NumberTheory.AbelSummation
import LeanLab.BS2022GRH.ReciprocalInterval887
import LeanLab.BS2022GRH.Thm6Factor

namespace LeanLab.BS2022GRH.ReciprocalWeight887

open Real Finset MeasureTheory intervalIntegral
open LeanLab.AlmostPrimes.MertensRS320 LeanLab.Common.ThetaWindow

private theorem weighted_abel_upper (hD : DusartThm52k2) {a b D : ℝ}
    (ha : 10 ^ 10 ≤ a) (hab : a ≤ b) (hbD : b < D) :
    (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
      (log D - log (k : ℝ))⁻¹ * (1 / (k : ℝ))) ≤
      (∫ t in a..b, (log D - log t)⁻¹ * (1 / (t * log t))) +
        (2 * (0.01 / log a ^ 2)) * (log D - log b)⁻¹ := by
  let H : ℝ → ℝ := fun t => (log D - log t)⁻¹
  let H' : ℝ → ℝ := fun t => 1 / (t * (log D - log t) ^ 2)
  let A : ℝ → ℝ := fun t => log (log t) + B
  let A' : ℝ → ℝ := fun t => 1 / (t * log t)
  let E : ℝ := 0.01 / log a ^ 2
  let c : ℕ → ℝ := fun k => if k.Prime then 1 / (k : ℝ) else 0
  have ha1 : 1 < a := by linarith
  have hC (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = S t := by
    have hset : Icc 0 ⌊t⌋₊ = range (⌊t⌋₊ + 1) := by
      ext j
      simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
      omega
    simp only [c, S, hset, sum_filter]
  have ht1 (t : ℝ) (ht : t ∈ Set.Icc a b) : 1 < t := ha1.trans_le ht.1
  have hgap (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < log D - log t :=
    sub_pos.mpr (log_lt_log (by linarith [ht1 t ht]) (ht.2.trans_lt hbD))
  have hdH (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt H (H' t) t := by
    have ht0 : 0 < t := by linarith [ht1 t ht]
    convert (((hasDerivAt_const t (log D)).sub (hasDerivAt_log ht0.ne')).inv
      (hgap t ht).ne') using 1
    dsimp [H']
    field_simp
    ring
  have hdA (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt A (A' t) t := by
    have ht0 : 0 < t := by linarith [ht1 t ht]
    simpa [A, A', one_div, div_eq_mul_inv, mul_comm] using
      (((hasDerivAt_log ht0.ne').log (log_pos (ht1 t ht)).ne').add_const B)
  have hHc : ContinuousOn H' (Set.Icc a b) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ht0 : 0 < t := by linarith [ht1 t ht]
    exact continuousAt_const.div
      (continuousAt_id.mul ((continuousAt_const.sub (continuousAt_log ht0.ne')).pow 2))
      (mul_ne_zero ht0.ne' (pow_ne_zero _ (hgap t ht).ne'))
  have hAc : ContinuousOn A' (Set.Icc a b) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ht0 : 0 < t := by linarith [ht1 t ht]
    exact continuousAt_const.div (continuousAt_id.mul (continuousAt_log ht0.ne'))
      (mul_ne_zero ht0.ne' (log_pos (ht1 t ht)).ne')
  have hiH : IntervalIntegrable H' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hHc.integrableOn_Icc
  have hiA : IntervalIntegrable A' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hAc.integrableOn_Icc
  have hdH' (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt H (H' t) t :=
    hdH t (by simpa only [Set.uIcc_of_le hab] using ht)
  have hdA' (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt A (A' t) t :=
    hdA t (by simpa only [Set.uIcc_of_le hab] using ht)
  have hiHA := hiH.mul_continuousOn
    (continuousOn_of_forall_continuousAt (fun t ht => (hdA' t ht).continuousAt))
  have hiHS : IntervalIntegrable (fun t => H' t * S t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [hC] using integrableOn_mul_sum_Icc c (m := 0) (by linarith : 0 ≤ a) hHc.integrableOn_Icc
  have hiDeriv : IntegrableOn (deriv H) (Set.Icc a b) := by
    apply hHc.integrableOn_Icc.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hdH t ht).deriv.symm
  have hAbel := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab
    (fun t ht => (hdH t ht).differentiableAt) hiDeriv
  have hiEq :
      (∫ t in Set.Ioc a b, deriv H t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
        ∫ t in a..b, H' t * S t := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hdH t ⟨ht.1.le, ht.2⟩).deriv, hC]
  rw [hC, hC, hiEq] at hAbel
  have hsum : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, H k * (1 / (k : ℝ))) =
      ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, H k * c k := by
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases ht : t.Prime <;> simp [c, ht]
  have herr (t : ℝ) (ht : t ∈ Set.Icc a b) : |S t - A t| ≤ E := by
    have h := mertens_explicit hD (ha.trans ht.1)
    have hlog := log_le_log (by linarith : 0 < a) ht.1
    have he := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.01)
      (sq_pos_of_pos (log_pos ha1)) (pow_le_pow_left₀ (log_pos ha1).le hlog 2)
    exact (show |S t - A t| ≤ 0.01 / log t ^ 2 by
      simpa only [A, sub_add_eq_sub_sub] using h).trans he
  have hiE : IntervalIntegrable (fun t => H' t * E) volume a b := hiH.mul_const E
  have hiLower := hiHA.sub hiE
  have hiLe := intervalIntegral.integral_mono_on hab hiLower hiHS
    (fun t ht => by
      have h := (abs_le.mp (herr t ht)).1
      have hH'0 : 0 ≤ H' t :=
        div_nonneg zero_le_one (mul_nonneg (by linarith [ht1 t ht]) (sq_nonneg _))
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) hH'0)
  rw [intervalIntegral.integral_sub hiHA hiE, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdH' hiH] at hiLe
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdH' hdA' hiH hiA
  have hba := (abs_le.mp (herr b ⟨hab, le_rfl⟩)).2
  have haa := (abs_le.mp (herr a ⟨le_rfl, hab⟩)).1
  have HB : 0 ≤ H b := inv_nonneg.mpr (hgap b ⟨hab, le_rfl⟩).le
  have HA : 0 ≤ H a := inv_nonneg.mpr (hgap a ⟨le_rfl, hab⟩).le
  change _ ≤ (∫ t in a..b, H t * A' t) + (2 * E) * H b
  rw [hsum, hAbel, hparts]
  linarith [mul_le_mul_of_nonneg_left (show S b ≤ A b + E by linarith) HB,
    mul_le_mul_of_nonneg_left (show A a - E ≤ S a by linarith) HA]

private theorem weighted_integral (a b D : ℝ) (ha : 1 < a) (hab : a ≤ b) (hbD : b < D) :
    (∫ t in a..b, (log D - log t)⁻¹ * (1 / (t * log t))) =
      ((log (log b) - log (log D - log b)) -
        (log (log a) - log (log D - log a))) / log D := by
  have hD : 1 < D := (ha.trans_le hab).trans hbD
  have hguards (t : ℝ) (ht : t ∈ Set.Icc a b) :
      0 < t ∧ 0 < log t ∧ 0 < log D - log t := by
    have h := ha.trans_le ht.1
    exact ⟨by linarith, log_pos h, sub_pos.mpr (log_lt_log (by linarith) (ht.2.trans_lt hbD))⟩
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => (log (log x) - log (log D - log x)) / log D)
        ((log D - log t)⁻¹ * (1 / (t * log t))) t := by
    obtain ⟨ht0, hlt, hgap⟩ := hguards t (by simpa only [Set.uIcc_of_le hab] using ht)
    have hlog := hasDerivAt_log ht0.ne'
    have h1 := hlog.log hlt.ne'
    have h2 := (((hasDerivAt_const t (log D)).sub hlog).log hgap.ne')
    convert (h1.sub h2).div_const (log D) using 1
    dsimp only [Pi.sub_apply]
    field_simp [(log_pos hD).ne', hgap.ne', hlt.ne', ht0.ne']
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (log D - log t)⁻¹ * (1 / (t * log t))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_of_forall_continuousAt
    intro t ht
    obtain ⟨ht0, hlt, hgap⟩ := hguards t (by simpa only [Set.uIcc_of_le hab] using ht)
    exact ((continuousAt_const.sub (continuousAt_log ht0.ne')).inv₀ hgap.ne').mul
      (continuousAt_const.div (continuousAt_id.mul (continuousAt_log ht0.ne'))
        (mul_ne_zero ht0.ne' hlt.ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- The weighted reciprocal prime estimate in the first display on journal p. 1234. -/
theorem weighted_reciprocal_primes_of_dusart (hD : DusartThm52k2) (n : ℕ) (α : ℝ)
    (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) :
    (∑ q ∈ U7153.Qset n,
      (1 : ℝ) / ((q : ℝ) * log ((n : ℝ) ^ (1 / 2 - α) / q))) ≤
      (log 6 + log ((3 - 8 * α) / (3 - 18 * α))) / ((1 / 2 - α) * log n) +
        512 / (kA α * log n ^ 3) := by
  let a := U7153.zz n
  let b := U7153.yy n
  let D := (n : ℝ) ^ (1 / 2 - α)
  let F : ℝ → ℝ := fun t => (log D - log t)⁻¹
  let w : ℕ → ℝ := fun p => F p * (1 / (p : ℝ))
  let T := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hn0 : (0 : ℝ) < n := (exp_pos _).trans_le hn
  have hL := Lemma11C164.log_lower n hn
  have hL0 : 0 < log (n : ℝ) := by linarith
  have ha0 : 0 < a := rpow_pos_of_pos hn0 _
  have hb0 : 0 < b := rpow_pos_of_pos hn0 _
  have hD0 : 0 < D := rpow_pos_of_pos hn0 _
  have haL : log a = (1 / 8 : ℝ) * log n := log_rpow hn0 _
  have hbL : log b = (1 / 3 : ℝ) * log n := log_rpow hn0 _
  have hDL : log D = (1 / 2 - α) * log n := log_rpow hn0 _
  have hal : 100 ≤ log a := by rw [haL]; linarith
  have hbl : 0 < log b := by rw [hbL]; linarith
  have hab : a < b := (log_lt_log_iff ha0 hb0).mp (by rw [haL, hbL]; linarith)
  have hgap : log D - log b = (1 / 6 - α) * log n := by rw [hDL, hbL]; ring
  have hk0 : 0 < (1 / 6 : ℝ) - α := by linarith
  have hgap0 : 0 < log D - log b := by rw [hgap]; positivity
  have hbD : b < D := (log_lt_log_iff hb0 hD0).mp (by linarith)
  have ha10 : (10 : ℝ) ^ 10 ≤ a := by
    have h100 : exp 100 ≤ a := (le_log_iff_exp_le ha0).mp hal
    have hpow := Real.pow_div_factorial_le_exp (x := 100) (by norm_num) 10
    norm_num [Nat.factorial] at hpow
    linarith
  have ha1 : 1 < a := by linarith
  have hfloor : (2 : ℝ) * log a ^ 2 ≤ (⌊a⌋₊ : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (x := log a) (by linarith) 3
    rw [exp_log ha0] at hpow
    norm_num [Nat.factorial] at hpow
    have hmul := mul_le_mul_of_nonneg_right hal (sq_nonneg (log a))
    have hs : 1 ≤ log a ^ 2 := by nlinarith
    linarith [Nat.lt_floor_add_one a]
  have hf0 : (0 : ℝ) < (⌊a⌋₊ : ℝ) :=
    (mul_pos (by norm_num) (sq_pos_of_pos (log_pos ha1))).trans_le hfloor
  have hf_b : (⌊a⌋₊ : ℝ) ≤ b := (Nat.floor_le ha0.le).trans hab.le
  have hFpos (p : ℕ) (hp0 : 0 < (p : ℝ)) (hpb : (p : ℝ) ≤ b) : 0 ≤ F p :=
    inv_nonneg.mpr (sub_nonneg.mpr (log_le_log hp0 (hpb.trans hbD.le)))
  have hq (p : ℕ) (hp : p ∈ U7153.Qset n) : p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b :=
    (mem_filter.mp hp).2
  have hsub : U7153.Qset n ⊆ insert ⌊a⌋₊ T := by
    intro p hp
    obtain ⟨hprime, hpa, hpb⟩ := hq p hp
    have hfloorp : ⌊a⌋₊ ≤ p := by simpa using Nat.floor_mono hpa
    rcases eq_or_lt_of_le hfloorp with h | h
    · exact h ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, Nat.le_floor hpb.le⟩, hprime⟩)
  have hsum : (∑ p ∈ U7153.Qset n, w p) ≤ w ⌊a⌋₊ + ∑ p ∈ T, w p := by
    rw [← sum_insert (show ⌊a⌋₊ ∉ T from by simp [T])]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    obtain rfl | hp := mem_insert.mp hp
    · exact mul_nonneg (hFpos _ hf0 hf_b) (by positivity)
    · have hprime := (mem_filter.mp hp).2
      have hpb := (Nat.le_floor_iff hb0.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact mul_nonneg (hFpos _ (by exact_mod_cast hprime.pos) hpb) (by positivity)
  have hdef : (∑ q ∈ U7153.Qset n, (1 : ℝ) / ((q : ℝ) * log (D / q))) =
      ∑ q ∈ U7153.Qset n, w q := by
    apply sum_congr rfl
    intro q hqmem
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (hq q hqmem).1.pos
    rw [log_div hD0.ne' hq0.ne']
    simp only [w, F, one_div, mul_inv_rev]
  have hF : F ⌊a⌋₊ ≤ F b :=
    inv_anti₀ hgap0 (by linarith [log_le_log hf0 hf_b])
  have hFb : 0 ≤ F b := inv_nonneg.mpr hgap0.le
  have hfirst : w ⌊a⌋₊ ≤ F b * (1 / (2 * log a ^ 2)) :=
    mul_le_mul hF
      (one_div_le_one_div_of_le (mul_pos (by norm_num) (sq_pos_of_pos (log_pos ha1))) hfloor)
      (by positivity) hFb
  have habel := weighted_abel_upper hD ha10 hab.le hbD
  have hIt : (∫ t in a..b, F t * (1 / (t * log t))) =
      (log 6 + log ((3 - 8 * α) / (3 - 18 * α))) / ((1 / 2 - α) * log n) := by
    rw [weighted_integral a b D ha1 hab.le hbD]
    have hga : 0 < log D - log a := sub_pos.mpr (log_lt_log ha0 (hab.trans hbD))
    have heq : log b / log a * ((log D - log a) / (log D - log b)) =
        6 * ((3 - 8 * α) / (3 - 18 * α)) := by
      have hra : log D - log a = (3 / 8 - α) * log n := by
        rw [haL, hDL]
        ring
      have hrb : log b / log a = (8 / 3 : ℝ) := by
        rw [haL, hbL]
        field_simp [hL0.ne']
      rw [hrb, hra, hgap, mul_div_mul_right _ _ hL0.ne']
      rw [show 3 - 8 * α = 8 * (3 / 8 - α) by ring,
        show 3 - 18 * α = 18 * (1 / 6 - α) by ring]
      field_simp [hk0.ne']
      <;> ring
    have hnum : (log (log b) - log (log D - log b)) -
        (log (log a) - log (log D - log a)) =
          log 6 + log ((3 - 8 * α) / (3 - 18 * α)) := by
      have hh := congrArg log heq
      rw [log_mul (div_pos hbl (log_pos ha1)).ne' (div_pos hga hgap0).ne',
        log_div hbl.ne' (log_pos ha1).ne', log_div hga.ne' hgap0.ne'] at hh
      rw [log_mul (by norm_num : (6 : ℝ) ≠ 0)
        (div_pos (by linarith : 0 < 3 - 8 * α) (by linarith : 0 < 3 - 18 * α)).ne'] at hh
      linarith
    rw [hnum, hDL]
  have herr : F b * (1 / log a ^ 2) = 512 / (kA α * log n ^ 3) := by
    dsimp [F]
    rw [hgap, haL, kA]
    field_simp [hk0.ne', hL0.ne']
    ring
  have hEsum : F b * (1 / (2 * log a ^ 2)) + (2 * (0.01 / log a ^ 2)) * F b ≤
      F b * (1 / log a ^ 2) := by
    rw [show F b * (1 / (2 * log a ^ 2)) + (2 * (0.01 / log a ^ 2)) * F b =
      (0.52 : ℝ) * (F b * (1 / log a ^ 2)) by ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  rw [hdef]
  change (∑ q ∈ U7153.Qset n, w q) ≤ _
  have hsumT : ∑ p ∈ T, w p ≤
      (∫ t in a..b, F t * (1 / (t * log t))) + (2 * (0.01 / log a ^ 2)) * F b := habel
  linarith [hIt, herr]

#print axioms weighted_abel_upper
#print axioms weighted_integral
#print axioms weighted_reciprocal_primes_of_dusart

end LeanLab.BS2022GRH.ReciprocalWeight887
