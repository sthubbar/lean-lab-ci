import LeanLab.Teravainen2016.Prop51Split1122b
import LeanLab.Teravainen2016.SingularLower1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-! ### Split of `display71_half` -/

/-- LEAF: the singular product `singularS K c` is nonnegative for every pair of integers `K`, `c`.
Each local factor is a nonnegative quotient: at `p = 2` both the numerator and denominator have
the same sign, at `p ≡ 3 (mod 4)` other than `3` the denominator `1 - 2 / p` is positive, and at
the remaining primes the denominator `1 - 1 / p` is positive. This step separates the sign of the
singular factor from the analytic estimate. -/
theorem leaf_display71_half_singularS_nonnegative (K c : ℤ) :
    0 ≤ singularS K c := by
  unfold singularS
  apply Finset.prod_nonneg
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  unfold singularLocal
  by_cases h4 : p % 4 = 3
  · rw [if_pos h4]
    by_cases h3 : p = 3
    · rw [if_pos h3]
      norm_num
    · rw [if_neg h3]
      have hp7 : 7 ≤ p := by
        by_contra hcon
        have hp6 : p ≤ 6 := by omega
        interval_cases p <;> simp_all [Nat.Prime]
      have hden : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
        rw [sub_pos, div_lt_one hppos]
        exact_mod_cast (show 2 < p by omega)
      have hcard : (#((range p).filter (fun n : ℕ =>
          (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)) : ℝ) ≤ (p : ℝ) := by
        have hc : #((range p).filter (fun n : ℕ =>
            (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)) ≤ p := by
          simpa using Finset.card_filter_le (Finset.range p) (fun n : ℕ =>
            (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)
        exact_mod_cast hc
      have hnum : 0 ≤ 1 - (#((range p).filter (fun n : ℕ =>
          (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)) : ℝ) / (p : ℝ) := by
        rw [sub_nonneg, div_le_one hppos]
        exact hcard
      exact mul_nonneg hnum (inv_nonneg.mpr hden.le)
  · rw [if_neg h4]
    have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hppos]
      exact_mod_cast hpp.one_lt
    have hcard : (#((range p).filter (fun n : ℕ => (K * n + c) % p = 0)) : ℝ) ≤ (p : ℝ) := by
      have hc : #((range p).filter (fun n : ℕ => (K * n + c) % p = 0)) ≤ p := by
        simpa using Finset.card_filter_le (Finset.range p) (fun n : ℕ => (K * n + c) % p = 0)
      exact_mod_cast hc
    have hnum : 0 ≤ 1 - (#((range p).filter (fun n : ℕ => (K * n + c) % p = 0)) : ℝ) / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hppos]
      exact hcard
    exact mul_nonneg hnum (inv_nonneg.mpr hden.le)

private theorem mod4_bias_abs :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℕ, 4 ≤ w →
      |(∑ p ∈ (Sw w).filter (fun p => p % 4 = 1), (1 : ℝ) / p) -
        (∑ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 : ℝ) / p)| ≤ B := by
  obtain ⟨B₀, hB₀, H⟩ := leaf_mertens_chi4_proved1122d
  refine ⟨4 * B₀ / Real.log 4, by positivity, fun w hw => ?_⟩
  set χ : ℕ → ℝ := fun p => if p % 4 = 1 then (1 : ℝ) else if p % 4 = 3 then -1 else 0 with hχ
  have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
    ext p
    simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hflw : ⌊(w : ℝ)⌋₊ = w := Nat.floor_natCast w
  have heq : (∑ p ∈ (Sw w).filter (fun p => p % 4 = 1), (1 : ℝ) / p) -
        (∑ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 : ℝ) / p) =
      ∑ p ∈ (Sw w), χ p / p := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [hχ]
    split_ifs with h1 h3 <;> first | omega | ring
  have hfloor : (Ioc 4 w : Finset ℕ) = Ioc ⌊(4 : ℝ)⌋₊ ⌊(w : ℝ)⌋₊ := by
    rw [hfl4, hflw]
  rw [heq, hSw, hfloor]
  rw [abel_weighted χ (by norm_num : (2 : ℝ) ≤ 4) (by exact_mod_cast hw)]
  set Bf : ℝ → ℝ := fun t => ∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * Real.log p / p with hBf
  change |Bf (w : ℝ) / Real.log (w : ℝ) - Bf 4 / Real.log 4 +
      ∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| ≤ 4 * B₀ / Real.log 4
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  let wfun : ℝ → ℝ := fun t => 1 / (t * Real.log t ^ 2)
  have hwi : IntervalIntegrable wfun MeasureTheory.volume 4 (w : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ w from hw))]
    intro t ht
    have ht2 : 2 ≤ t := le_trans (by norm_num : (2 : ℝ) ≤ 4) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
    apply ContinuousAt.continuousWithinAt
    dsimp [wfun]
    fun_prop (disch := assumption)
  have hint : (∫ t in (4 : ℝ)..(w : ℝ), wfun t) = 1 / Real.log 4 - 1 / Real.log (w : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (4 : ℝ) (w : ℝ),
        HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (wfun t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ w from hw))] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      convert ((Real.hasDerivAt_log ht0).inv hl).neg using 1
      dsimp [wfun]
      field_simp
    have hc : ContinuousOn (fun t : ℝ => wfun t) (Set.uIcc (4 : ℝ) (w : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ w from hw))]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
      apply ContinuousAt.continuousWithinAt
      dsimp [wfun]
      fun_prop (disch := assumption)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
    simpa only [one_div, neg_sub_neg] using hi
  have hbound : |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| ≤
      ∫ t in (4 : ℝ)..(w : ℝ), B₀ * wfun t := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun t => Bf t / (t * Real.log t ^ 2))
      (g := fun t => B₀ * wfun t)
      (by exact_mod_cast (show 4 ≤ w from hw))
      (Filter.Eventually.of_forall (fun t ht => by
        have ht2 : 2 ≤ t := le_trans (by norm_num : (2 : ℝ) ≤ 4) ht.1.le
        have hden : 0 < t * Real.log t ^ 2 := by
          have hlog := Real.log_pos (by linarith : 1 < t)
          positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
        have h := H t ht2
        exact (div_le_div_of_nonneg_right h hden.le).trans_eq (by dsimp [wfun]; ring)))
      (hwi.const_mul B₀)
    simpa [intervalIntegral.integral_const_mul, hint] using hb
  have hBx := H (w : ℝ) (by exact_mod_cast (show 2 ≤ w by omega))
  have hBy := H 4 (by norm_num)
  have h1 : |Bf (w : ℝ) / Real.log (w : ℝ)| ≤ B₀ / Real.log (w : ℝ) := by
    rw [abs_div, abs_of_pos hlogw]
    exact div_le_div_of_nonneg_right hBx hlogw.le
  have h2 : |Bf 4 / Real.log 4| ≤ B₀ / Real.log 4 := by
    rw [abs_div, abs_of_pos hlog4]
    exact div_le_div_of_nonneg_right hBy hlog4.le
  have h3 : |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| ≤
      B₀ * (1 / Real.log 4 - 1 / Real.log (w : ℝ)) := by
    have h := hbound
    rw [intervalIntegral.integral_const_mul, hint] at h
    exact h
  have htri : |Bf (w : ℝ) / Real.log (w : ℝ) - Bf 4 / Real.log 4 +
        ∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| ≤
      |Bf (w : ℝ) / Real.log (w : ℝ)| + |Bf 4 / Real.log 4| +
        |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| := by
    calc |Bf (w : ℝ) / Real.log (w : ℝ) - Bf 4 / Real.log 4 +
          ∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)|
        ≤ |Bf (w : ℝ) / Real.log (w : ℝ) - Bf 4 / Real.log 4| +
          |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| := abs_add_le _ _
      _ ≤ |Bf (w : ℝ) / Real.log (w : ℝ)| + |Bf 4 / Real.log 4| +
          |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| := by
          have := abs_sub (Bf (w : ℝ) / Real.log (w : ℝ)) (Bf 4 / Real.log 4)
          linarith
  have hlogle : Real.log (4 : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  have hinvle : 1 / Real.log (w : ℝ) ≤ 1 / Real.log 4 :=
    one_div_le_one_div_of_le hlog4 hlogle
  have hsum : B₀ / Real.log (w : ℝ) + B₀ / Real.log 4 +
      B₀ * (1 / Real.log 4 - 1 / Real.log (w : ℝ)) = 2 * B₀ / Real.log 4 := by
    field_simp [hlog4.ne', hlogw.ne']
    ring
  have hmain : |Bf (w : ℝ) / Real.log (w : ℝ) - Bf 4 / Real.log 4 +
      ∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| ≤ 2 * B₀ / Real.log 4 := by
    calc _ ≤ |Bf (w : ℝ) / Real.log (w : ℝ)| + |Bf 4 / Real.log 4| +
          |∫ t in (4 : ℝ)..(w : ℝ), Bf t / (t * Real.log t ^ 2)| := htri
      _ ≤ B₀ / Real.log (w : ℝ) + B₀ / Real.log 4 +
          B₀ * (1 / Real.log 4 - 1 / Real.log (w : ℝ)) := by linarith [h1, h2, h3]
      _ = 2 * B₀ / Real.log 4 := hsum
  have hposB : 0 ≤ 2 * B₀ / Real.log 4 := by positivity
  have hle : 2 * B₀ / Real.log 4 ≤ 4 * B₀ / Real.log 4 := by
    have h2 : 2 * B₀ / Real.log 4 ≤ 2 * (2 * B₀ / Real.log 4) := by linarith
    have he : 4 * B₀ / Real.log 4 = 2 * (2 * B₀ / Real.log 4) := by ring
    rwa [he]
  exact hmain.trans hle

private theorem mod4_class_ratio_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℕ, 4 ≤ w →
      ∏ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
        M * ∏ p ∈ (Sw w).filter (fun p => p % 4 = 1), (1 - 1 / (p : ℝ))⁻¹ := by
  obtain ⟨B, hB0, HB⟩ := mod4_bias_abs
  refine ⟨Real.exp (B + 1 / 4), Real.exp_pos _, fun w hw => ?_⟩
  have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
    ext p
    simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  set S := Sw w with hS
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := fun p hp => Sw_spec w p hp
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hS5 p hp).2
  have hA3 : ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 := hpR p (mem_filter.mp hp).1
      have : 0 < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · have hp5 := hpR p (mem_filter.mp hp).1
      have e : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h0 : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      exact Real.add_one_le_exp _
  have hA1 : Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p) ≤
      ∏ p ∈ S.filter (fun p => p % 4 = 1), (1 - 1 / (p : ℝ))⁻¹ := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p hp => ?_)
    have hp5 := hpR p (mem_filter.mp hp).1
    exact exp_le_inv_one_sub (by rw [div_lt_one (by linarith)]; linarith)
  have htel : ∑ p ∈ S.filter (fun p => p % 4 = 3),
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 / 4 := by
    have hsub : S.filter (fun p => p % 4 = 3) ⊆ Ioc 4 w := by
      intro p hp
      have hpS : p ∈ Sw w := (mem_filter.mp hp).1
      rw [← hS, hSw] at hpS
      exact (mem_filter.mp hpS).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)).trans ?_
    · have h5 : (5 : ℝ) ≤ n := by
        exact_mod_cast (show 5 ≤ n by have := mem_Ioc.mp hn; omega)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [SingularLower1122d.telescope_Ioc w hw]
      have : (0 : ℝ) ≤ 1 / w := by positivity
      linarith
  have hD : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p + B := by
    have hb := HB w hw
    have hb2 := (abs_le.mp hb).1
    have e1 : ∑ p ∈ (Sw w).filter (fun p => p % 4 = 1), (1 : ℝ) / p =
        ∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p := by rw [← hS]
    have e2 : ∑ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 : ℝ) / p =
        ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p := by rw [← hS]
    rw [e1, e2] at hb2
    linarith
  have hsum : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p + (B + 1 / 4) := by
    have e : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p +
          ∑ p ∈ S.filter (fun p => p % 4 = 3),
            ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    rw [e]
    linarith
  calc ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹
      ≤ Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1)) := hA3
    _ ≤ Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p + (B + 1 / 4)) :=
        Real.exp_le_exp.mpr hsum
    _ = Real.exp (B + 1 / 4) *
        Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (B + 1 / 4) *
        ∏ p ∈ S.filter (fun p => p % 4 = 1), (1 - 1 / (p : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hA1 (Real.exp_pos _).le

private theorem sum_correction_le (M : ℕ) (hM : 6 ≤ M) :
    ∑ n ∈ Finset.Icc 6 M, (1 : ℝ) / ((n : ℝ) ^ 2 - 1) ≤ 1 / 5 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      norm_num
  | succ k hk ih =>
      have hsplit : ∑ n ∈ Finset.Icc 6 (k + 1), (1 : ℝ) / ((n : ℝ) ^ 2 - 1) =
          ∑ n ∈ Finset.Icc 6 k, (1 : ℝ) / ((n : ℝ) ^ 2 - 1) +
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
        rw [show Finset.Icc 6 (k + 1) = insert (k + 1) (Finset.Icc 6 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by intro h; have := (Finset.mem_Icc.mp h).2; omega)]
        ring
      rw [hsplit]
      have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hterm : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 - 1) ≤
          1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        push_cast
        have hk1 : (0 : ℝ) < (k : ℝ) := by linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have he : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) =
            1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp
          ring
        rw [he]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hnew : 1 / 5 - 1 / (k : ℝ) + (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
          1 / 5 - 1 / (((k + 1 : ℕ) : ℝ)) := by
        push_cast
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
        field_simp
        ring
      calc ∑ n ∈ Finset.Icc 6 k, (1 : ℝ) / ((n : ℝ) ^ 2 - 1) +
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 - 1)
          ≤ (1 / 5 - 1 / (k : ℝ)) + (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
            linarith [ih, hterm]
        _ = 1 / 5 - 1 / (((k + 1 : ℕ) : ℝ)) := hnew

private theorem prod_correction_le (s : Finset ℕ) (hs : ∀ n ∈ s, 6 ≤ n) :
    ∏ n ∈ s, (1 - 1 / ((n : ℝ)) ^ 2)⁻¹ ≤ Real.exp (1 / 5) := by
  have hfac : ∀ n ∈ s, (1 - 1 / ((n : ℝ)) ^ 2)⁻¹ ≤
      Real.exp (1 / ((n : ℝ) ^ 2 - 1)) := by
    intro n hn
    have hn6 := hs n hn
    have hnr : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ)) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
    have hexp := Real.add_one_le_exp (1 / ((n : ℝ) ^ 2 - 1))
    have hden2 : ((n : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    have e1 : (1 - 1 / ((n : ℝ)) ^ 2)⁻¹ = 1 / ((n : ℝ) ^ 2 - 1) + 1 := by
      have hn2 : ((n : ℝ)) ≠ 0 := by linarith
      field_simp [hn2, h1.ne', hden2]
      ring
    rw [e1]
    exact hexp
  calc ∏ n ∈ s, (1 - 1 / ((n : ℝ)) ^ 2)⁻¹
      ≤ ∏ n ∈ s, Real.exp (1 / ((n : ℝ) ^ 2 - 1)) := by
        apply Finset.prod_le_prod₀
        · intro n hn
          have hn6 := hs n hn
          have hnr : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
          have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ)) ^ 2 := by
            rw [sub_pos, div_lt_one (by positivity)]; nlinarith
          positivity
        · exact hfac
    _ = Real.exp (∑ n ∈ s, 1 / ((n : ℝ) ^ 2 - 1)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (1 / 5) := by
      apply Real.exp_le_exp.mpr
      set M := max 6 (s.sup id) with hM
      have hsub : s ⊆ Finset.Icc 6 M := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨hs n hn, le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)⟩
      have h1 : ∑ n ∈ s, (1 : ℝ) / ((n : ℝ) ^ 2 - 1) ≤
          ∑ n ∈ Finset.Icc 6 M, (1 : ℝ) / ((n : ℝ) ^ 2 - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => by
          have hn6 : (6 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
          have hnr : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
          have hden : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
          positivity)
      have h2 := sum_correction_le M (le_max_left _ _)
      have hM6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left 6 (s.sup id))
      have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
      have hinv : 0 ≤ 1 / (M : ℝ) := by positivity
      linarith

private theorem singularW_prod_bound :
    ∃ cU : ℝ, 0 < cU ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∏ p ∈ (WW J w).toNat.primeFactors, SingularLower1122d.gLoc p ≤
        cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨M, hM, HM⟩ := mod4_class_ratio_upper
  refine ⟨2 * Real.exp (1 / 5) * Real.sqrt M / (3 : ℝ) ^ ((3 : ℝ) / 2), by positivity, ?_⟩
  intro J w hJ hw
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw4 : 4 ≤ w := by
    have : (4 : ℝ) ≤ (w : ℝ) := by linarith
    exact_mod_cast this
  set S := Sw w with hS
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := fun p hp => Sw_spec w p hp
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hS5 p hp).2
  set A1 : ℝ := ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA1
  set A3 : ℝ := ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA3
  have hA1pos : 0 < A1 := by
    refine prod_pos (fun p hp => ?_)
    have hp5 := hpR p (mem_filter.mp hp).1
    have : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have hA3pos : 0 < A3 := by
    refine prod_pos (fun p hp => ?_)
    have hp5 := hpR p (mem_filter.mp hp).1
    have : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have hf1 : S.filter (fun p => ¬ p % 4 = 3) = S.filter (fun p => p % 4 = 1) := by
    refine Finset.filter_congr (fun p hp => ?_)
    obtain ⟨hpp, hp5⟩ := hS5 p hp
    have ho := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    omega
  have hA3le : A3 ≤ M * A1 := by
    have h := HM w hw4
    have hA1eq : ∏ p ∈ (Sw w).filter (fun p => p % 4 = 1), (1 - 1 / (p : ℝ))⁻¹ = A1 := by
      rw [← hS, ← hf1, hA1]
    have hA3eq : ∏ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ = A3 := by
      rw [← hS, hA3]
    rw [hA1eq, hA3eq] at h
    exact h
  have hp7_of : ∀ p ∈ S.filter (fun p => p % 4 = 3), 7 ≤ p := by
    intro p hp
    have hpa := (hS5 p (mem_filter.mp hp).1).1
    have hp5 := (hS5 p (mem_filter.mp hp).1).2
    have hp4 := (mem_filter.mp hp).2
    by_contra h
    have hp6 : p ≤ 6 := by omega
    interval_cases p <;> simp_all [Nat.Prime]
  have h2S : (2 : ℕ) ∉ insert 3 S := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · omega
    · have := (hS5 2 h).2; omega
  have h3S : (3 : ℕ) ∉ S := fun h => by have := (hS5 3 h).2; omega
  have hcorr : ∏ p ∈ S.filter (fun p => p % 4 = 3),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ ≤ Real.exp (1 / 5) := by
    have hinj : Set.InjOn (fun p : ℕ => p - 1)
        (↑(S.filter (fun p => p % 4 = 3)) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha7 := hp7_of a ha
      have hb7 := hp7_of b hb
      omega
    have himg : ∏ p ∈ S.filter (fun p => p % 4 = 3),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ =
        ∏ n ∈ (S.filter (fun p => p % 4 = 3)).image (fun p : ℕ => p - 1),
          (1 - 1 / (n : ℝ) ^ 2)⁻¹ := by
      have hcast_prod : ∏ p ∈ S.filter (fun p => p % 4 = 3),
          (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ =
          ∏ p ∈ S.filter (fun p => p % 4 = 3),
            (1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp7 := hp7_of p hp
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p)]
          norm_num
        rw [hcast]
      rw [hcast_prod]
      exact (Finset.prod_image (s := S.filter (fun p => p % 4 = 3))
        (g := fun p : ℕ => p - 1)
        (f := fun n : ℕ => (1 - 1 / (n : ℝ) ^ 2)⁻¹) hinj).symm
    rw [himg]
    apply prod_correction_le
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hp7 := hp7_of p hp
    omega
  have hP3 : ∏ p ∈ S.filter (fun p => p % 4 = 3), SingularLower1122d.gLoc p ≤
      Real.exp (1 / 5) * A3 ^ 2 := by
    have hgEq : ∀ p ∈ S.filter (fun p => p % 4 = 3), SingularLower1122d.gLoc p =
        ((1 - 1 / (p : ℝ))⁻¹) ^ 2 * (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := by
      intro p hp
      have hp7 := hp7_of p hp
      have hp4 := (mem_filter.mp hp).2
      have hp3 : p ≠ 3 := by omega
      unfold SingularLower1122d.gLoc
      rw [if_pos hp4, if_neg hp3]
      have hpr : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have h1 : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≠ 0 := by
        have hsq : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]
          exact hsq
        linarith
      field_simp [hp0, hpm1, hpm2, h1]
      have hden : ((p : ℝ) - 1) ^ 2 - 1 = (p : ℝ) * ((p : ℝ) - 2) := by ring
      rw [hden]
      field_simp [hp0, hpm2]
    calc ∏ p ∈ S.filter (fun p => p % 4 = 3), SingularLower1122d.gLoc p
        ≤ ∏ p ∈ S.filter (fun p => p % 4 = 3),
            (((1 - 1 / (p : ℝ))⁻¹) ^ 2 * (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have hp4 := (mem_filter.mp hp).2
            have hp3 : p ≠ 3 := by have := hp7_of p hp; omega
            unfold SingularLower1122d.gLoc
            rw [if_pos hp4, if_neg hp3]
            have hp7 := hp7_of p hp
            have hpr : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
            have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            exact inv_nonneg.mpr hpos.le
          · intro p hp
            exact (hgEq p hp).le
      _ = (∏ p ∈ S.filter (fun p => p % 4 = 3), ((1 - 1 / (p : ℝ))⁻¹) ^ 2) *
            (∏ p ∈ S.filter (fun p => p % 4 = 3),
              (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) := by
          rw [Finset.prod_mul_distrib]
      _ = A3 ^ 2 * (∏ p ∈ S.filter (fun p => p % 4 = 3),
              (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) := by
          congr 1
          rw [hA3, Finset.prod_pow]
      _ ≤ A3 ^ 2 * Real.exp (1 / 5) := by
          have := mul_le_mul_of_nonneg_left hcorr (sq_nonneg A3)
          simpa [mul_comm] using this
      _ = Real.exp (1 / 5) * A3 ^ 2 := by ring
  have hP1eq : ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), SingularLower1122d.gLoc p = A1 := by
    rw [hA1]
    apply Finset.prod_congr rfl
    intro p hp
    unfold SingularLower1122d.gLoc
    rw [if_neg (mem_filter.mp hp).2]
  have hPprodS : ∏ p ∈ S, SingularLower1122d.gLoc p ≤
      Real.exp (1 / 5) * A1 * A3 ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3)]
    rw [hP1eq]
    calc (∏ p ∈ S.filter (fun p => p % 4 = 3), SingularLower1122d.gLoc p) * A1
        ≤ (Real.exp (1 / 5) * A3 ^ 2) * A1 :=
          mul_le_mul_of_nonneg_right hP3 hA1pos.le
      _ = Real.exp (1 / 5) * A1 * A3 ^ 2 := by ring
  have hPprodW : ∏ p ∈ (WW J w).toNat.primeFactors, SingularLower1122d.gLoc p =
      2 * ∏ p ∈ S, SingularLower1122d.gLoc p := by
    rw [SingularLower1122d.WW_primeFactors hJ]
    rw [Finset.prod_insert h2S, Finset.prod_insert h3S]
    have g2 : SingularLower1122d.gLoc 2 = 2 := by unfold SingularLower1122d.gLoc; norm_num
    have g3 : SingularLower1122d.gLoc 3 = 1 := by unfold SingularLower1122d.gLoc; norm_num
    rw [g2, g3]
    ring
  have hratioA : A3 / A1 ≤ M := by
    rw [div_le_iff₀ hA1pos]
    exact hA3le
  have hbound2 : A1 * A3 ^ 2 ≤ Real.sqrt M * (A1 * A3) ^ ((3 : ℝ) / 2) := by
    have hL : 0 ≤ A1 * A3 ^ 2 := by positivity
    have hR : 0 ≤ Real.sqrt M * (A1 * A3) ^ ((3 : ℝ) / 2) := by
      apply mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hsq : (A1 * A3 ^ 2) ^ 2 ≤
        (Real.sqrt M * (A1 * A3) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have eL : (A1 * A3 ^ 2) ^ 2 = A1 ^ 2 * A3 ^ 4 := by ring
      have hpow : ((A1 * A3) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (A1 * A3) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((A1 * A3) ^ ((3 : ℝ) / 2)) 2]
        rw [← Real.rpow_mul (by positivity)]
        rw [show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
        rw [Real.rpow_natCast]
      have eR : (Real.sqrt M * (A1 * A3) ^ ((3 : ℝ) / 2)) ^ 2 =
          M * (A1 * A3) ^ (3 : ℕ) := by
        rw [mul_pow, Real.sq_sqrt hM.le, hpow]
      rw [eL, eR]
      have hmul := mul_le_mul_of_nonneg_left hA3le (by positivity : (0 : ℝ) ≤ A1 ^ 2 * A3 ^ 3)
      nlinarith [hmul]
    exact (sq_le_sq₀ hL hR).mp hsq
  have hX : (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) = 3 * (A3 * A1) := by
    rw [SingularLower1122d.W_div_totient hJ, SingularLower1122d.WW_primeFactors hJ]
    rw [Finset.prod_insert h2S, Finset.prod_insert h3S,
      ← Finset.prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3), ← hA3, ← hA1]
    have e2 : ((1 : ℝ) - 1 / ((2 : ℕ) : ℝ))⁻¹ = 2 := by norm_num
    have e3 : ((1 : ℝ) - 1 / ((3 : ℕ) : ℝ))⁻¹ = 3 / 2 := by norm_num
    rw [e2, e3]
    ring
  have hpowW : ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) =
      3 ^ ((3 : ℝ) / 2) * (A1 * A3) ^ ((3 : ℝ) / 2) := by
    rw [hX]
    have he : (3 : ℝ) * (A3 * A1) = 3 * (A1 * A3) := by ring
    rw [he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ A1 * A3)]
  calc ∏ p ∈ (WW J w).toNat.primeFactors, SingularLower1122d.gLoc p
      = 2 * ∏ p ∈ S, SingularLower1122d.gLoc p := hPprodW
    _ ≤ 2 * (Real.exp (1 / 5) * A1 * A3 ^ 2) :=
        mul_le_mul_of_nonneg_left hPprodS (by norm_num)
    _ ≤ 2 * (Real.exp (1 / 5) * (Real.sqrt M * (A1 * A3) ^ ((3 : ℝ) / 2))) := by
        have h := mul_le_mul_of_nonneg_left hbound2 (Real.exp_pos (1 / 5)).le
        nlinarith [h]
    _ = (2 * Real.exp (1 / 5) * Real.sqrt M / (3 : ℝ) ^ ((3 : ℝ) / 2)) *
        (3 ^ ((3 : ℝ) / 2) * (A1 * A3) ^ ((3 : ℝ) / 2)) := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by norm_num) _
        field_simp
    _ = (2 * Real.exp (1 / 5) * Real.sqrt M / (3 : ℝ) ^ ((3 : ℝ) / 2)) *
        (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) := by
        rw [hpowW]

/-- LEAF: the upper half of the singular product comparison. There is an absolute constant
`cU > 0` such that for every admissible pair `J, w`, every amenable shift `0 ≤ b < WW J w` and
every `c₀ ∈ QRes Q (WW J w) b`, the singular product is at most `cU` times
`(W / φ(W))^(3/2) * Q / #QRes`. This isolates the local-factor bookkeeping from the weighted
prime estimate. -/
theorem leaf_display71_half_singular_upper :
    ∃ cU : ℝ, 0 < cU ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) ≤
          cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
            ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  obtain ⟨cU, hcU, H⟩ := singularW_prod_bound
  refine ⟨cU, hcU, fun J w hJ hw b hb0 hbW hAmen Q hQ c₀ hc₀ => ?_⟩
  rw [SingularLower1122d.singularS_factor hJ hAmen hQ hc₀]
  have hr : 0 ≤ (Q : ℝ) / #(QRes Q (WW J w) b) := by positivity
  calc (Q : ℝ) / #(QRes Q (WW J w) b) *
        ∏ p ∈ (WW J w).toNat.primeFactors, SingularLower1122d.gLoc p
      ≤ (Q : ℝ) / #(QRes Q (WW J w) b) *
          (cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (H J w hJ hw) hr
    _ = cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) := by ring

/-- LEAF: the normalized form of display (7.1) on the half range `N/3 < n < N/2` for small
`ε ≤ 1`. The singular product is replaced by its main factor
`(W / φ(W))^(3/2) * Q / #QRes`, and the range is required to satisfy `3 Q ≤ N`. This is the
weighted prime lower bound on the half interval in its normalized form, obtained from Theorem 6.5
and Hypothesis 6.4 once the adapted frequencies of Lemma 7.1 are supplied. -/
theorem leaf_display71_half_normalized_display :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
        3 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₁ * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
              ((Q : ℝ) / #(QRes Q (WW J w) b)) *
              (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  obtain ⟨δ₀, hδ₀, H71⟩ := display71_half
  obtain ⟨cS, hcS, HS⟩ := singular_series_lower
  refine ⟨δ₀ * cS, by positivity, ?_⟩
  intro Cc
  obtain ⟨A, hA⟩ := H71 Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε hε1
  obtain ⟨N₀, hN₀⟩ := hA J w hJ hw hCw ε hε
  refine ⟨N₀, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd h3Q b hb0 hbW hamen t ht c₀ hc₀
  set W : ℤ := WW J w
  set A : ℝ := ((W : ℝ) / (Nat.totient W.toNat : ℝ)) ^ ((3 : ℝ) / 2)
  set R : ℝ := (Q : ℝ) / #(QRes Q W b)
  set As : ℝ := ∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)
  set G : ℝ := ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
    (fun n => n % Q = c₀), χ (t - n)
  set L : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2)
  have hcore_raw := hN₀ χ hχ c α hc hrep N hN Q hQ hQle hAd b hb0 hbW hamen t ht c₀ hc₀
  have hcore : δ₀ * singularS ((Q : ℤ) * W) (W * c₀ + b) * (As - ε * N / Q) ≤ L * G := by
    simpa [W, As, G, L] using hcore_raw
  have hS : cS * A * R ≤ singularS ((Q : ℤ) * W) (W * c₀ + b) := by
    simpa [A, R, W] using HS J w hJ hw b hamen Q hQ c₀ hc₀
  have hWposW : 0 < W := by
    simpa [W] using WW_pos' J w
  have hWnat : 0 < W.toNat := by omega
  have hφ : (0 : ℝ) < (Nat.totient W.toNat : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hWnat
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWposW
  have hAnn : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg (by positivity) _
  have hRnn : 0 ≤ R := by
    dsimp [R]
    have hQr : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hcard : (0 : ℝ) ≤ (#(QRes Q W b) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg hQr hcard
  by_cases hX : 0 ≤ As - ε * N / Q
  · have hmul : δ₀ * cS * A * R * (As - ε * N / Q) ≤
        δ₀ * singularS ((Q : ℤ) * W) (W * c₀ + b) * (As - ε * N / Q) := by
      have h := mul_le_mul_of_nonneg_left hS (mul_nonneg hδ₀.le hX)
      calc δ₀ * cS * A * R * (As - ε * N / Q)
          = (δ₀ * (As - ε * N / Q)) * (cS * A * R) := by ring
        _ ≤ (δ₀ * (As - ε * N / Q)) * singularS ((Q : ℤ) * W) (W * c₀ + b) := h
        _ = δ₀ * singularS ((Q : ℤ) * W) (W * c₀ + b) * (As - ε * N / Q) := by ring
    calc δ₀ * cS * A * R * (As - ε * N / Q)
        ≤ δ₀ * singularS ((Q : ℤ) * W) (W * c₀ + b) * (As - ε * N / Q) := hmul
      _ ≤ L * G := hcore
  · have hXneg : As - ε * N / Q ≤ 0 := le_of_not_ge hX
    have hnonneg : 0 ≤ δ₀ * cS * A * R := by positivity
    have hLHS : δ₀ * cS * A * R * (As - ε * N / Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg hXneg
    have hRHS : 0 ≤ L * G := by
      apply mul_nonneg
      · apply Real.rpow_nonneg
        apply Real.log_nonneg
        have h3Qr : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3Q
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        have hden : (0 : ℝ) < 3 * (Q : ℝ) := by positivity
        rw [le_div_iff₀ hden]
        linarith
      · exact Finset.sum_nonneg (fun n _ => hχ (t - n))
    linarith

/-- LEAF: for each natural exponent `B`, once `N` is large enough, every `Q ≥ 1` satisfying
`Q ≤ (log N)^B` also satisfies the range condition `3 Q ≤ N`. This is the elementary
logarithmic-power estimate needed to supply `3 Q ≤ N` to the normalized display. -/
theorem leaf_display71_half_large_N_quarter (B : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B → 3 * Q ≤ N := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 3 (B : ℝ)
  refine ⟨max N₁ 1, fun N hN Q hQ hQle => ?_⟩
  have hN₁le : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h := hN₁ N hN₁le
  rw [Real.rpow_natCast] at h
  have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hN1
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)
    nlinarith
  have h3 : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have hQle' : (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQle
    nlinarith [h, hsq, hQle']
  have h3nat : ((3 * Q : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    exact h3
  exact_mod_cast h3nat

/-- LEAF: on the range `3 Q ≤ N` with `Q ≥ 1`, the right side of display (7.1) is nonnegative
whenever `χ` is pointwise nonnegative: the logarithm is nonnegative and the sum of nonnegative
terms is nonnegative. This is the trivial sign case used when the bracket on the left is at most
zero. -/
theorem leaf_display71_half_right_nonnegative
    (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N)
    (W b : ℤ) (c₀ : ℕ) (t : ℤ) (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) :
    0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) := by
  have h3Q : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
  have hQpos : (0 : ℝ) < (3 : ℝ) * (Q : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    positivity
  have hratio : (1 : ℝ) ≤ (N : ℝ) / (3 * (Q : ℝ)) := by
    rw [le_div_iff₀ hQpos]
    linarith
  have hlog : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) :=
    Real.log_nonneg (by simpa using hratio)
  have hpow : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hlog _
  have hsum : 0 ≤ ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) :=
    Finset.sum_nonneg (fun n _ => hχ (t - n))
  exact mul_nonneg hpow hsum

private theorem display71_half_split_B_nonnegative (J w Q : ℕ) (b : ℤ) :
    0 ≤ (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  have hW : 0 < WW J w := WW_pos' J w
  have hWnat : 0 < (WW J w).toNat := by omega
  have hφnat : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnat
  have hφ : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast hφnat
  have hWr : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW
  have hratio : 0 ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by positivity
  have hpow : 0 ≤ ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hratio _
  have hQr : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hcard : (0 : ℝ) ≤ (#(QRes Q (WW J w) b) : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Q : ℝ) / (#(QRes Q (WW J w) b) : ℝ) := div_nonneg hQr hcard
  exact mul_nonneg hpow hq

/-- The assembly: `display71_half` follows from the five leaves. The normalized display gives
the bound with the singular main factor, the upper comparison replaces that factor by the singular
product up to an absolute constant, and the sign leaves dispose of the nonpositive bracket case.
For `ε > 1` the normalized display at `ε = 1` is used, and the range condition `3 Q ≤ N` is
supplied by the logarithmic-power leaf. -/
theorem display71_half_split : Display71On half := by
  obtain ⟨cU, hcUpos, hSU⟩ := leaf_display71_half_singular_upper
  obtain ⟨δ₁, hδ₁pos, hCore⟩ := leaf_display71_half_normalized_display
  have hSnn : ∀ K c : ℤ, 0 ≤ singularS K c := leaf_display71_half_singularS_nonnegative
  have hLarge := leaf_display71_half_large_N_quarter
  have hRnn := leaf_display71_half_right_nonnegative
  refine ⟨δ₁ / (2 * cU), by positivity, ?_⟩
  intro Cc
  obtain ⟨A, hA⟩ := hCore Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε
  let ε' : ℝ := if ε ≤ 1 then ε else 1
  have hε'pos : 0 < ε' := by
    dsimp [ε']
    split_ifs with h
    · exact hε
    · norm_num
  have hε'le : ε' ≤ 1 := by
    dsimp [ε']
    split_ifs with h
    · exact h
    · exact le_rfl
  have hε_le : ε' ≤ ε := by
    dsimp [ε']
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge h)
  obtain ⟨N₀, hN₀⟩ := hA J w hJ hw hCw ε' hε'pos hε'le
  obtain ⟨N₁, hN₁⟩ := hLarge (A * (3 * Cc) ^ Cc)
  refine ⟨max N₀ N₁, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd
  have hN₀le : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN₁le : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hQN : 3 * Q ≤ N := hN₁ N hN₁le Q hQ hQle
  intro b hb0 hbW hamen t ht c₀ hc₀
  have hcore' := hN₀ χ hχ c α hc hrep N hN₀le Q hQ hQle hAd hQN b hb0 hbW hamen t ht c₀ hc₀
  set W : ℤ := WW J w
  set S : ℝ := singularS ((Q : ℤ) * W) (W * c₀ + b)
  set B0 : ℝ := (((W : ℝ) / (Nat.totient W.toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q W b))
  set As : ℝ := ∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)
  set G : ℝ := ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n)
  set L : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2)
  have hBnn : 0 ≤ B0 := display71_half_split_B_nonnegative J w Q b
  have hSU' : S ≤ cU * B0 := by
    simpa [S, B0, W, mul_assoc] using hSU J w hJ hw b hb0 hbW hamen Q hQ c₀ hc₀
  have hRnn' : 0 ≤ L * G := by
    simpa [L, G, W, mul_assoc] using hRnn N Q hQ hQN W b c₀ t χ hχ
  have hcore'' : δ₁ * B0 * (As - ε' * N / Q) ≤ L * G := by
    simpa [B0, As, G, L, W, mul_assoc] using hcore'
  have hcoreε : δ₁ * B0 * (As - ε * N / Q) ≤ L * G := by
    have hNQ : (0 : ℝ) ≤ (N : ℝ) / Q := by positivity
    have hεmul : ε' * ((N : ℝ) / Q) ≤ ε * ((N : ℝ) / Q) :=
      mul_le_mul_of_nonneg_right hε_le hNQ
    have hXle : As - ε * N / Q ≤ As - ε' * N / Q := by
      have h1 : ε * (N : ℝ) / Q = ε * ((N : ℝ) / Q) := by ring
      have h2 : ε' * (N : ℝ) / Q = ε' * ((N : ℝ) / Q) := by ring
      linarith
    have hBδ : 0 ≤ δ₁ * B0 := mul_nonneg hδ₁pos.le hBnn
    calc δ₁ * B0 * (As - ε * N / Q)
        = (δ₁ * B0) * (As - ε * N / Q) := by ring
      _ ≤ (δ₁ * B0) * (As - ε' * N / Q) := mul_le_mul_of_nonneg_left hXle hBδ
      _ = δ₁ * B0 * (As - ε' * N / Q) := by ring
      _ ≤ L * G := hcore''
  change δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ L * G
  by_cases hX : 0 ≤ As - ε * N / Q
  · have hmulS : S * (As - ε * N / Q) ≤ (cU * B0) * (As - ε * N / Q) :=
      mul_le_mul_of_nonneg_right hSU' hX
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hstep1 : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤
        δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) :=
      mul_le_mul_of_nonneg_left hmulS hδpos
    have hBX : 0 ≤ B0 * (As - ε * N / Q) := mul_nonneg hBnn hX
    have hcomp : δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) ≤
        δ₁ * (B0 * (As - ε * N / Q)) := by
      have hcoef : δ₁ / (2 * cU) * cU = δ₁ / 2 := by
        field_simp [hcUpos.ne']
      calc δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q))
          = (δ₁ / (2 * cU) * cU) * (B0 * (As - ε * N / Q)) := by ring
        _ = (δ₁ / 2) * (B0 * (As - ε * N / Q)) := by rw [hcoef]
        _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hBX
    calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
        = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
      _ ≤ δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) := hstep1
      _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := hcomp
      _ = δ₁ * B0 * (As - ε * N / Q) := by ring
      _ ≤ L * G := hcoreε
  · have hXneg : As - ε * N / Q ≤ 0 := le_of_not_ge hX
    have hSX : S * (As - ε * N / Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hSnn _ _) hXneg
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hLHS : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδpos hSX
    have hLHS' : δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ 0 := by
      calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
          = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
        _ ≤ 0 := hLHS
    linarith

end LeanLab.Teravainen2016
