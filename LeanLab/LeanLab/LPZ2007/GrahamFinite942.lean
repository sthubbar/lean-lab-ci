import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
Finite divisor counting and the floor error in Graham's logarithmic correlation.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The finite divisor correlation counts multiples of the least common multiple.
See Graham 1978, Section 3, or Chen An 2022, display 4.1. -/
theorem graham_divisor_bilinear_floor (m D E : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ≤ D), f d) *
      (∑ e ∈ n.divisors.filter (· ≤ E), g e)) =
      ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E,
        f d * g e * ((m / d.lcm e : ℕ) : ℝ) := by
  classical
  have divisor_sum (n U : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
      (∑ d ∈ n.divisors.filter (· ≤ U), a d) =
        ∑ d ∈ Ioc 0 U, if d ∣ n then a d else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩,
      fun h ↦ ⟨⟨h.2, hn.ne'⟩, h.1.2⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 m, ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E,
        if d.lcm e ∣ n then f d * g e else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [divisor_sum _ _ (mem_Ioc.mp hn).1, divisor_sum _ _ (mem_Ioc.mp hn).1, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      ring

/-- Replacing each multiple count by a real quotient costs at most the product
of the two absolute coefficient sums. See Graham 1978, Section 3. -/
theorem graham_bilinear_rounding_le (m D E : ℕ) (f g : ℕ → ℝ) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ≤ D), f d) *
      (∑ e ∈ n.divisors.filter (· ≤ E), g e)) -
      (∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E, f d * g e * ((m : ℝ) / d.lcm e))| ≤
      (∑ d ∈ Ioc 0 D, |f d|) * (∑ e ∈ Ioc 0 E, |g e|) := by
  rw [graham_divisor_bilinear_floor, ← sum_sub_distrib, sum_mul]
  simp_rw [← sum_sub_distrib, ← mul_sub, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hlower : ((m / d.lcm e : ℕ) : ℝ) ≤ (m : ℝ) / d.lcm e := Nat.cast_div_le
  have hupper : (m : ℝ) / d.lcm e < ((m / d.lcm e : ℕ) : ℝ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((m : ℝ) / d.lcm e)
  rw [abs_of_nonpos (sub_nonpos.mpr hlower)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- The sum of the nonnegative logarithmic weights is bounded by the cutoff.
This is the integer case of the unweighted count used in Graham 1978,
Section 3, or Chen An 2022, Lemma 3.2. -/
theorem graham_log_weight_sum_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Ioc 0 ⌊z⌋₊, Real.log (z / d)) ≤ z := by
  let N := ⌊z⌋₊
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ z by simpa using hz))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  change (∑ d ∈ Ioc 0 N, Real.log (z / d)) ≤ z
  have hrearrange :
      (∑ d ∈ Ioc 0 N, Real.log (z / d)) =
        (N : ℝ) * Real.log (z / N) +
          ((N : ℝ) * Real.log N - ∑ d ∈ Ioc 0 N, Real.log d) := by
    calc
      _ = ∑ d ∈ Ioc 0 N, (Real.log z - Real.log d) := by
        apply sum_congr rfl
        intro d hd
        rw [Real.log_div hzpos.ne' (by exact_mod_cast (mem_Ioc.mp hd).1.ne')]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
          Real.log_div hzpos.ne' hNr.ne']
        ring
  rw [hrearrange]
  calc
    _ ≤ (N : ℝ) * (z / N - 1) + N := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzpos hNr)) hNr.le)
        (sub_le_comm.mp (Real.le_sum_log_nat N))
    _ = z := by
      field_simp
      ring

/-- For the logarithmic Möbius weights, Graham 1978 page 89 display 16 gives
a rounding error bounded by the product of the cutoffs. -/
theorem graham_log_bilinear_rounding_le (m : ℕ) {z₁ z₂ : ℝ} (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂),
        (ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e))) -
      (∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e)) *
        ((m : ℝ) / d.lcm e))| ≤ z₁ * z₂ := by
  let w (z : ℝ) (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)
  have hfilter (z : ℝ) (n : ℕ) :
      n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z) =
        n.divisors.filter (· ≤ ⌊z⌋₊) := by
    ext d
    simp only [mem_filter]
    exact and_congr_right fun hd ↦
      (Nat.le_floor_iff' (Nat.pos_of_mem_divisors hd).ne').symm
  have hw (z : ℝ) (hz : 1 ≤ z) : (∑ d ∈ Ioc 0 ⌊z⌋₊, |w z d|) ≤ z := by
    refine (sum_le_sum fun d hd ↦ ?_).trans (graham_log_weight_sum_le hz)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdz : (d : ℝ) ≤ z := (Nat.le_floor_iff' (mem_Ioc.mp hd).1.ne').mp (mem_Ioc.mp hd).2
    have hlog : 0 ≤ Real.log (z / d) := Real.log_nonneg ((one_le_div hdpos).mpr hdz)
    have habs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg hlog]
    exact mul_le_of_le_one_left hlog habs
  simp_rw [hfilter]
  exact (graham_bilinear_rounding_le m ⌊z₁⌋₊ ⌊z₂⌋₊ (w z₁) (w z₂)).trans
    (mul_le_mul (hw z₁ h₁) (hw z₂ h₂) (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))

/-- The floor error from Graham 1978 page 89 also costs at most twice
the sample length after excluding the term at one in the small-product range. -/
theorem graham_small_product_rounding_from_two (m : ℕ) {z₁ z₂ : ℝ}
    (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂) (hm : z₁ * z₂ ≤ (m : ℝ)) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂),
        (ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e))) -
      (∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e)) *
        ((m : ℝ) / d.lcm e))| ≤ 2 * (m : ℝ) := by
  let W (z : ℝ) (n : ℕ) :=
    ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)
  let R := ∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
    ((ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
    ((ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e)) *
    ((m : ℝ) / d.lcm e)
  have hm₁ : 1 ≤ m := by
    have hr : (1 : ℝ) ≤ z₁ * z₂ := one_le_mul_of_one_le_of_one_le h₁ h₂
    exact_mod_cast hr.trans hm
  have hins : insert 1 (Icc 2 m) = Ioc 0 m := by
    ext n
    simp only [mem_insert, mem_Icc, mem_Ioc]
    omega
  have hsplit :
      (∑ n ∈ Ioc 0 m, W z₁ n * W z₂ n) =
        Real.log z₁ * Real.log z₂ + ∑ n ∈ Icc 2 m, W z₁ n * W z₂ n := by
    rw [← hins, sum_insert (by simp)]
    simp [W, sum_filter, h₁, h₂]
  have hround := graham_log_bilinear_rounding_le m h₁ h₂
  change |(∑ n ∈ Ioc 0 m, W z₁ n * W z₂ n) - R| ≤ z₁ * z₂ at hround
  rw [hsplit] at hround
  have hlog : |Real.log z₁ * Real.log z₂| ≤ z₁ * z₂ := by
    rw [abs_of_nonneg (mul_nonneg (Real.log_nonneg h₁) (Real.log_nonneg h₂))]
    exact mul_le_mul (Real.log_le_self (by linarith)) (Real.log_le_self (by linarith))
      (Real.log_nonneg h₂) (by linarith)
  change |(∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) - R| ≤ _
  calc
    _ = |(Real.log z₁ * Real.log z₂ + (∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) - R) -
        Real.log z₁ * Real.log z₂| := by congr 1; ring
    _ ≤ z₁ * z₂ + z₁ * z₂ := by
      refine (?_ : _ ≤ _ + _).trans (add_le_add hround hlog)
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Real.log z₁ * Real.log z₂ + (∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) - R)
          0 (Real.log z₁ * Real.log z₂)
    _ ≤ _ := by linarith

/-- The product budget for divisor-pair rounding is too large for a linear
error uniformly in Graham's large-product range, even at equal cutoffs. -/
theorem graham_rounding_budget_not_linear (C : ℝ) :
    ∃ m : ℕ, 1 < (m : ℝ) ∧ (m : ℝ) < (m : ℝ) * m ∧ C * (m : ℝ) < (m : ℝ) * m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 C)
  have h₁ : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hC : C < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans h₁
  exact ⟨m, h₁, by simpa using mul_lt_mul_of_pos_right h₁ hm₀,
    mul_lt_mul_of_pos_right hC hm₀⟩

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Dress, Iwaniec and Tenenbaum 1983, Theorem 1, divisor switching for the
sharp cutoff. Above one the full divisor sum vanishes. -/
theorem graham_sharp_cutoff_complement {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (∑ d ∈ n.divisors.filter (· ≤ t), (ArithmeticFunction.moebius d : ℝ)) =
      -∑ k ∈ n.divisors.filter (fun k ↦ t < n / k),
        (ArithmeticFunction.moebius (n / k) : ℝ) := by
  have hzero : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.one_apply_ne (show n ≠ 1 by omega),
      ArithmeticFunction.intCoe_apply] at h
    exact h
  have h := sum_filter_add_sum_filter_not n.divisors (· ≤ t)
    (fun d ↦ (ArithmeticFunction.moebius d : ℝ))
  simp only [not_le] at h
  rw [hzero] at h
  simp only [sum_filter] at h ⊢
  rw [Nat.sum_div_divisors n
    (fun d ↦ if t < d then (ArithmeticFunction.moebius d : ℝ) else 0)]
  linarith

/-- Graham 1978, Section 4, splits the logarithmic divisor sum into the von
Mangoldt term and the complementary divisor tail. -/
theorem graham_log_cutoff_complement {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)) =
      ArithmeticFunction.vonMangoldt n +
        ∑ k ∈ n.divisors.filter (fun k ↦ z < ((n / k : ℕ) : ℝ)),
          (ArithmeticFunction.moebius (n / k) : ℝ) * Real.log ((n / k : ℕ) / z) := by
  have hzero : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.one_apply_ne (show n ≠ 1 by omega),
      ArithmeticFunction.intCoe_apply] at h
    exact h
  have hfull : (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)) =
      ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℝ) * Real.log z -
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
        apply sum_congr rfl
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        rw [Real.log_div hz.ne' hd0, mul_sub]
      _ = _ := by
        have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
        change (∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
          -ArithmeticFunction.vonMangoldt n at hlog
        rw [sum_sub_distrib, ← sum_mul, hzero, zero_mul, zero_sub, hlog, neg_neg]
  have h := sum_filter_add_sum_filter_not n.divisors (fun d : ℕ ↦ (d : ℝ) ≤ z)
    (fun d ↦ (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d))
  simp only [not_le] at h
  have htail :
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ z < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)) =
        -(∑ d ∈ n.divisors.filter (fun d : ℕ ↦ z < (d : ℝ)),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (d / z)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := (hz.trans (mem_filter.mp hd).2).ne'
    rw [Real.log_div hz.ne' hd0, Real.log_div hd0 hz.ne']
    ring
  rw [hfull, htail] at h
  simp only [sum_filter] at h ⊢
  rw [Nat.sum_div_divisors n
    (fun d ↦ if z < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d / z) else 0)]
  linarith

/-- Graham 1978, pages 90 to 91. The logarithmic cutoff at a nontrivial
prime power is the logarithm of the smaller of the prime and the cutoff. -/
theorem graham_log_cutoff_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ (p ^ k).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)) =
      Real.log (min z (p : ℝ)) := by
  let w (d : ℕ) := if (d : ℝ) ≤ z then
    (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d) else 0
  rw [sum_filter]
  change (∑ d ∈ (p ^ k).divisors, w d) = _
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hs : (∑ j ∈ range k, w (p ^ (j + 1))) = w p := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [w, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j + 1 ≠ 0), hj]
  rw [hs, pow_zero]
  have hw : w 1 = Real.log z := by simp [w, hz]
  rw [hw]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hpz : (p : ℝ) ≤ z
  · rw [min_eq_right hpz]
    simp [w, hpz, ArithmeticFunction.moebius_apply_prime hp,
      Real.log_div (zero_lt_one.trans_le hz).ne' hp0.ne']
  · simp [w, hpz, min_eq_left (le_of_not_ge hpz)]

/-- The sharp cutoff moment is at most the sample length when each possible
omitted divisor is the integer itself. This is an endpoint case of Dress,
Iwaniec and Tenenbaum 1983, Theorem 1. -/
theorem graham_sharp_energy_of_le_twice_cutoff {m t : ℕ} (hm : m ≤ 2 * t + 1) :
    (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (· ≤ t), (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤ m := by
  calc
    _ ≤ ∑ _n ∈ Icc 2 m, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [graham_sharp_cutoff_complement (mem_Icc.mp hn).1]
      have hok (k : ℕ) (hk : k ∈ n.divisors) (hkt : t < n / k) : k = 1 := by
        have hkpos := Nat.pos_of_mem_divisors hk
        by_contra hne
        have hmul := Nat.mul_le_mul_right (t + 1) (show 2 ≤ k by omega)
        have hnlt : n < k * (t + 1) := by
          have hnm := (mem_Icc.mp hn).2
          omega
        have hdiv := (Nat.div_lt_iff_lt_mul hkpos).2 (by
          simpa only [Nat.mul_comm] using hnlt : n < (t + 1) * k)
        omega
      by_cases hnt : t < n
      · have hf : n.divisors.filter (fun k ↦ t < n / k) = {1} := by
          ext k
          simp only [mem_filter, mem_singleton]
          refine ⟨fun h ↦ hok k h.1 h.2, ?_⟩
          rintro rfl
          simp [hnt, show n ≠ 0 by have := (mem_Icc.mp hn).1; omega]
        rw [hf, sum_singleton, Nat.div_one]
        have habs : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
        rw [neg_sq, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) habs
      · have hf : n.divisors.filter (fun k ↦ t < n / k) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro k hk
          have ⟨hkd, hkt⟩ := mem_filter.mp hk
          have heq := hok k hkd hkt
          subst k
          exact hnt (by simpa using hkt)
        simp [hf]
    _ ≤ m := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      exact_mod_cast (by omega : m + 1 - 2 ≤ m)

end LeanLab.LPZ2007.SplitDensity837
