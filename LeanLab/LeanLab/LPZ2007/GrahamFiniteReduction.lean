import LeanLab.PNTPort.BV.TypeI
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
Finite reductions for the Graham correlations used in LPZ2007.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- Graham 1978, page 90. Subtract the complementary tail from the full Möbius logarithmic divisor sum. -/
theorem log_moebius_cutoff_eq_vonMangoldt_sub {z : ℝ} (hz : 0 < z)
    {n : ℕ} (hn : n ≠ 1) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (μ d : ℝ) * Real.log (z / d)) =
    Λ n - ∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
      (μ d : ℝ) * Real.log (z / d) := by
  have hμ : (∑ d ∈ n.divisors, (μ d : ℝ)) = 0 := by
    exact_mod_cast (show (∑ d ∈ n.divisors, μ d) = 0 by
      rw [← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply, ite_eq_right hn])
  have hfull : (∑ d ∈ n.divisors, (μ d : ℝ) * Real.log (z / d)) = Λ n := by
    calc
      _ = ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log z - Real.log d) := by
        refine sum_congr rfl fun d hd => ?_
        rw [Real.log_div hz.ne' (by exact_mod_cast Nat.pos_of_mem_divisors hd |>.ne')]
      _ = _ := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, zero_mul, zero_sub]
        simpa only [ArithmeticFunction.log_apply, neg_neg] using
          congrArg Neg.neg (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  apply eq_sub_of_add_eq
  simpa only [not_le, hfull] using
    (sum_filter_add_sum_filter_not n.divisors
      (fun d : ℕ => (d : ℝ) ≤ z) (fun d => (μ d : ℝ) * Real.log (z / d)))

/-- Graham 1978, page 91. At a prime power, only the unit and prime divisors contribute. -/
theorem log_moebius_cutoff_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ (p ^ k).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (μ d : ℝ) * Real.log (z / d)) = min (Real.log z) (Real.log p) := by
  rw [sum_filter]
  have hsubset : ({1, p} : Finset ℕ) ⊆ (p ^ k).divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with hd | hd <;> subst d
    · exact (Nat.one_mem_divisors).2 (pow_ne_zero _ hp.ne_zero)
    · exact Nat.mem_divisors.mpr ⟨dvd_pow_self p hk.ne', pow_ne_zero _ hp.ne_zero⟩
  rw [← sum_subset hsubset]
  · rw [sum_pair hp.ne_one.symm]
    simp only [Nat.cast_one, ite_eq_left hz, ArithmeticFunction.moebius_apply_one, Int.cast_one,
      div_one, one_mul, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_one_mul]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    by_cases h : (p : ℝ) ≤ z
    · rw [ite_eq_left h, min_eq_right (Real.log_le_log hp' h),
        Real.log_div (zero_lt_one.trans_le hz).ne' hp'.ne']
      ring
    · rw [ite_eq_right h, add_zero, min_eq_left (Real.log_le_log (zero_lt_one.trans_le hz) (le_of_not_ge h))]
  · intro d hd hnot
    obtain ⟨j, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hd
    have hj : 2 ≤ j := by
      by_contra! hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp at hnot
    have hμ : μ (p ^ j) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    simp [hμ]

/-- Graham 1978, page 90. Write an index as the product of a complementary divisor and the original divisor. -/
theorem complementary_log_cutoff_reindex (F : ℕ → ℝ) (m : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (∑ n ∈ Icc 2 m, F n *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => z < (e : ℝ)),
        (μ e : ℝ) * Real.log (z / e))) =
    ∑ k ∈ Icc 1 m, ∑ e ∈ (Icc 1 (m / k)).filter (fun e : ℕ => z < (e : ℝ)),
      F (k * e) * ((μ e : ℝ) * Real.log (z / e)) := by
  let G (k e : ℕ) := if z < (e : ℝ) then F (k * e) * ((μ e : ℝ) * Real.log (z / e)) else 0
  calc
    _ = ∑ n ∈ Icc 1 m, F n *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => z < (e : ℝ)),
          (μ e : ℝ) * Real.log (z / e)) := by
      apply sum_subset (Icc_subset_Icc_left (by decide))
      intro n hn hn'
      have hn₁ : n = 1 := by
        simp only [mem_Icc] at hn hn'
        omega
      subst n
      simp [filter_singleton, not_lt_of_ge hz]
    _ = ∑ n ∈ Icc 1 m, ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2 := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_filter, mul_sum, ← Nat.map_div_left_divisors, sum_map]
      refine sum_congr rfl fun e he => ?_
      have h := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)
      change F n * (if z < (e : ℝ) then (μ e : ℝ) * Real.log (z / e) else 0) =
        G (n / e) e
      simp [G, h, mul_ite]
    _ = _ := by
      rw [LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal (fun p => G p.1 p.2) m]
      simp only [G, sum_filter]

/-- Graham 1978, page 90, display 19. Expand the bilinear sum using the two
complementary tails. The tails here use the logarithm of cutoff over divisor. -/
theorem bilinear_log_cutoff_complement_expansion {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂)
    (m : ℕ) :
    let A (z : ℝ) (n : ℕ) :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)
    let B (z : ℝ) (n : ℕ) :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)), (μ d : ℝ) * Real.log (z / d)
    (∑ n ∈ Icc 2 m, A z₁ n * A z₂ n) =
      (∑ n ∈ Icc 2 m, Λ n ^ 2) -
      (∑ n ∈ Icc 2 m, Λ n * (B z₁ n + B z₂ n)) +
      (∑ n ∈ Icc 2 m, B z₁ n * B z₂ n) := by
  intro A B
  calc
    _ = ∑ n ∈ Icc 2 m,
        (Λ n ^ 2 - Λ n * (B z₁ n + B z₂ n) + B z₁ n * B z₂ n) := by
      refine sum_congr rfl fun n hn => ?_
      have hn' : n ≠ 1 := by
        have := (mem_Icc.mp hn).1
        omega
      have ha₁ : A z₁ n = Λ n - B z₁ n := log_moebius_cutoff_eq_vonMangoldt_sub h₁ hn'
      have ha₂ : A z₂ n = Λ n - B z₂ n := log_moebius_cutoff_eq_vonMangoldt_sub h₂ hn'
      rw [ha₁, ha₂]
      ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib]

/-- Count the common multiples in Graham 1978, page 89, display 15. -/
theorem bilinear_divisor_sum_eq_lcm {m a b : ℕ} (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ a), f d) *
      (∑ e ∈ n.divisors.filter (fun e => e ≤ b), g e)) =
    ∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b, (f d * g e) * ↑(m / d.lcm e) := by
  have hfilter (n c : ℕ) (hn : 0 < n) :
      n.divisors.filter (fun d => d ≤ c) = (Icc 1 c).filter (fun d => d ∣ n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hc⟩, hd⟩
    · rintro ⟨⟨_, hc⟩, hd⟩
      exact ⟨⟨hd, hn.ne'⟩, hc⟩
  calc
    _ = ∑ n ∈ Ioc 0 m, ∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b,
        if d.lcm e ∣ n then f d * g e else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [hfilter n a (mem_Ioc.mp hn).1, hfilter n b (mem_Ioc.mp hn).1]
      rw [sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ n <;> simp [hd, Nat.lcm_dvd_iff]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hs : (Ioc 0 m).filter (fun n => d.lcm e ∣ n) =
          (range (m + 1)).filter (fun n => n ≠ 0 ∧ d.lcm e ∣ n) := by
        ext n
        simp only [mem_filter, mem_Ioc, mem_range]
        omega
      rw [hs, Nat.card_multiples']

/-- An absolute weight bound for the rounding error in Graham 1978, page 89, display 16. -/
theorem log_moebius_weights_abs_sum_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Icc 1 ⌊z⌋₊, |(μ d : ℝ) * Real.log (z / d)|) ≤ 2 * z := by
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hcard : ((Icc 1 ⌊z⌋₊).card : ℝ) ≤ z := by
    simpa [Nat.card_Icc] using Nat.floor_le hzpos.le
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (Real.log z - Real.log d) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd₁
      have hdz : (d : ℝ) ≤ z := (Nat.le_floor_iff hzpos.le).mp hd₂
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg ((one_le_div hdpos).mpr hdz))]
      have hμ : |(μ d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa only [one_mul, Real.log_div hzpos.ne' hdpos.ne'] using
        mul_le_mul_of_nonneg_right hμ (Real.log_nonneg ((one_le_div hdpos).mpr hdz))
    _ = ((Icc 1 ⌊z⌋₊).card : ℝ) * Real.log z -
        ∑ d ∈ Ioc 0 ⌊z⌋₊, Real.log d := by
      have hI : Icc 1 ⌊z⌋₊ = Ioc 0 ⌊z⌋₊ := by
        ext d
        simp only [mem_Icc, mem_Ioc]
        omega
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      rw [hI]
    _ ≤ 2 * z := by
      linarith [Real.le_sum_log' hz, mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hz)]

/-- Replacing each count by real division costs at most one per common multiple weight. -/
theorem bilinear_divisor_floor_error {m a b : ℕ} (f g : ℕ → ℝ) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ a), f d) *
      (∑ e ∈ n.divisors.filter (fun e => e ≤ b), g e)) -
      (∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b, (f d * g e) * ((m : ℝ) / (d.lcm e : ℕ)))| ≤
    (∑ d ∈ Icc 1 a, |f d|) * (∑ e ∈ Icc 1 b, |g e|) := by
  rw [bilinear_divisor_sum_eq_lcm]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ d ∈ Icc 1 a, |∑ e ∈ Icc 1 b,
        (f d * g e) * (↑(m / d.lcm e) - (m : ℝ) / (d.lcm e : ℕ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b, |f d| * |g e| := by
      refine sum_le_sum fun d _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
      rw [abs_mul, abs_mul]
      have hnonneg : 0 ≤ (m : ℝ) / (d.lcm e : ℕ) := by positivity
      rw [← Nat.floor_div_eq_div (K := ℝ) m (d.lcm e)]
      have hle : (⌊(m : ℝ) / (d.lcm e : ℕ)⌋₊ : ℝ) ≤ (m : ℝ) / (d.lcm e : ℕ) :=
        Nat.floor_le hnonneg
      have hlt := Nat.lt_floor_add_one ((m : ℝ) / (d.lcm e : ℕ))
      exact mul_le_of_le_one_right (by positivity) (by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith)
    _ = _ := by rw [sum_mul]; simp_rw [mul_sum]

/-- Graham 1978, page 89, displays 15 and 16. Bound the rounding error and remove the unit index. -/
theorem bilinear_log_cutoff_floor_error {z₁ z₂ : ℝ} (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂)
    {m : ℕ} (hm : 1 ≤ m) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
        (μ d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂),
        (μ e : ℝ) * Real.log (z₂ / e))) -
      (∑ d ∈ Icc 1 ⌊z₁⌋₊, ∑ e ∈ Icc 1 ⌊z₂⌋₊,
        ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) *
        ((m : ℝ) / (d.lcm e : ℕ)))| ≤ 5 * z₁ * z₂ := by
  let f (z : ℝ) (d : ℕ) := (μ d : ℝ) * Real.log (z / d)
  let S (n : ℕ) :=
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁), f z₁ d) *
    (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂), f z₂ e)
  let T := ∑ d ∈ Icc 1 ⌊z₁⌋₊, ∑ e ∈ Icc 1 ⌊z₂⌋₊,
    f z₁ d * f z₂ e * ((m : ℝ) / (d.lcm e : ℕ))
  change |(∑ n ∈ Icc 2 m, S n) - T| ≤ _
  have hz₁ : 0 < z₁ := zero_lt_one.trans_le h₁
  have hz₂ : 0 < z₂ := zero_lt_one.trans_le h₂
  have hround : |(∑ n ∈ Ioc 0 m, S n) - T| ≤ 4 * z₁ * z₂ := by
    have hh := bilinear_divisor_floor_error (m := m) (a := ⌊z₁⌋₊) (b := ⌊z₂⌋₊) (f z₁) (f z₂)
    have hprod : (∑ d ∈ Icc 1 ⌊z₁⌋₊, |f z₁ d|) * (∑ e ∈ Icc 1 ⌊z₂⌋₊, |f z₂ e|) ≤
        (2 * z₁) * (2 * z₂) :=
      mul_le_mul (log_moebius_weights_abs_sum_le h₁) (log_moebius_weights_abs_sum_le h₂)
        (by positivity) (by positivity)
    simp only [Nat.le_floor_iff hz₁.le, Nat.le_floor_iff hz₂.le] at hh
    have hh' : |(∑ n ∈ Ioc 0 m, S n) - T| ≤ (2 * z₁) * (2 * z₂) := hh.trans hprod
    convert hh' using 1
    ring
  have hunit : |S 1| ≤ z₁ * z₂ := by
    have ha : 0 ≤ Real.log z₁ := Real.log_nonneg h₁
    have hb : 0 ≤ Real.log z₂ := Real.log_nonneg h₂
    simp [S, f, filter_singleton, h₁, h₂, abs_of_nonneg ha, abs_of_nonneg hb, abs_mul]
    exact mul_le_mul (Real.log_le_self hz₁.le) (Real.log_le_self hz₂.le) hb hz₁.le
  have hsum : (∑ n ∈ Ioc 0 m, S n) = S 1 + ∑ n ∈ Icc 2 m, S n := by
    have hI₁ : Ioc 0 m = Icc 1 m := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    have hI₂ : Ioc 1 m = Icc 2 m := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI₁, ← add_sum_Ioc_eq_sum_Icc hm, hI₂]
  calc
    _ = |((∑ n ∈ Ioc 0 m, S n) - T) - S 1| := by rw [hsum]; congr 1; ring
    _ ≤ |(∑ n ∈ Ioc 0 m, S n) - T| + |S 1| := abs_sub _ _
    _ ≤ _ := by linarith only [hround, hunit]

/-- Graham 1978, page 89, before display 17. Use the totient sum to diagonalize the reciprocal least common multiple. -/
theorem reciprocal_lcm_bilinear_eq_totient (a b : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b, f d * g e / (d.lcm e : ℕ)) =
    ∑ r ∈ Icc 1 (min a b), (r.totient : ℝ) *
      (∑ d ∈ (Icc 1 a).filter (fun d => r ∣ d), f d / d) *
      (∑ e ∈ (Icc 1 b).filter (fun e => r ∣ e), g e / e) := by
  calc
    _ = ∑ d ∈ Icc 1 a, ∑ e ∈ Icc 1 b, ∑ r ∈ Icc 1 (min a b),
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (f d / d) * (g e / e) else 0 := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      have hd₀ : 0 < d := (mem_Icc.mp hd).1
      have he₀ : 0 < e := (mem_Icc.mp he).1
      have hgcd : (d.gcd e).divisors =
          (Icc 1 (min a b)).filter (fun r => r ∣ d ∧ r ∣ e) := by
        have hgd₀ : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ hd₀
        ext r
        simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hrd, hre⟩, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hrd hd₀, le_min
            ((Nat.le_of_dvd hd₀ hrd).trans (mem_Icc.mp hd).2)
            ((Nat.le_of_dvd he₀ hre).trans (mem_Icc.mp he).2)⟩, hrd, hre⟩
        · rintro ⟨_, hrd, hre⟩
          exact ⟨⟨hrd, hre⟩, hgd₀.ne'⟩
      have htot : (∑ r ∈ (d.gcd e).divisors, (r.totient : ℝ)) = (d.gcd e : ℕ) := by
        exact_mod_cast (Nat.sum_totient (d.gcd e))
      have hlcm : (1 : ℝ) / (d.lcm e : ℕ) =
          (d.gcd e : ℝ) / ((d : ℝ) * e) := by
        have h₁ : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd₀ he₀).ne'
        have h₂ : (d : ℝ) * e ≠ 0 := by positivity
        apply (div_eq_div_iff h₁ h₂).2
        rw [one_mul]
        exact_mod_cast (Nat.gcd_mul_lcm d e).symm
      rw [← sum_filter, ← hgcd, ← sum_mul, ← sum_mul, htot]
      calc
        _ = f d * g e * (1 / (d.lcm e : ℕ)) := by ring
        _ = _ := by rw [hlcm]; ring
    _ = _ := by
      rw [sum_comm]
      conv_lhs => enter [2, d]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_assoc, mul_sum]
      simp_rw [sum_mul, mul_sum, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : r ∣ e
      · simp only [he, and_true, ite_true]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : r ∣ d <;> simp [hd, mul_assoc]
      · simp [he]

/-- The floor-error bound from the small-product argument loses uniformity
in Graham's large-product range, page 90. -/
theorem floor_error_bound_not_uniform_large_prod (C : ℝ) :
    ∃ (z₁ z₂ : ℝ) (m : ℕ), 1 < z₁ ∧ z₁ ≤ z₂ ∧ z₂ ≤ (m : ℝ) ∧
      (m : ℝ) < z₁ * z₂ ∧ C * (m : ℝ) < 5 * z₁ * z₂ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 C)
  have hm₁ : 1 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmC : C < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans hm₁
  refine ⟨m, m, m, hm₁, le_rfl, le_rfl, ?_, ?_⟩
  · nlinarith only [mul_lt_mul_of_pos_right hm₁ hm₀]
  · nlinarith only [mul_lt_mul_of_pos_right hmC hm₀, sq_nonneg (m : ℝ)]

/-- CONDITIONAL ON the reciprocal least common multiple bound.
Dress, Iwaniec and Tenenbaum 1983, pages 53 and 54. For cutoffs up to the
square root of the sample size the reciprocal kernel bound gives the energy bound. -/
theorem moebius_energy_of_reciprocal_lcm_bound {t m : ℕ} (htm : t ^ 2 ≤ m) {B : ℝ}
    (hB : (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t, (μ d : ℝ) * (μ e : ℝ) / (d.lcm e : ℕ)) ≤ B) :
    (∑ n ∈ Icc 2 m, (∑ d ∈ n.divisors.filter (fun d => d ≤ t), (μ d : ℝ)) ^ 2) ≤
      (B + 1) * (m : ℝ) := by
  let T (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d => d ≤ t), (μ d : ℝ)
  let D := ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t, (μ d : ℝ) * (μ e : ℝ) / (d.lcm e : ℕ)
  change (∑ n ∈ Icc 2 m, T n ^ 2) ≤ _
  have hround : |(∑ n ∈ Ioc 0 m, T n ^ 2) - (m : ℝ) * D| ≤ (t : ℝ) ^ 2 := by
    have ha : (∑ d ∈ Icc 1 t, |(μ d : ℝ)|) ≤ t := by
      calc
        _ ≤ ∑ _d ∈ Icc 1 t, (1 : ℝ) :=
          sum_le_sum fun d _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        _ = _ := by simp [Nat.card_Icc]
    have h := bilinear_divisor_floor_error (m := m) (a := t) (b := t)
      (fun d => (μ d : ℝ)) (fun d => (μ d : ℝ))
    have hprod := mul_le_mul ha ha (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg t)
    have heq : (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
        (μ d : ℝ) * (μ e : ℝ) * ((m : ℝ) / (d.lcm e : ℕ))) = (m : ℝ) * D := by
      simp_rw [D, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      ring
    rw [heq] at h
    simpa only [T, pow_two] using h.trans hprod
  have hseg : Icc 2 m ⊆ Ioc 0 m := by
    intro n hn
    simp only [mem_Icc, mem_Ioc] at hn ⊢
    omega
  have hsub := sum_le_sum_of_subset_of_nonneg hseg (fun n _ _ => sq_nonneg (T n))
  have hmain : (m : ℝ) * D ≤ m * B := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg m)
  have ht : (t : ℝ) ^ 2 ≤ m := by exact_mod_cast htm
  linarith only [hsub, le_abs_self ((∑ n ∈ Ioc 0 m, T n ^ 2) - (m : ℝ) * D),
    hround, hmain, ht]

/-- If the cutoff contains every divisor, the sharp sum cancels at indices
above one. This is the saturated range of the sum on page 53 of Dress,
Iwaniec and Tenenbaum 1983. -/
theorem moebius_energy_eq_zero_of_le_cutoff {t m : ℕ} (hmt : m ≤ t) :
    (∑ n ∈ Icc 2 m, (∑ d ∈ n.divisors.filter (fun d => d ≤ t), (μ d : ℝ)) ^ 2) = 0 := by
  refine sum_eq_zero fun n hn => ?_
  have hn₂ := (mem_Icc.mp hn).1
  have hnₘ := (mem_Icc.mp hn).2
  have hall : n.divisors.filter (fun d => d ≤ t) = n.divisors :=
    filter_true_of_mem fun d hd => (Nat.divisor_le hd).trans (hnₘ.trans hmt)
  have hμ : (∑ d ∈ n.divisors, (μ d : ℝ)) = 0 := by
    exact_mod_cast (show (∑ d ∈ n.divisors, μ d) = 0 by
      rw [← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
        ite_eq_right (by omega : n ≠ 1)])
  simp [hall, hμ]

/-- CONDITIONAL ON the reciprocal least common multiple main term in
Graham 1978, pages 89 and 90, displays 17 and 18. The rounding step
gives the small-product correlation with a linear error. -/
theorem graham_small_product_of_reciprocal_lcm_main
    (hmain : ∃ B : ℝ, 0 ≤ B ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ ≤ z₂ →
      |(∑ d ∈ Icc 1 ⌊z₁⌋₊, ∑ e ∈ Icc 1 ⌊z₂⌋₊,
        ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) /
          (d.lcm e : ℕ)) - Real.log z₁| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ ≤ z₂ → ∀ m : ℕ,
      z₁ * z₂ ≤ (m : ℝ) →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
            (μ d : ℝ) * Real.log (z₁ / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂),
            (μ e : ℝ) * Real.log (z₂ / e))) - (m : ℝ) * Real.log z₁| ≤ C * (m : ℝ) := by
  obtain ⟨B, hB, hmain⟩ := hmain
  refine ⟨B + 5, by positivity, ?_⟩
  intro z₁ z₂ hz₁ hz₁₂ m hm
  have hz₂ := hz₁.trans_le hz₁₂
  have hprod : 1 ≤ z₁ * z₂ := by
    have hp := mul_pos (sub_pos.mpr hz₁) (sub_pos.mpr hz₂)
    nlinarith only [hz₁, hz₂, hp]
  have hm₁ : 1 ≤ m := by exact_mod_cast hprod.trans hm
  let S := ∑ d ∈ Icc 1 ⌊z₁⌋₊, ∑ e ∈ Icc 1 ⌊z₂⌋₊,
    ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) / (d.lcm e : ℕ)
  have hround := bilinear_log_cutoff_floor_error hz₁.le hz₂.le hm₁
  have heq : (∑ d ∈ Icc 1 ⌊z₁⌋₊, ∑ e ∈ Icc 1 ⌊z₂⌋₊,
    ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) *
      ((m : ℝ) / (d.lcm e : ℕ))) = (m : ℝ) * S := by
    simp_rw [S, mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    ring
  rw [heq] at hround
  have hweight : |(m : ℝ) * S - (m : ℝ) * Real.log z₁| ≤ m * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left (hmain z₁ z₂ hz₁ hz₁₂) (Nat.cast_nonneg m)
  refine (abs_sub_le _ ((m : ℝ) * S) _).trans ?_
  linarith only [hround, hweight, hm]

/-- After switching the complementary divisor, collect the surviving
Möbius terms in one coprime sum. Graham 1978, pages 90 and 91. -/
theorem complementary_moebius_progression {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (m : ℕ) (z : ℝ) :
    let a := d / d.gcd k
    (∑ e ∈ (Icc 1 (m / k)).filter (fun e : ℕ => d ∣ k * e ∧ z < (e : ℝ)),
        (μ e : ℝ) * Real.log (z / e)) =
      (μ a : ℝ) * ∑ j ∈ (Icc 1 (m / d.lcm k)).filter
        (fun j : ℕ => a.Coprime j ∧ z < (a * j : ℕ)),
        (μ j : ℝ) * Real.log (z / (a * j : ℕ)) := by
  intro a
  have hlcm : k * a = d.lcm k := by
    dsimp [a]
    rw [← Nat.mul_div_assoc k (Nat.gcd_dvd_left d k), Nat.mul_comm k d, Nat.lcm_eq_mul_div]
  have ha : 0 < a := by
    have hp : 0 < k * a := hlcm ▸ Nat.lcm_pos hd hk
    exact Nat.pos_of_mul_pos_left hp
  have hDvd (e : ℕ) : d ∣ k * e ↔ a ∣ e := by
    rw [← Nat.lcm_dvd_mul_self_left_iff_dvd_mul (k := k) (n := d), Nat.lcm_comm k d, ← hlcm]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hk, Nat.mul_dvd_mul_left k⟩
  let target := (Icc 1 (m / d.lcm k)).filter (fun j : ℕ => z < (a * j : ℕ))
  calc
    _ = ∑ j ∈ target, (μ (a * j) : ℝ) * Real.log (z / (a * j : ℕ)) := by
      refine sum_nbij' (fun e => e / a) (fun j => a * j) ?_ ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨heI, hed, hze⟩ := mem_filter.mp he
        obtain ⟨he₀, hem⟩ := mem_Icc.mp heI
        have hde : a ∣ e := (hDvd e).mp hed
        have hdiv := Nat.div_mul_cancel hde
        have hepos : 0 < e := he₀
        have hapos : 1 ≤ e / a := Nat.div_pos (Nat.le_of_dvd hepos hde) ha
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, ?_⟩, ?_⟩
        · rw [Nat.le_div_iff_mul_le (Nat.lcm_pos hd hk), ← hlcm, ← Nat.mul_assoc,
            Nat.mul_comm (e / a) k, Nat.mul_assoc, hdiv]
          simpa only [Nat.mul_comm e k] using (Nat.le_div_iff_mul_le hk).mp hem
        · simpa only [Nat.mul_comm a, hdiv] using hze
      · intro j hj
        obtain ⟨hjI, hzj⟩ := mem_filter.mp hj
        obtain ⟨hj₁, hjm⟩ := mem_Icc.mp hjI
        refine mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hj₁, ?_⟩, (hDvd _).mpr (dvd_mul_right a j), hzj⟩
        rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm _ k, ← Nat.mul_assoc, hlcm, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.lcm_pos hd hk)).mp hjm
      · intro e he
        rw [Nat.mul_comm, Nat.div_mul_cancel ((hDvd e).mp (mem_filter.mp he).2.1)]
      · intro j _
        exact Nat.mul_div_cancel_left j ha
      · intro e he
        rw [Nat.mul_comm a, Nat.div_mul_cancel ((hDvd e).mp (mem_filter.mp he).2.1)]
    _ = _ := by
      rw [mul_sum]
      have hfilter : (Icc 1 (m / d.lcm k)).filter
          (fun j : ℕ => a.Coprime j ∧ z < (a * j : ℕ)) =
          target.filter (fun j => a.Coprime j) := by
        ext j
        simp only [target, mem_filter]
        tauto
      rw [hfilter]
      simp only [target, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hzj : z < ((a * j : ℕ) : ℝ)
      · simp only [hzj, ite_true]
        by_cases h : a.Coprime j
        · rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
            Int.cast_mul, mul_assoc]
        · have hμ : μ (a * j) = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree
              (fun hs => h (Nat.coprime_of_squarefree_mul hs))
          simp [h, hμ]
      · rw [ite_eq_right hzj, ite_eq_right hzj]


/-- Put the one-sided complementary tail in coprime sums by collecting
the common divisor of each weight index and complementary divisor.
This is a one-sided variant of Graham 1978, pages 90 and 91. -/
theorem one_sided_log_tail_eq_coprime {z₁ z₂ : ℝ} (h₁ : 0 ≤ z₁) (h₂ : 1 ≤ z₂) (m : ℕ) :
    (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁), (μ d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => z₂ < (e : ℝ)), (μ e : ℝ) * Real.log (z₂ / e))) =
    ∑ k ∈ Icc 1 m, ∑ d ∈ Icc 1 ⌊z₁⌋₊,
      let a := d / d.gcd k
      ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ a : ℝ) *
        ∑ j ∈ (Icc 1 (m / d.lcm k)).filter
          (fun j : ℕ => a.Coprime j ∧ z₂ < (a * j : ℕ)),
          (μ j : ℝ) * Real.log (z₂ / (a * j : ℕ))) := by
  let w (z : ℝ) (d : ℕ) := (μ d : ℝ) * Real.log (z / d)
  let F (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁), w z₁ d
  change (∑ n ∈ Icc 2 m, F n *
    (∑ e ∈ n.divisors.filter (fun e : ℕ => z₂ < (e : ℝ)), w z₂ e)) = _
  rw [complementary_log_cutoff_reindex F m h₂]
  refine sum_congr rfl fun k hk => ?_
  let s := (Icc 1 (m / k)).filter (fun e : ℕ => z₂ < (e : ℝ))
  have hk₀ : 0 < k := (mem_Icc.mp hk).1
  have hF (e : ℕ) (he : e ∈ s) :
      F (k * e) = ∑ d ∈ Icc 1 ⌊z₁⌋₊, if d ∣ k * e then w z₁ d else 0 := by
    have he₀ : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
    have hkn := Nat.mul_pos hk₀ he₀
    rw [← sum_filter]
    unfold F
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc, Nat.le_floor_iff h₁]
    constructor
    · rintro ⟨⟨hd, _⟩, hz⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hkn, hz⟩, hd⟩
    · rintro ⟨⟨_, hz⟩, hd⟩
      exact ⟨⟨hd, hkn.ne'⟩, hz⟩
  calc
    _ = ∑ e ∈ s, ∑ d ∈ Icc 1 ⌊z₁⌋₊, if d ∣ k * e then w z₁ d * w z₂ e else 0 := by
      refine sum_congr rfl fun e he => ?_
      rw [hF e he, sum_mul]
      exact sum_congr rfl fun d _ => by simp only [w, ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      calc
        _ = w z₁ d * ∑ e ∈ (Icc 1 (m / k)).filter (fun e : ℕ => d ∣ k * e ∧ z₂ < (e : ℝ)),
            w z₂ e := by
          have hs : (Icc 1 (m / k)).filter (fun e : ℕ => d ∣ k * e ∧ z₂ < (e : ℝ)) =
              s.filter (fun e : ℕ => d ∣ k * e) := by
            ext e
            simp only [s, mem_filter]
            tauto
          rw [← sum_filter, hs, mul_sum]
        _ = _ := by
          dsimp only [w]
          rw [complementary_moebius_progression (mem_Icc.mp hd).1 hk₀ m z₂]

/-- The reciprocal power sum over multiples separates into the power
of the divisor and a partial power series. Graham 1978, page 85, Lemma 1. -/
theorem sum_rpow_multiples_eq {r m : ℕ} (hr : 0 < r) (a : ℝ) :
    (∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), (d : ℝ) ^ a) =
      (r : ℝ) ^ a * ∑ j ∈ Icc 1 (m / r), (j : ℝ) ^ a := by
  rw [mul_sum]
  refine sum_nbij' (fun d => d / r) (fun j => r * j) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdI, hdr⟩ := mem_filter.mp hd
    have hdpos := (mem_Icc.mp hdI).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos hdr) hr,
      Nat.div_le_div_right (mem_Icc.mp hdI).2⟩
  · intro j hj
    obtain ⟨hj₀, hjm⟩ := mem_Icc.mp hj
    have hu := (Nat.le_div_iff_mul_le hr).mp hjm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hj₀, by simpa [Nat.mul_comm] using hu⟩,
      dvd_mul_right _ _⟩
  · intro d hd
    rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]
  · intro j _
    exact Nat.mul_div_cancel_left _ hr
  · intro d hd
    rw [← Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg (d / r)), ← Nat.cast_mul,
      Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]

/-- The second moment of a negative power divisor sum is bounded by a
constant times the sample size. Graham 1978, page 85, Lemma 1. -/
theorem graham_divisor_power_second_moment {a : ℝ} (ha : a < 0) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, (d : ℝ) ^ a) ^ 2) ≤
      (m : ℝ) * (∑' j : ℕ, (j : ℝ) ^ (a - 1)) ^ 3 := by
  let w (d : ℕ) : ℝ := (d : ℝ) ^ a
  let S := ∑' j : ℕ, (j : ℝ) ^ (a - 1)
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (a - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hfilter (n : ℕ) (hn : n ∈ Ioc 0 m) :
      n.divisors.filter (fun d => d ≤ m) = n.divisors :=
    filter_eq_self.mpr fun d hd => (Nat.divisor_le hd).trans (mem_Ioc.mp hn).2
  have hcount : (∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, w d) ^ 2) =
      ∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m, w d * w e * (m / d.lcm e : ℕ) := by
    rw [← bilinear_divisor_sum_eq_lcm w w]
    exact sum_congr rfl fun n hn => by rw [hfilter n hn, pow_two]
  have hinner (r : ℕ) (hr : r ∈ Icc 1 m) :
      (∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), w d / d) ≤ (r : ℝ) ^ (a - 1) * S := by
    have heq : (∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), w d / d) =
        ∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), (d : ℝ) ^ (a - 1) := by
      refine sum_congr rfl fun d hd => ?_
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      exact (Real.rpow_sub_one (by exact_mod_cast hp.ne') a).symm
    rw [heq, sum_rpow_multiples_eq (mem_Icc.mp hr).1]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
  have hrow (r : ℕ) (hr : r ∈ Icc 1 m) :
      (r.totient : ℝ) *
        (∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), w d / d) *
        (∑ e ∈ (Icc 1 m).filter (fun e => r ∣ e), w e / e) ≤
      S ^ 2 * (r : ℝ) ^ (a - 1) := by
    let B := ∑ d ∈ (Icc 1 m).filter (fun d => r ∣ d), w d / d
    have hB : 0 ≤ B := sum_nonneg fun _ _ => by dsimp [w]; positivity
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
    have hr₀ : 0 < (r : ℝ) := by linarith
    calc
      _ ≤ (r : ℝ) * ((r : ℝ) ^ (a - 1) * S) * ((r : ℝ) ^ (a - 1) * S) := by
        gcongr
        · exact_mod_cast Nat.totient_le r
        all_goals exact hinner r hr
      _ = S ^ 2 * (r : ℝ) ^ (2 * a - 1) := by
        rw [show (2 * a - 1) = (1 + (a - 1)) + (a - 1) by ring,
          Real.rpow_add hr₀, Real.rpow_add hr₀, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)) (sq_nonneg _)
  change (∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, w d) ^ 2) ≤ (m : ℝ) * S ^ 3
  rw [hcount]
  calc
    _ ≤ (m : ℝ) * (∑ d ∈ Icc 1 m, ∑ e ∈ Icc 1 m, w d * w e / (d.lcm e : ℕ)) := by
      simp only [mul_sum]
      refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
      rw [show (m : ℝ) * (w d * w e / (d.lcm e : ℕ)) =
        w d * w e * ((m : ℝ) / (d.lcm e : ℕ)) by ring]
      exact mul_le_mul_of_nonneg_left (Nat.cast_div_le ..) (by dsimp [w]; positivity)
    _ ≤ (m : ℝ) * S ^ 3 := by
      rw [reciprocal_lcm_bilinear_eq_totient, min_self]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
      calc
        _ ≤ ∑ r ∈ Icc 1 m, S ^ 2 * (r : ℝ) ^ (a - 1) := sum_le_sum hrow
        _ ≤ S ^ 3 := by
          rw [← mul_sum, pow_succ]
          exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (sq_nonneg _)

end LeanLab.LPZ2007.SplitDensity837
