import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
Finite divisor identities for Graham 1978, pages 85 to 91.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- Exact multiple count in the expansion behind Graham 1978, page 89, display 15. -/
theorem sum_divisor_weights_mul_eq_lcm_count_t939 (m : ℕ) (s t : Finset ℕ)
    (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ∈ s), f d) *
      (∑ e ∈ n.divisors.filter (· ∈ t), g e)) =
      ∑ d ∈ s, ∑ e ∈ t, f d * g e * ((m / d.lcm e : ℕ) : ℝ) := by
  calc
    _ = ∑ n ∈ Ioc 0 m, ∑ d ∈ s, ∑ e ∈ t,
        if d.lcm e ∣ n then f d * g e else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 := (mem_Ioc.mp hn).1.ne'
      have hd : n.divisors.filter (· ∈ s) = s.filter (· ∣ n) := by
        ext d
        simp [Nat.mem_divisors, hn0, and_comm]
      have he : n.divisors.filter (· ∈ t) = t.filter (· ∣ n) := by
        ext e
        simp [Nat.mem_divisors, hn0, and_comm]
      rw [hd, he, sum_filter, sum_filter, sum_mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hdvd : d ∣ n <;> by_cases hevd : e ∣ n <;>
        simp [Nat.lcm_dvd_iff, hdvd, hevd]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- Replacing each multiple count by its real quotient costs at most the product of the
absolute weight sums. Graham 1978, page 89, display 15. -/
theorem abs_sum_divisor_weights_mul_sub_lcm_main_le_t939 (m : ℕ) (s t : Finset ℕ)
    (f g : ℕ → ℝ) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ∈ s), f d) *
      (∑ e ∈ n.divisors.filter (· ∈ t), g e)) -
        (m : ℝ) * (∑ d ∈ s, ∑ e ∈ t, f d * g e / (d.lcm e : ℝ))| ≤
      (∑ d ∈ s, |f d|) * (∑ e ∈ t, |g e|) := by
  rw [sum_divisor_weights_mul_eq_lcm_count_t939, mul_sum, sum_mul_sum]
  simp_rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  set q := d.lcm e
  have hfloor : ⌊(m : ℝ) / (q : ℝ)⌋₊ = m / q := by
    exact Nat.floor_div_eq_div m q
  have hlt := Nat.lt_floor_add_one ((m : ℝ) / (q : ℝ))
  rw [hfloor] at hlt
  have hle : ((m / q : ℕ) : ℝ) ≤ (m : ℝ) / (q : ℝ) := Nat.cast_div_le
  have herror : |((m / q : ℕ) : ℝ) - (m : ℝ) / (q : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hfactor :
      f d * g e * ((m / q : ℕ) : ℝ) - (m : ℝ) * (f d * g e / (q : ℝ)) =
        (f d * g e) * (((m / q : ℕ) : ℝ) - (m : ℝ) / (q : ℝ)) := by ring
  rw [hfactor, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (by positivity) herror

/-- The omitted index one costs at most the product of the two weights at one.
This gives the form of the floor error in Graham 1978, page 89, display 15. -/
theorem abs_sum_divisor_weights_mul_Icc_sub_lcm_main_le_t939
    {m : ℕ} (hm : 1 ≤ m) (s t : Finset ℕ) (f g : ℕ → ℝ) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (· ∈ s), f d) *
      (∑ e ∈ n.divisors.filter (· ∈ t), g e)) -
        (m : ℝ) * (∑ d ∈ s, ∑ e ∈ t, f d * g e / (d.lcm e : ℝ))| ≤
      (∑ d ∈ s, |f d|) * (∑ e ∈ t, |g e|) + |f 1 * g 1| := by
  let A (n : ℕ) : ℝ :=
    (∑ d ∈ n.divisors.filter (· ∈ s), f d) * (∑ e ∈ n.divisors.filter (· ∈ t), g e)
  let B : ℝ := (m : ℝ) * (∑ d ∈ s, ∑ e ∈ t, f d * g e / (d.lcm e : ℝ))
  have hone : |A 1| ≤ |f 1 * g 1| := by
    by_cases hs : 1 ∈ s <;> by_cases ht : 1 ∈ t <;> simp [A, sum_filter, hs, ht] <;> positivity
  have hI : Ioc 0 m = insert 1 (Icc 2 m) := by
    ext n
    simp only [mem_Ioc, mem_insert, mem_Icc]
    omega
  have hr : |(∑ n ∈ Ioc 0 m, A n) - B| ≤ (∑ d ∈ s, |f d|) * (∑ e ∈ t, |g e|) :=
    abs_sum_divisor_weights_mul_sub_lcm_main_le_t939 m s t f g
  rw [hI, sum_insert (by simp)] at hr
  change |(∑ n ∈ Icc 2 m, A n) - B| ≤ _
  rw [show (∑ n ∈ Icc 2 m, A n) - B =
      (A 1 + ∑ n ∈ Icc 2 m, A n) - B - A 1 by ring]
  exact (abs_sub _ _).trans (add_le_add hr hone)

/-- The sum of the nonnegative logarithmic cutoff weights is at most the cutoff.
Graham 1978, page 89, display 16. -/
theorem sum_log_cutoff_le_t939 {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Ioc 0 ⌊z⌋₊, Real.log (z / (d : ℝ))) ≤ z := by
  set N := ⌊z⌋₊
  have hN : 0 < N := Nat.le_floor (by simpa using hz)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hz0 : 0 < z := by positivity
  have hquot := Real.log_le_sub_one_of_pos (div_pos hz0 hNR)
  have hmul : (Real.log z - Real.log (N : ℝ) + 1) * (N : ℝ) ≤ z := by
    apply (le_div_iff₀ hNR).mp
    rw [Real.log_div hz0.ne' hNR.ne'] at hquot
    linarith
  calc
    _ = ∑ d ∈ Ioc 0 N, (Real.log z - Real.log (d : ℝ)) := by
      refine sum_congr rfl fun d hd => ?_
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      exact Real.log_div hz0.ne' hdR
    _ = (N : ℝ) * Real.log z - ∑ d ∈ Ioc 0 N, Real.log (d : ℝ) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    _ ≤ z := by linarith [Real.le_sum_log_nat (N := N)]

/-- The arithmetic progression counting error for the logarithmic Möbius coefficients.
Graham 1978, page 89, displays 15 and 16. -/
theorem graham_log_bilinear_floor_error_t939 {m : ℕ} (hm : 1 ≤ m)
    {z₁ z₂ : ℝ} (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) :
    let w (z : ℝ) (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁), w z₁ d) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂), w z₂ e)) -
        (m : ℝ) * (∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
          w z₁ d * w z₂ e / (d.lcm e : ℝ))| ≤ 2 * z₁ * z₂ := by
  dsimp only
  let w (z : ℝ) (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
  have hfilter (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
      n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z) =
        n.divisors.filter (· ∈ Ioc 0 ⌊z⌋₊) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    refine and_congr_right fun hd => ?_
    simp only [Nat.pos_of_mem_divisors hd, true_and, Nat.le_floor_iff hz]
  have hweight (z : ℝ) (hz : 1 ≤ z) {d : ℕ} (hd : d ∈ Ioc 0 ⌊z⌋₊) :
      |w z d| ≤ Real.log (z / (d : ℝ)) := by
    have hdz := (Nat.le_floor_iff (by linarith : 0 ≤ z)).mp (mem_Ioc.mp hd).2
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    have hlog : 0 ≤ Real.log (z / (d : ℝ)) := Real.log_nonneg ((one_le_div hd0).mpr hdz)
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [show w z d = (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) by rfl,
      abs_mul, abs_of_nonneg hlog]
    exact mul_le_of_le_one_left hlog hμ
  have hsum (z : ℝ) (hz : 1 ≤ z) : (∑ d ∈ Ioc 0 ⌊z⌋₊, |w z d|) ≤ z :=
    (sum_le_sum fun _ hd => hweight z hz hd).trans (sum_log_cutoff_le_t939 hz)
  have hone (z : ℝ) (hz : 1 ≤ z) : |w z 1| ≤ z := by
    have h1 : 1 ∈ Ioc 0 ⌊z⌋₊ := by simp [Nat.one_le_floor_iff, hz]
    refine (hweight z hz h1).trans ?_
    simp only [Nat.cast_one, div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrest := abs_sum_divisor_weights_mul_Icc_sub_lcm_main_le_t939 hm
    (Ioc 0 ⌊z₁⌋₊) (Ioc 0 ⌊z₂⌋₊) (w z₁) (w z₂)
  simp_rw [← hfilter _ z₁ (by linarith), ← hfilter _ z₂ (by linarith)] at hrest
  apply hrest.trans
  rw [abs_mul]
  have h₁ := mul_le_mul (hsum z₁ hz₁) (hsum z₂ hz₂) (sum_nonneg fun _ _ => abs_nonneg _)
    (by linarith : 0 ≤ z₁)
  have h₂ := mul_le_mul (hone z₁ hz₁) (hone z₂ hz₂) (abs_nonneg _)
    (by linarith : 0 ≤ z₁)
  linarith

/-- Selberg diagonalization of the lcm sum. Graham 1978, page 89,
the exact identity between displays 16 and 17. -/
theorem sum_lcm_form_eq_totient_form_t939 (a b : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 a, ∑ e ∈ Ioc 0 b, f d * g e / (d.lcm e : ℝ)) =
      ∑ r ∈ Ioc 0 a, (r.totient : ℝ) *
        ((∑ d ∈ (Ioc 0 a).filter (fun d => r ∣ d), f d / (d : ℝ)) *
         (∑ e ∈ (Ioc 0 b).filter (fun e => r ∣ e), g e / (e : ℝ))) := by
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 a) (e : ℕ) (he : e ∈ Ioc 0 b) :
      f d * g e / (d.lcm e : ℝ) =
        ∑ r ∈ Ioc 0 a, if r ∣ d ∧ r ∣ e then
          (r.totient : ℝ) * ((f d / (d : ℝ)) * (g e / (e : ℝ))) else 0 := by
    have hdpos := (mem_Ioc.mp hd).1
    have hepos := (mem_Ioc.mp he).1
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have heR : 0 < (e : ℝ) := by exact_mod_cast hepos
    have hℓR : 0 < (d.lcm e : ℝ) := by exact_mod_cast Nat.lcm_pos hdpos hepos
    have hdivs : (d.gcd e).divisors = (Ioc 0 a).filter (fun r => r ∣ d ∧ r ∣ e) := by
      ext r
      have hgd := (Nat.gcd_pos_of_pos_left e hdpos).ne'
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, mem_Ioc]
      refine ⟨fun ⟨⟨hrd, hre⟩, _⟩ => ⟨⟨?_, ?_⟩, hrd, hre⟩, fun h => ⟨h.2, hgd⟩⟩
      · exact Nat.pos_of_dvd_of_pos hrd hdpos
      · exact (Nat.le_of_dvd hdpos hrd).trans (mem_Ioc.mp hd).2
    have htot : (∑ r ∈ (Ioc 0 a).filter (fun r => r ∣ d ∧ r ∣ e), (r.totient : ℝ)) =
        (d.gcd e : ℝ) := by
      rw [← hdivs]
      exact_mod_cast Nat.sum_totient (d.gcd e)
    have hprod : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have hrecip : (1 : ℝ) / (d.lcm e : ℝ) =
        (d.gcd e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
      apply (div_eq_div_iff hℓR.ne' (mul_pos hdR heR).ne').mpr
      simpa only [one_mul] using hprod.symm
    calc
      _ = f d * g e * ((1 : ℝ) / (d.lcm e : ℝ)) := by ring
      _ = (f d / (d : ℝ)) * (g e / (e : ℝ)) * (d.gcd e : ℝ) := by
        rw [hrecip]
        ring
      _ = _ := by
        rw [← htot, sum_filter, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
  calc
    _ = ∑ d ∈ Ioc 0 a, ∑ e ∈ Ioc 0 b, ∑ r ∈ Ioc 0 a, if r ∣ d ∧ r ∣ e then
          (r.totient : ℝ) * ((f d / (d : ℝ)) * (g e / (e : ℝ))) else 0 :=
      sum_congr rfl fun d hd => sum_congr rfl fun e he => hterm d hd e he
    _ = ∑ d ∈ Ioc 0 a, ∑ r ∈ Ioc 0 a, ∑ e ∈ Ioc 0 b, if r ∣ d ∧ r ∣ e then
          (r.totient : ℝ) * ((f d / (d : ℝ)) * (g e / (e : ℝ))) else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Ioc 0 a, ∑ d ∈ Ioc 0 a, ∑ e ∈ Ioc 0 b, if r ∣ d ∧ r ∣ e then
          (r.totient : ℝ) * ((f d / (d : ℝ)) * (g e / (e : ℝ))) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_filter, sum_filter, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd, he]

/-- Möbius cancellation underlying Graham 1978, page 90, before display 19. -/
theorem sum_moebius_divisors_eq_zero_t939 {n : ℕ} (hn : n ≠ 1) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, hn, ↓reduceIte] using h

/-- When twice the sharp cutoff reaches the endpoint, only the full integer can be
omitted from its divisor sum. This is the complementary range in de la Bretèche,
Dress and Tenenbaum, page 4, display 2.7. -/
theorem mobius_cutoff_energy_le_of_half_t939 {m t : ℕ} (hmt : m ≤ 2 * t) :
    (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
        (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ _n ∈ Icc 2 m, (1 : ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn2, hnm⟩ := mem_Icc.mp hn
      have hn0 : 0 < n := by omega
      have hsum := sum_moebius_divisors_eq_zero_t939 (n := n) (by omega)
      by_cases hnt : n ≤ t
      · have hfilter : n.divisors.filter (fun d => d ≤ t) = n.divisors :=
          filter_true_of_mem fun d hd =>
            (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd)).trans hnt
        rw [hfilter, hsum]
        norm_num
      · have hfilter : n.divisors.filter (fun d => d ≤ t) = n.divisors.erase n := by
          ext d
          simp only [mem_filter, mem_erase]
          refine ⟨fun ⟨hd, hdt⟩ => ⟨by omega, hd⟩, ?_⟩
          rintro ⟨hdn, hd⟩
          have hd0 := Nat.pos_of_mem_divisors hd
          have hdvd := Nat.dvd_of_mem_divisors hd
          have hq0 := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hd0
          have hq : 2 ≤ n / d := by
            by_contra! hq
            have hq1 : n / d = 1 := by omega
            have hcancel := Nat.div_mul_cancel hdvd
            rw [hq1, one_mul] at hcancel
            exact hdn hcancel
          have h2d := Nat.mul_le_mul_right d hq
          rw [Nat.div_mul_cancel hdvd] at h2d
          exact ⟨hd, by omega⟩
        rw [hfilter]
        have herase := sum_erase_add n.divisors (fun d => (ArithmeticFunction.moebius d : ℝ))
          (Nat.mem_divisors_self n hn0.ne')
        rw [hsum] at herase
        rw [show ∑ d ∈ n.divisors.erase n, (ArithmeticFunction.moebius d : ℝ) =
            -(ArithmeticFunction.moebius n : ℝ) by linarith only [herase], neg_sq]
        have habs : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        rw [← sq_abs]
        nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
    _ ≤ (m : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      exact_mod_cast (show m + 1 - 2 ≤ m by omega)

/-- The finite cutoff-square error after replacing multiple counts by real quotients.
De la Bretèche, Dress and Tenenbaum, page 1, display 1.1. -/
theorem mobius_cutoff_energy_le_lcm_main_add_sq_t939 (m t : ℕ) :
    (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ t), (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤
      (m : ℝ) * (∑ d ∈ Ioc 0 t, ∑ e ∈ Ioc 0 t,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) /
          (d.lcm e : ℝ)) + (t : ℝ) ^ 2 := by
  let w : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
  have hfilter (n : ℕ) :
      n.divisors.filter (fun d => d ≤ t) =
        n.divisors.filter (· ∈ Ioc 0 t) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    exact and_congr_right fun hd => by simp [Nat.pos_of_mem_divisors hd]
  have hsum : (∑ d ∈ Ioc 0 t, |w d|) ≤ (t : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ Ioc 0 t, (1 : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        change |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
  have herror := abs_sum_divisor_weights_mul_sub_lcm_main_le_t939 m
    (Ioc 0 t) (Ioc 0 t) w w
  simp_rw [← hfilter, ← pow_two] at herror
  have hsub : Icc 2 m ⊆ Ioc 0 m := fun n hn =>
    mem_Ioc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  have hsq : (∑ d ∈ Ioc 0 t, |w d|) ^ 2 ≤ (t : ℝ) ^ 2 := by
    simp only [pow_two]
    exact mul_le_mul hsum hsum (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have herror' := (abs_le.mp herror).2.trans hsq
  dsimp [w] at herror'
  linarith only [herror']

/-- The upper cutoff is the von Mangoldt term plus the sum over complementary divisors.
Graham 1978, page 90, the identity before display 19. -/
theorem sum_log_moebius_cutoff_eq_vonMangoldt_add_complement_t939 {n : ℕ}
    (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
      ArithmeticFunction.vonMangoldt n +
        ∑ k ∈ n.divisors.filter (fun k : ℕ => z < ((n / k : ℕ) : ℝ)),
          (ArithmeticFunction.moebius (n / k) : ℝ) *
            Real.log (((n / k : ℕ) : ℝ) / z) := by
  have hfull : (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
        ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℝ) * Real.log z -
          (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
        refine sum_congr rfl fun d hd => ?_
        have hd0 : (d : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        rw [Real.log_div hz.ne' hd0, mul_sub]
      _ = _ := by
        have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
        simp only [ArithmeticFunction.log_apply] at hlog
        rw [sum_sub_distrib, ← sum_mul, sum_moebius_divisors_eq_zero_t939 (by omega), hlog]
        ring
  have hsplit := sum_filter_add_sum_filter_not n.divisors
    (fun d : ℕ => (d : ℝ) ≤ z)
    (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)))
  rw [hfull] at hsplit
  have htail :
      (∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
      -(∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z)) := by
    simp only [not_le, ← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne'
    rw [Real.log_div hz.ne' hd0, Real.log_div hd0 hz.ne']
    ring
  rw [htail] at hsplit
  have hswap := Nat.sum_div_divisors n
    (fun d => if z < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z) else 0)
  simp only [← sum_filter] at hswap
  rw [hswap]
  linarith

/-- The Möbius function times the logarithm is the negative convolution with von
Mangoldt. This is a finite identity for the prime number theorem input in Graham 1978,
page 85, display 6. -/
theorem moebius_mul_log_eq_neg_convolution_t939 (n : ℕ) :
    (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) =
      -((ArithmeticFunction.vonMangoldt * (ArithmeticFunction.moebius :
        ArithmeticFunction ℝ)) n) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ), by simp⟩
  have hf : f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      -ArithmeticFunction.vonMangoldt := by
    ext j
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.neg_apply]
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  have h : f = -(ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) := by
    calc
      f = f * 1 := by rw [mul_one]
      _ = f * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) := by
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = _ := by
        rw [← mul_assoc, hf]
        ext j
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
  exact congrArg (fun u : ArithmeticFunction ℝ => u n) h

/-- Sum a Dirichlet convolution by the first factor. This is the finite rearrangement
for the quantitative Möbius sum in Graham 1978, page 85, display 6. -/
theorem sum_convolution_Ioc_eq_t939 (m : ℕ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc 0 m, (f * g) n) =
      ∑ d ∈ Ioc 0 m, f d * (∑ k ∈ Ioc 0 (m / d), g k) := by
  have hterm (n : ℕ) :
      (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
    rw [ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal fun d k => f d * g k
  simp_rw [hterm]
  rw [sum_comm' (t' := Ioc 0 m) (s' := fun d => (Ioc 0 m).filter (fun n => d ∣ n))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 := (mem_Ioc.mp hd).1
    rw [mul_sum]
    refine sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      rcases mem_filter.mp hn with ⟨hn, hdn⟩
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hdn) hd0,
        Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
    · intro k hk
      rcases mem_Ioc.mp hk with ⟨hk0, hkm⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd0 hk0,
        mul_comm k d ▸ (Nat.le_div_iff_mul_le hd0).mp hkm⟩, dvd_mul_right d k⟩
    · intro n hn
      exact Nat.mul_div_cancel_left' (mem_filter.mp hn).2
    · intro k _
      exact Nat.mul_div_cancel_left k hd0
  · intro n d
    simp only [Nat.mem_divisors, mem_Ioc, mem_filter]
    constructor
    · rintro ⟨⟨hn0, hnm⟩, hdn, _⟩
      exact ⟨⟨⟨hn0, hnm⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn hn0,
        (Nat.le_of_dvd hn0 hdn).trans hnm⟩
    · rintro ⟨⟨⟨hn0, hnm⟩, hdn⟩, _⟩
      exact ⟨⟨hn0, hnm⟩, hdn, hn0.ne'⟩

/-- Logarithm-weighted Möbius cancellation as a sum of Chebyshev discrepancies.
The sum prepares the bound in Graham 1978, page 85, display 6. -/
theorem sum_moebius_log_eq_neg_psi_discrepancies_t939 {m : ℕ} (hm : m ≠ 0) :
    (∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)) =
      -(∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
        (Chebyshev.psi ((m / d : ℕ) : ℝ) - ((m / d : ℕ) : ℝ))) - 1 := by
  have hconvolution :
      (∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)) =
        -(∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
          Chebyshev.psi ((m / d : ℕ) : ℝ)) := by
    simp_rw [moebius_mul_log_eq_neg_convolution_t939,
      mul_comm ArithmeticFunction.vonMangoldt (ArithmeticFunction.moebius : ArithmeticFunction ℝ),
      sum_neg_distrib]
    rw [sum_convolution_Ioc_eq_t939]
    simp [Chebyshev.psi, ArithmeticFunction.intCoe_apply]
  rw [hconvolution]
  simp_rw [mul_sub, sum_sub_distrib]
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hunit :
      (∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) * ((m / d : ℕ) : ℝ)) = 1 := by
    calc
      _ = ∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
          (∑ k ∈ Ioc 0 (m / d), (ArithmeticFunction.zeta k : ℝ)) := by
        refine sum_congr rfl fun d _ => congrArg ((ArithmeticFunction.moebius d : ℝ) * ·) ?_
        calc
          _ = ∑ _k ∈ Ioc 0 (m / d), (1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
          _ = _ := by
            refine sum_congr rfl fun k hk => ?_
            simp [ArithmeticFunction.zeta_apply, (mem_Ioc.mp hk).1.ne']
      _ = ∑ n ∈ Ioc 0 m, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n :=
        (sum_convolution_Ioc_eq_t939 m ArithmeticFunction.moebius ArithmeticFunction.zeta).symm
      _ = _ := by
        rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply, Finset.sum_ite_eq', hmone]
  rw [hunit]
  ring

/-- Switch complementary divisors in a bilinear divisor sum. The variables are
the direct divisor, the complementary divisor and a multiple of their least
common multiple. Graham 1978, pages 90 and 91, displays 19 and 20. -/
theorem sum_complementary_divisor_weights_eq_lcm_t939 (m : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, f d) *
      (∑ k ∈ n.divisors, g (n / k))) =
      ∑ d ∈ Ioc 0 m, ∑ k ∈ Ioc 0 m,
        f d * (∑ r ∈ Ioc 0 (m / d.lcm k), g ((d / d.gcd k) * r)) := by
  classical
  let S := Ioc 0 m
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S, ∑ k ∈ S,
        if d.lcm k ∣ n then f d * g (n / k) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hn' := mem_Ioc.mp hn
      have heq : n.divisors = S.filter (· ∣ n) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, S, mem_Ioc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1,
          (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩, h.1⟩, fun h => ⟨h.2, hn'.1.ne'⟩⟩
      rw [heq, sum_filter, sum_filter, sum_mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
      by_cases hdn : d ∣ n <;> by_cases hkn : k ∣ n <;>
        simp [Nat.lcm_dvd_iff, hdn, hkn]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter, mul_sum]
      have hd0 := (mem_Ioc.mp hd).1
      have hk0 := (mem_Ioc.mp hk).1
      have hl0 : 0 < d.lcm k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' hk0.ne')
      have hl : d.lcm k = k * (d / d.gcd k) := by
        rw [Nat.lcm_eq_mul_div, mul_comm d k, Nat.mul_div_assoc k (Nat.gcd_dvd_left d k)]
      refine sum_nbij' (fun n => n / d.lcm k) (fun r => d.lcm k * r) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rcases mem_filter.mp hn with ⟨hn, hln⟩
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hln) hl0,
          Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
      · intro r hr
        rcases mem_Ioc.mp hr with ⟨hr0, hrm⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hl0 hr0,
          mul_comm r (d.lcm k) ▸ (Nat.le_div_iff_mul_le hl0).mp hrm⟩, dvd_mul_right _ _⟩
      · intro n hn
        exact Nat.mul_div_cancel_left' (mem_filter.mp hn).2
      · intro r _
        exact Nat.mul_div_cancel_left r hl0
      · intro n hn
        have hn' : d.lcm k * (n / d.lcm k) = n :=
          Nat.mul_div_cancel_left' (mem_filter.mp hn).2
        have heq : k * ((d / d.gcd k) * (n / d.lcm k)) = n := by
          rw [← mul_assoc, ← hl, hn']
        exact congrArg (fun a : ℕ => f d * g a)
          (calc n / k = (k * ((d / d.gcd k) * (n / d.lcm k))) / k :=
                  congrArg (· / k) heq.symm
                _ = _ := Nat.mul_div_cancel_left _ hk0)

end LeanLab.LPZ2007.SplitDensity837
