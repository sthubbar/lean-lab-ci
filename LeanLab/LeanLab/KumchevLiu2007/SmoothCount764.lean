import LeanLab.PNTSieve.MertensUpper
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Kumchev and Liu 2007, P0088 page 12 Lemma 3.5.
Source https://arxiv.org/abs/0801.0130.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task764

open Finset Real ArithmeticFunction
open scoped BigOperators

/-- P0088 page 12 Lemma 3.5. Multiplication by a smooth divisor identifies
the smooth multiples of that divisor with the smooth cofactors. -/
theorem card_smooth_multiples (N K d : ℕ) (hd : d ∈ Nat.smoothNumbers K) :
    ((Nat.smoothNumbersUpTo N K).filter (d ∣ ·)).card =
      (Nat.smoothNumbersUpTo (N / d) K).card := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hd)
  refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hS, hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmN, hmS⟩ := Nat.mem_smoothNumbersUpTo.mp hS
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨Nat.div_le_div_right hmN,
      Nat.mem_smoothNumbers_of_dvd hmS (Nat.div_dvd_of_dvd hdiv)⟩
  · intro m hm n hn heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2, heq]
  · intro m hm
    obtain ⟨hmN, hmS⟩ := Nat.mem_smoothNumbersUpTo.mp hm
    refine ⟨d * m, Finset.mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr
      ⟨?_, Nat.mul_mem_smoothNumbers hd hmS⟩, dvd_mul_right d m⟩, ?_⟩
    · simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hmN
    · exact Nat.mul_div_cancel_left _ hd0

/-- P0088 page 12 Lemma 3.5. Expand the logarithm of each smooth integer
into von Mangoldt weights and count the smooth cofactors. -/
theorem smooth_log_sum (N K : ℕ) :
    (∑ m ∈ Nat.smoothNumbersUpTo N K, Real.log m) =
      ∑ d ∈ Nat.smoothNumbersUpTo N K,
        vonMangoldt d * ((Nat.smoothNumbersUpTo (N / d) K).card : ℝ) := by
  let S := Nat.smoothNumbersUpTo N K
  have hdiv (m : ℕ) (hm : m ∈ S) : m.divisors = S.filter (· ∣ m) := by
    obtain ⟨hmN, hmS⟩ := Nat.mem_smoothNumbersUpTo.mp hm
    have hm0 := Nat.ne_zero_of_mem_smoothNumbers hmS
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨Nat.mem_smoothNumbersUpTo.mpr
        ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd).trans hmN,
          Nat.mem_smoothNumbers_of_dvd hmS hd⟩, hd⟩
    · exact fun h => ⟨h.2, hm0⟩
  calc
    _ = ∑ m ∈ S, ∑ d ∈ S.filter (· ∣ m), vonMangoldt d := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hdiv m hm, vonMangoldt_sum]
    _ = ∑ d ∈ S, ∑ m ∈ S.filter (d ∣ ·), vonMangoldt d := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        card_smooth_multiples N K d (Nat.mem_smoothNumbersUpTo.mp hd).2, mul_comm]

/-- P0088 page 12 Lemma 3.5. The prime power moment at exponent just below
one is bounded by the first Mertens sum. -/
theorem smooth_vonMangoldt_moment (N : ℕ) (z : ℝ) (hz : 3 ≤ z) :
    let s := (2 * Real.log z)⁻¹
    (∑ d ∈ Nat.smoothNumbersUpTo N (⌊z⌋₊ + 1),
      vonMangoldt d * (d : ℝ) ^ (s - 1)) ≤ 64 * Real.log z := by
  let s := (2 * Real.log z)⁻¹
  let K := ⌊z⌋₊ + 1
  let M := ⌊Real.log (N : ℝ) / Real.log 2⌋₊
  let F : ℕ → ℝ := fun d =>
    if d ∈ Nat.smoothNumbers K then vonMangoldt d * (d : ℝ) ^ (s - 1) else 0
  have hz0 : 0 < z := by linarith
  have hL : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz0).mpr (Real.exp_one_lt_three.le.trans hz)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs : s ≤ 1 / 2 := by
    dsimp [s]
    rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hFinset : Nat.smoothNumbersUpTo N K = (Finset.Ioc 0 N).filter (· ∈ Nat.smoothNumbers K) := by
    ext d
    rw [Nat.mem_smoothNumbersUpTo, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers h.2), h.1⟩, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩
  have hreindex := Chebyshev.sum_PrimePow_eq_sum_sum F (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [Nat.floor_natCast] at hreindex
  have hpterm (p j : ℕ) (hp : p.Prime) (hj : j ≠ 0) :
      F (p ^ j) = if p ≤ ⌊z⌋₊ then Real.log p * ((p : ℝ) ^ (s - 1)) ^ j else 0 := by
    have hsmooth : p ^ j ∈ Nat.smoothNumbers K ↔ p ≤ ⌊z⌋₊ := by
      rw [Nat.mem_smoothNumbers']
      constructor
      · intro h
        have hpK := h p hp (dvd_pow_self p hj)
        dsimp [K] at hpK
        omega
      · intro h q hq hqdp
        have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdp)
        simpa only [hqp, K, Nat.lt_succ_iff] using h
    simp only [F, hsmooth, vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp, Nat.cast_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul_natCast (by positivity)]
  have hmajor : (∑ d ∈ Nat.smoothNumbersUpTo N K, vonMangoldt d * (d : ℝ) ^ (s - 1)) ≤
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p * ∑ j ∈ Icc 1 M, ((p : ℝ) ^ (s - 1)) ^ j := by
    calc
      _ = ∑ d ∈ (Ioc 0 N).filter IsPrimePow, F d := by
        rw [hFinset, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : IsPrimePow d <;> simp [F, hd, vonMangoldt_apply]
      _ = _ := hreindex
      _ ≤ ∑ j ∈ Icc 1 M, ∑ p ∈ Nat.primesLE ⌊z⌋₊,
          Real.log p * ((p : ℝ) ^ (s - 1)) ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        let U := (Ioc 0 ⌊(N : ℝ) ^ (1 / (j : ℝ))⌋₊).filter Nat.Prime
        change (∑ p ∈ U, F (p ^ j)) ≤ _
        have hF : (∑ p ∈ U, F (p ^ j)) =
            ∑ p ∈ U.filter (· ≤ ⌊z⌋₊), Real.log p * ((p : ℝ) ^ (s - 1)) ^ j := by
          rw [Finset.sum_filter (s := U) (fun p => p ≤ ⌊z⌋₊)]
          exact Finset.sum_congr rfl fun p hp => hpterm p j (Finset.mem_filter.mp hp).2 hj0
        rw [hF]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
        · exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
        · have hpprime := Nat.prime_of_mem_primesLE hp
          exact mul_nonneg (Real.log_natCast_nonneg p) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) _)
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_add (1 / 2 : ℝ) (1 / 2)
    norm_num at h
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  have hgeom (p : ℕ) (hp : p ∈ Nat.primesLE ⌊z⌋₊) :
      (∑ j ∈ Icc 1 M, ((p : ℝ) ^ (s - 1)) ^ j) ≤ 8 / (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpz : (p : ℝ) ≤ z := (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le hz0.le)
    let r := (p : ℝ) ^ (s - 1)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
    have hr : r ≤ 3 / 4 := by
      calc
        r ≤ (p : ℝ) ^ (- (1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 3 / 4 := by
          rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, ← one_div,
            div_le_iff₀ (Real.sqrt_pos.mpr hp0)]
          have h := Real.le_sqrt_of_sq_le (show (4 / 3 : ℝ) ^ 2 ≤ p by linarith)
          linarith
    have hsmall : r ≤ 2 / (p : ℝ) := by
      change (p : ℝ) ^ (s - 1) ≤ _
      rw [Real.rpow_sub hp0, Real.rpow_one]
      apply div_le_div_of_nonneg_right _ hp0.le
      rw [Real.rpow_def_of_pos hp0]
      refine (Real.exp_le_exp.mpr ?_).trans hexp
      dsimp [s]
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith [Real.log_le_log hp0 hpz]
    have hindex : Icc 1 M = (range M).image Nat.succ := by
      ext j
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨hjl, hju⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    have hsum := (summable_geometric_of_lt_one hr0 (by linarith : r < 1)).sum_le_tsum (range M)
      (fun n _ => pow_nonneg hr0 n)
    rw [tsum_geometric_of_lt_one hr0 (by linarith)] at hsum
    change (∑ j ∈ Icc 1 M, r ^ j) ≤ _
    rw [hindex, Finset.sum_image (fun i _ j _ hij => Nat.succ.inj hij)]
    simp_rw [Nat.succ_eq_add_one, pow_succ', ← Finset.mul_sum]
    calc
      _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum hr0
      _ ≤ 4 * r := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - r)]
        nlinarith [mul_nonneg hr0 (show 0 ≤ 3 / 4 - r by linarith)]
      _ ≤ 4 * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by ring
  have hZ : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using (show (1 : ℝ) ≤ z by linarith))
  calc
    _ ≤ _ := hmajor
    _ ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p * (8 / (p : ℝ)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hgeom p hp) (Real.log_natCast_nonneg _)
    _ = 8 * LeanLab.PNTSieve.Mertens.C ⌊z⌋₊ := by
      rw [LeanLab.PNTSieve.Mertens.C_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := by
      have h := LeanLab.PNTSieve.Mertens.C_le _ hZ
      have hf : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)
      have hlog := Real.log_le_log hf (Nat.floor_le hz0.le)
      linarith

/-- P0088 page 12 Lemma 3.5. Count integers below the square root directly
and use the logarithmic weight on the remaining smooth integers. -/
theorem smooth_card_le_log_sum (N K : ℕ) (hN : 2 ≤ N) :
    ((Nat.smoothNumbersUpTo N K).card : ℝ) ≤ Real.sqrt N +
      2 / Real.log N * (∑ m ∈ Nat.smoothNumbersUpTo N K, Real.log m) := by
  let S := Nat.smoothNumbersUpTo N K
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hsmall : (∑ m ∈ S, if (m : ℝ) ≤ Real.sqrt N then (1 : ℝ) else 0) ≤ Real.sqrt N := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun m : ℕ => (m : ℝ) ≤ Real.sqrt N) ⊆ Icc 1 ⌊Real.sqrt N⌋₊ := by
      intro m hm
      obtain ⟨hmS, hm⟩ := Finset.mem_filter.mp hm
      have hm0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hmS).2
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hm⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hterm (m : ℕ) :
      (1 : ℝ) ≤ (if (m : ℝ) ≤ Real.sqrt N then 1 else 0) + 2 / Real.log N * Real.log m := by
    by_cases hm : (m : ℝ) ≤ Real.sqrt N
    · rw [ite_eq_left hm]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    · rw [ite_eq_right hm, zero_add]
      have hm' := Real.log_le_log (Real.sqrt_pos.mpr hN0) (lt_of_not_ge hm).le
      rw [Real.log_sqrt hN0.le] at hm'
      calc
        1 = 2 / Real.log N * (Real.log N / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  calc
    _ = ∑ _m ∈ S, (1 : ℝ) := by simp [S]
    _ ≤ ∑ m ∈ S, ((if (m : ℝ) ≤ Real.sqrt N then 1 else 0) + 2 / Real.log N * Real.log m) :=
      Finset.sum_le_sum fun m _ => hterm m
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hsmall le_rfl

/-- P0088 page 12 Lemma 3.5 for integer endpoints. The logarithmic moment
gives a strong induction on the endpoint for the smooth counting bound. -/
theorem smooth_count_nat (z : ℝ) (hz : 3 ≤ z) (N : ℕ) (hN : 1 ≤ N) :
    let s := (2 * Real.log z)⁻¹
    ((Nat.smoothNumbersUpTo N (⌊z⌋₊ + 1)).card : ℝ) ≤ Real.exp 128 * (N : ℝ) ^ (1 - s) := by
  let s := (2 * Real.log z)⁻¹
  let K := ⌊z⌋₊ + 1
  let C := Real.exp 128
  have hLz : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hz)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs : s ≤ 1 / 2 := by
    dsimp [s]
    rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hC : 2 ≤ C := by
    dsimp [C]
    linarith [Real.add_one_le_exp (128 : ℝ)]
  change ((Nat.smoothNumbersUpTo N K).card : ℝ) ≤ C * (N : ℝ) ^ (1 - s)
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    by_cases hsmall : Real.log N ≤ 256 * Real.log z
    · have hcoeff : (N : ℝ) ^ s ≤ C := by
        rw [Real.rpow_def_of_pos hN0]
        apply Real.exp_le_exp.mpr
        dsimp [s]
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith
      have hcard : (Nat.smoothNumbersUpTo N K).card ≤ N := by
        have h := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card N K
        omega
      calc
        _ ≤ (N : ℝ) := by exact_mod_cast hcard
        _ = (N : ℝ) ^ (1 - s) * (N : ℝ) ^ s := by
          rw [← Real.rpow_add hN0]
          simp
        _ ≤ _ := by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg hN0.le (1 - s))
    · have hlarge : 256 * Real.log z < Real.log N := lt_of_not_ge hsmall
      have hN2 : 2 ≤ N := by
        by_contra h
        have heq : N = 1 := by omega
        rw [heq, Nat.cast_one, Real.log_one] at hlarge
        linarith
      have hL : 0 < Real.log N := by linarith
      have hr : 0 ≤ 1 - s := by linarith
      have hterm (d : ℕ) (hd : d ∈ Nat.smoothNumbersUpTo N K) :
          vonMangoldt d * ((Nat.smoothNumbersUpTo (N / d) K).card : ℝ) ≤
            (C * (N : ℝ) ^ (1 - s)) * (vonMangoldt d * (d : ℝ) ^ (s - 1)) := by
        obtain ⟨hdN, hdS⟩ := Nat.mem_smoothNumbersUpTo.mp hd
        have hd0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hdS)
        by_cases h1 : d = 1
        · simp [h1]
        have hd2 : 1 < d := by omega
        have hdivN : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa)
        have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hpower : ((N / d : ℕ) : ℝ) ^ (1 - s) ≤ (N : ℝ) ^ (1 - s) * (d : ℝ) ^ (s - 1) := by
          calc
            _ ≤ ((N : ℝ) / (d : ℝ)) ^ (1 - s) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le hr
            _ = _ := by
              rw [Real.div_rpow hN0.le hdR, div_eq_mul_inv]
              rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg hdR]
        have hco := ih (N / d) (Nat.div_lt_self (by omega) hd2) hdivN
        calc
          _ ≤ vonMangoldt d * (C * ((N / d : ℕ) : ℝ) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_left hco vonMangoldt_nonneg
          _ ≤ vonMangoldt d * (C * ((N : ℝ) ^ (1 - s) * (d : ℝ) ^ (s - 1))) := by
            gcongr
          _ = _ := by ring
      have hlogs : (∑ m ∈ Nat.smoothNumbersUpTo N K, Real.log m) ≤
          (C * (N : ℝ) ^ (1 - s)) * (64 * Real.log z) := by
        rw [smooth_log_sum]
        have hm := smooth_vonMangoldt_moment N z hz
        change (∑ d ∈ Nat.smoothNumbersUpTo N K, vonMangoldt d * (d : ℝ) ^ (s - 1)) ≤
          64 * Real.log z at hm
        calc
          _ ≤ ∑ d ∈ Nat.smoothNumbersUpTo N K, (C * (N : ℝ) ^ (1 - s)) *
              (vonMangoldt d * (d : ℝ) ^ (s - 1)) := Finset.sum_le_sum hterm
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hm (by dsimp [C]; positivity)
      have hcut : 2 / Real.log N * (64 * Real.log z) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL]
        linarith
      have hsqrt : Real.sqrt N ≤ (N : ℝ) ^ (1 - s) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      let U := (N : ℝ) ^ (1 - s)
      have hU : 0 ≤ U := Real.rpow_nonneg hN0.le _
      change ((Nat.smoothNumbersUpTo N K).card : ℝ) ≤ C * U
      calc
        _ ≤ Real.sqrt N + 2 / Real.log N * (∑ m ∈ Nat.smoothNumbersUpTo N K, Real.log m) :=
          smooth_card_le_log_sum N K hN2
        _ ≤ U + 2 / Real.log N * ((C * U) * (64 * Real.log z)) :=
          add_le_add hsqrt (mul_le_mul_of_nonneg_left hlogs (by positivity))
        _ = U + C * U * (2 / Real.log N * (64 * Real.log z)) := by ring
        _ ≤ U + C * U * (1 / 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut
            (mul_nonneg (show 0 ≤ C by linarith) hU))
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hU]

/-- P0088 page 12 Lemma 3.5. The smooth integer count has the exponential
saving in the ratio of the two logarithms. -/
theorem lemma35_smooth_count (x z : ℝ) (hx : 1 ≤ x) (hz : 3 ≤ z) :
    ((Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊z⌋₊ + 1)).card : ℝ) ≤
      Real.exp 128 * x * Real.exp (-Real.log x / (2 * Real.log z)) := by
  let s := (2 * Real.log z)⁻¹
  have hz0 : 0 < Real.log z := Real.log_pos (by linarith)
  have hLz : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hz)
  have hs : s ≤ 1 / 2 := by
    dsimp [s]
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnx : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ Real.exp 128 * ((⌊x⌋₊ : ℕ) : ℝ) ^ (1 - s) := smooth_count_nat z hz ⌊x⌋₊ hnx
    _ ≤ Real.exp 128 * x ^ (1 - s) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx0.le) (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hx0.le,
        Real.rpow_def_of_pos hx0]
      have he : Real.log x * -s = -Real.log x / (2 * Real.log z) := by
        dsimp [s]
        ring
      rw [he]
      ring

end LeanLab.KumchevLiu2007.Task764
