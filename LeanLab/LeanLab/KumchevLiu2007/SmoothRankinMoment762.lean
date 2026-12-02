/-
P0088 page 12 Lemma 3.5. Tenenbaum 1995 page 359, Rankin's method.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import LeanLab.AlmostPrimes.RSLogSum

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius
attribute [local instance] Classical.propDecidable

/-- P0088 page 12 Lemma 3.5. The divisor coefficients of the Rankin weight
are nonnegative. Their prime power values are successive differences. -/
theorem smooth_rankin_coefficients762 (s : ℝ) (hs : 0 < s) :
    ∃ g : ArithmeticFunction ℝ, g.IsMultiplicative ∧ (∀ n, 0 ≤ g n) ∧
      (∀ n : ℕ, ∑ d ∈ n.divisors, g d = (n : ℝ) ^ s) ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ,
        g (p ^ (k + 1)) = ((p : ℝ) ^ s - 1) * ((p : ℝ) ^ s) ^ k := by
  let r : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) ^ s, by simpa only [Nat.cast_zero] using Real.zero_rpow hs.ne'⟩
  let g : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * r
  have hr : r.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change (↑(1 : ℕ) : ℝ) ^ s = 1
      simp
    intro m n _
    change ((m * n : ℕ) : ℝ) ^ s = (m : ℝ) ^ s * (n : ℝ) ^ s
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast.mul hr
  have hd (n : ℕ) : ∑ d ∈ n.divisors, g d = (n : ℝ) ^ s := by
    rw [← ArithmeticFunction.coe_zeta_mul_apply]
    change ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (↑ArithmeticFunction.moebius * r)) n = r n
    rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]
  have hpw (p : ℕ) (k : ℕ) : (((p ^ k : ℕ) : ℝ)) ^ s = ((p : ℝ) ^ s) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hlocal (p : ℕ) (hp : p.Prime) (k : ℕ) :
      g (p ^ (k + 1)) = ((p : ℝ) ^ s - 1) * ((p : ℝ) ^ s) ^ k := by
    have h1 := hd (p ^ k)
    have h2 := hd (p ^ (k + 1))
    rw [Nat.sum_divisors_prime_pow hp, hpw] at h1 h2
    rw [Finset.sum_range_succ, h1] at h2
    simp only [pow_succ, sub_mul, one_mul] at h2 ⊢
    linarith only [h2]
  refine ⟨g, hg, ?_, hd, hlocal⟩
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (g.map_zero).ge
  | one => rw [hg.map_one]; positivity
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hlocal p hp j]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow hp1 hs.le)) (by positivity)
  | coprime a b _ _ hab ha hb =>
    rw [hg.map_mul_of_coprime hab]
    exact mul_nonneg ha hb

/-- P0088 page 12 Lemma 3.5. Averaging a nonnegative divisor weight over
positive integers up to N gives at most N times its reciprocal sum. -/
theorem smooth_divisor_average762 (N : ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors.filter (· ∈ s), g d) ≤
      (N : ℝ) * ∑ d ∈ s, g d / d := by
  classical
  have hex : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors.filter (· ∈ s), g d) =
      ∑ d ∈ s, ∑ _n ∈ (Finset.Icc 1 N).filter (d ∣ ·), g d := by
    refine Finset.sum_comm' fun n d => ?_
    constructor
    · rintro ⟨hn, hd⟩
      obtain ⟨hdn, hds⟩ := Finset.mem_filter.mp hd
      exact ⟨Finset.mem_filter.mpr ⟨hn, Nat.dvd_of_mem_divisors hdn⟩, hds⟩
    · rintro ⟨hn, hd⟩
      obtain ⟨hnN, hdn⟩ := Finset.mem_filter.mp hn
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hnN).1
        omega
      exact ⟨hnN, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, hd⟩⟩
  rw [hex, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd0 := hs d hd
  have hdc : (0 : ℝ) < d := by exact_mod_cast hd0
  have hcard : ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
    have hmap : Set.MapsTo (fun n => n / d) ↑((Finset.Icc 1 N).filter (d ∣ ·))
        ↑(Finset.Icc 1 (N / d)) := by
      intro n hn
      obtain ⟨hnN, hdn⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnN
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn2⟩)
      exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa using Nat.le_of_dvd hn1 hdn)
    have hinj : Set.InjOn (fun n => n / d)
        ↑((Finset.Icc 1 N).filter (d ∣ ·)) := by
      intro m hm n hn heq
      have hdm := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
      have hdn := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      simpa only [Nat.div_mul_cancel hdm, Nat.div_mul_cancel hdn] using
        congrArg (· * d) heq
    exact (Finset.card_le_card_of_injOn (fun n => n / d) hmap hinj).trans_eq (by simp)
  have hcard' : (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ hdc]
    exact_mod_cast (Nat.le_div_iff_mul_le hd0).mp hcard
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((N : ℝ) / d) * g d := mul_le_mul_of_nonneg_right hcard' (hg d)
    _ = (N : ℝ) * (g d / d) := by ring

/-- P0088 page 12 Lemma 3.5. The positive Rankin weight on smooth numbers
up to N has a mean bounded uniformly in the cutoff. -/
theorem smooth_rankin_moment762 (z : ℝ) (hz : 1000 ≤ z) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (· ∈ Nat.smoothNumbers (⌊z⌋₊ + 1)),
      (n : ℝ) ^ (1 / Real.log z)) ≤ Real.exp 8 * N := by
  classical
  let s : ℝ := 1 / Real.log z
  let S := Nat.primesLE ⌊z⌋₊
  let T := (Finset.Icc 1 N).filter (· ∈ Nat.smoothNumbers (⌊z⌋₊ + 1))
  have hz0 : 0 < z := by linarith
  have hL : 2 ≤ Real.log z := by
    rw [← Real.exp_le_exp, Real.exp_log hz0, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add]
    have he := Real.exp_one_lt_d9
    have hsq := mul_nonneg (show 0 ≤ 3 - Real.exp 1 by linarith)
      (show 0 ≤ Real.exp 1 + 3 by positivity)
    nlinarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ≤ 1 / 2 := by
    dsimp [s]
    exact one_div_le_one_div_of_le (by norm_num) hL
  obtain ⟨g, hgMul, hg, hg_sum, hg_pp⟩ := smooth_rankin_coefficients762 s hs
  let f (n : ℕ) := g n / (n : ℝ)
  have hfnn (n : ℕ) : 0 ≤ f n := div_nonneg (hg n) (Nat.cast_nonneg n)
  have hf1 : f 1 = 1 := by simp [f, hgMul]
  have hfmul {a b : ℕ} (hab : a.Coprime b) : f (a * b) = f a * f b := by
    simp [f, hgMul.map_mul_of_coprime hab, mul_div_mul_comm]
  let q (p : ℕ) := (p : ℝ) ^ s / p
  let c (p : ℕ) := ((p : ℝ) ^ s - 1) / p
  have hq0 (p : ℕ) : 0 ≤ q p := by dsimp only [q]; positivity
  have hq (p : ℕ) (hp : p.Prime) : q p ≤ 3 / 4 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hsqrt : Real.sqrt (p : ℝ) ≤ (3 / 4 : ℝ) * p := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) hp0.le]
    dsimp only [q]
    rw [div_le_iff₀ hp0]
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) hs2).trans hsqrt
  have hc0 (p : ℕ) (hp : p.Prime) : 0 ≤ c p :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hs.le))
      (Nat.cast_nonneg _)
  have hseries (p : ℕ) (hp : p.Prime) :
      HasSum (fun k : ℕ => f (p ^ k)) (1 + c p / (1 - q p)) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hterm (k : ℕ) : f (p ^ (k + 1)) = c p * q p ^ k := by
      rw [show f (p ^ (k + 1)) = g (p ^ (k + 1)) / ((p ^ (k + 1) : ℕ) : ℝ) from rfl,
        hg_pp p hp k, Nat.cast_pow, pow_succ]
      dsimp only [c, q]
      rw [div_pow]
      field_simp
    have hgeom := (hasSum_geometric_of_lt_one (hq0 p) ((hq p hp).trans_lt (by norm_num))).mul_left (c p)
    have hshift : HasSum (fun k : ℕ => f (p ^ (k + 1))) (c p / (1 - q p)) := by
      simpa only [hterm, div_eq_mul_inv] using hgeom
    have hfull := (hasSum_nat_add_iff (f := fun k => f (p ^ k)) 1).mp hshift
    simpa [hf1, add_comm] using hfull
  have hsum (p : ℕ) (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p ^ k)‖) :=
    (hseries p hp).summable.norm
  have hEuler :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 hfmul
      (fun {p} hp => hsum p hp) S).2
  have hSfilter : S.filter Nat.Prime = S :=
    Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)
  rw [hSfilter] at hEuler
  have hFactored (n : ℕ) (hn : n ∈ T) : n ∈ Nat.factoredNumbers S := by
    refine Nat.mem_factoredNumbers'.mpr fun p hp hpd => Nat.mem_primesLE.mpr ⟨?_, hp⟩
    exact Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp (Finset.mem_filter.mp hn).2 p hp hpd)
  have hTsum :
      ∑ n ∈ T, f n ≤ ∏ p ∈ S, (1 + c p / (1 - q p)) := by
    have hprod : (∏ p ∈ S, ∑' k : ℕ, f (p ^ k)) =
        ∏ p ∈ S, (1 + c p / (1 - q p)) := by
      exact Finset.prod_congr rfl fun p hp => (hseries p (Nat.mem_primesLE.mp hp).2).tsum_eq
    rw [hprod] at hEuler
    rw [← Finset.sum_subtype_of_mem f hFactored]
    exact (Summable.sum_le_tsum (T.subtype (fun n => n ∈ Nat.factoredNumbers S))
      (fun n _ => hfnn n) hEuler.summable).trans_eq hEuler.tsum_eq
  have hlocal (p : ℕ) (hp : p ∈ S) :
      1 + c p / (1 - q p) ≤ Real.exp (8 * s * (Real.log p / p)) := by
    obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpReal : (p : ℝ) ≤ z := (Nat.cast_le.mpr hpz).trans (Nat.floor_le hz0.le)
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hb : Real.log p * s ≤ 1 := by
      dsimp only [s]
      rw [mul_one_div, div_le_iff₀ (by linarith : 0 < Real.log z), one_mul]
      exact Real.log_le_log hp0 hpReal
    have hpa : (p : ℝ) ^ s - 1 ≤ 2 * (Real.log p * s) := by
      rw [Real.rpow_def_of_pos hp0]
      exact (le_abs_self _).trans (by
        simpa only [abs_of_nonneg (mul_nonneg hlp hs.le)] using
          (Real.abs_exp_sub_one_le (x := Real.log p * s) (by
            rw [abs_of_nonneg (mul_nonneg hlp hs.le)]
            exact hb)))
    have hc : c p ≤ 2 * (Real.log p * s) / p :=
      div_le_div_of_nonneg_right hpa hp0.le
    have hq' : 0 < 1 - q p := by linarith [hq p hprime]
    have hdenom : c p / (1 - q p) ≤ 4 * c p := by
      rw [div_le_iff₀ hq']
      nlinarith only [mul_nonneg (hc0 p hprime) (show 0 ≤ 3 / 4 - q p by linarith [hq p hprime])]
    calc
      _ ≤ 1 + 8 * s * (Real.log p / p) := by
        linarith only [hdenom, hc, show 4 * (2 * (Real.log p * s) / p) =
          8 * s * (Real.log p / p) by ring]
      _ ≤ _ := by simpa only [add_comm] using
        Real.add_one_le_exp (8 * s * (Real.log p / p))
  have hprimeSum : (∑ p ∈ S, Real.log p / (p : ℝ)) ≤ Real.log z := by
    have hn : 1000 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
    have hn0 : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)
    exact (LeanLab.AlmostPrimes.RSLogSum.sum_log_div_lt_log _ hn).le.trans
      (Real.log_le_log hn0 (Nat.floor_le hz0.le))
  have hprod : (∏ p ∈ S, (1 + c p / (1 - q p))) ≤ Real.exp 8 := by
    calc
      _ ≤ ∏ p ∈ S, Real.exp (8 * s * (Real.log p / p)) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) hlocal
        have hprime := (Nat.mem_primesLE.mp hp).2
        have hden : 0 ≤ 1 - q p := by linarith [hq p hprime]
        exact add_nonneg zero_le_one (div_nonneg (hc0 p hprime) hden)
      _ = Real.exp (8 * s * ∑ p ∈ S, Real.log p / p) := by
        rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp 8 := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ 8 * s * Real.log z := mul_le_mul_of_nonneg_left hprimeSum (by positivity)
          _ = 8 := by dsimp only [s]; field_simp
  have hTpos (n : ℕ) (hn : n ∈ T) : 0 < n :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hmom : (∑ n ∈ T, (n : ℝ) ^ s) ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors.filter (· ∈ T), g d := by
    calc
      _ = ∑ n ∈ T, ∑ d ∈ n.divisors.filter (· ∈ T), g d := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← hg_sum, Finset.filter_eq_self.mpr]
        intro d hd
        have hdn := Nat.dvd_of_mem_divisors hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (hTpos n hn) hdn).trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩,
          Nat.mem_smoothNumbers_of_dvd (Finset.mem_filter.mp hn).2 hdn⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => Finset.sum_nonneg (fun d _ => hg d))
  calc
    _ ≤ (N : ℝ) * ∑ d ∈ T, f d :=
      hmom.trans (smooth_divisor_average762 N T hTpos g hg)
    _ ≤ (N : ℝ) * Real.exp 8 :=
      mul_le_mul_of_nonneg_left (hTsum.trans hprod) (Nat.cast_nonneg N)
    _ = Real.exp 8 * N := mul_comm _ _

/-- P0088 page 12 Lemma 3.5. Split the smooth count at the square root
of x and use the uniform Rankin moment above it. -/
theorem smooth_count_lemma35_proved762 :
    ∃ C x0 z0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ 2 ≤ z0 ∧ ∀ x z : ℝ, x0 ≤ x → z0 ≤ z →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => n ∈ Nat.smoothNumbers (⌊z⌋₊ + 1))).card : ℝ) ≤
          C * x * Real.exp (-Real.log x / (2 * Real.log z)) := by
  classical
  refine ⟨1 + Real.exp 8, 2, 1000, by positivity, by norm_num, by norm_num, ?_⟩
  intro x z hx hz
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL : 1 ≤ Real.log z := by
    refine (Real.le_log_iff_exp_le (by linarith : 0 < z)).mpr ?_
    linarith [Real.exp_one_lt_d9]
  let s := 1 / Real.log z
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    exact (div_le_iff₀ (by linarith : 0 < Real.log z)).mpr (by simpa using hL)
  let T := (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Nat.smoothNumbers (⌊z⌋₊ + 1))
  let P (n : ℕ) : Prop := (n : ℝ) ≤ Real.sqrt x
  have hSmall : ((T.filter P).card : ℝ) ≤ Real.sqrt x := by
    have hsub : T.filter P ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro n hn
      obtain ⟨hnT, hnP⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hnT).1).1,
        Nat.le_floor hnP⟩
    have hc : ((T.filter P).card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq
        (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact hc.trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hLarge : ((T.filter (fun n => ¬P n)).card : ℝ) * x ^ (s / 2) ≤ Real.exp 8 * x := by
    calc
      _ = ∑ _n ∈ T.filter (fun n => ¬P n), x ^ (s / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ T.filter (fun n => ¬P n), (n : ℝ) ^ s := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : Real.sqrt x ≤ n := (not_le.mp (Finset.mem_filter.mp hn).2).le
        rw [show x ^ (s / 2) = (Real.sqrt x) ^ s by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          congr 1
          ring]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hn' hs.le
      _ ≤ ∑ n ∈ T, (n : ℝ) ^ s := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ Real.exp 8 * (⌊x⌋₊ : ℝ) := smooth_rankin_moment762 z hz ⌊x⌋₊
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) (Real.exp_nonneg _)
  have hParts : ((T.filter P).card : ℝ) + ((T.filter (fun n => ¬P n)).card : ℝ) = T.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not T P (fun _ => (1 : ℝ))
  have hxpow : 0 < x ^ (s / 2) := Real.rpow_pos_of_pos hx0 _
  have hSqrt : Real.sqrt x ≤ x / x ^ (s / 2) := by
    rw [le_div_iff₀ hxpow, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (show 1 / 2 + s / 2 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  change (T.card : ℝ) ≤ (1 + Real.exp 8) * x * Real.exp (-Real.log x / (2 * Real.log z))
  calc
    _ ≤ x / x ^ (s / 2) + (Real.exp 8 * x) / x ^ (s / 2) := by
      rw [← hParts]
      exact add_le_add (hSmall.trans hSqrt) ((le_div_iff₀ hxpow).mpr hLarge)
    _ = (1 + Real.exp 8) * x / x ^ (s / 2) := by ring
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, Real.rpow_def_of_pos hx0]
      congr 1
      apply congrArg Real.exp
      dsimp [s]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628
