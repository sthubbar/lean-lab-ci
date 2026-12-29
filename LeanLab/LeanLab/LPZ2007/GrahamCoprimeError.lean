import LeanLab.LPZ2007.GrahamQuantitativeMoebius
import LeanLab.LPZ2007.GrahamSquarefree

/-!
The coprime Möbius estimate in Graham 1978, displays 8 and 10.
AI wrote this Lean code. Goldbach is open.
-/

open scoped ArithmeticFunction.Moebius
open Finset
open Filter

namespace LeanLab.LPZ2007.SplitDensity837

/-- The unrestricted logarithmic Möbius sum has a uniform error estimate
from cutoff one. This is the smoothed form of Graham 1978, page 85, displays 7 and 8. -/
theorem graham_moebius_log_error_all (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℝ, 1 ≤ Y →
      |(∑ n ∈ Icc 1 ⌊Y⌋₊, (μ n : ℝ) / n * Real.log (Y / n)) - 1| ≤
        A / Real.log (2 * Y) ^ k := by
  obtain ⟨C, Y₀, hC, hY₀, hbase⟩ := graham_moebius_log_power_error k
  have hY₀pos : 0 < Y₀ := by linarith
  let M := ((⌊Y₀⌋₊ : ℕ) : ℝ) * Real.log Y₀ + 1
  have hM : 0 < M := by
    dsimp [M]
    have : 0 ≤ Real.log Y₀ := Real.log_nonneg (by linarith)
    positivity
  let A := max ((2 : ℝ) ^ k * C) (M * Real.log (2 * Y₀) ^ k)
  have hA : 0 < A := by
    exact (mul_pos (by positivity) hC).trans_le (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro Y hY
  have hYpos : 0 < Y := by linarith
  have hlog : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  rw [le_div_iff₀ (pow_pos hlog k)]
  by_cases hlarge : Y₀ ≤ Y
  · have hY2 := hY₀.trans hlarge
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlog2 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hYpos.ne']
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY2
      linarith
    calc
      _ ≤ |(∑ n ∈ Icc 1 ⌊Y⌋₊, (μ n : ℝ) / n * Real.log (Y / n)) - 1| *
          ((2 : ℝ) ^ k * Real.log Y ^ k) := by
        rw [← mul_pow]
        gcongr
      _ ≤ (2 : ℝ) ^ k * C := by
        have hmul := (le_div_iff₀ (pow_pos hlogY k)).mp (hbase Y hlarge)
        have hmul' := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
        convert hmul' using 1
        ring
      _ ≤ A := le_max_left _ _
  · have hsmall : Y ≤ Y₀ := le_of_not_ge hlarge
    have hlogbound : 0 ≤ Real.log Y₀ := Real.log_nonneg (by linarith)
    have hterm : ∀ n ∈ Icc 1 ⌊Y⌋₊, |(μ n : ℝ) / n * Real.log (Y / n)| ≤ Real.log Y₀ := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
      have hnP : (0 : ℝ) < n := by linarith
      have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff hYpos.le).mp hn₂
      have hlogdiv : 0 ≤ Real.log (Y / n) := Real.log_nonneg ((le_div_iff₀ hnP).2 (by simpa using hnY))
      have hlogdiv_le : Real.log (Y / n) ≤ Real.log Y₀ :=
        Real.log_le_log (div_pos hYpos hnP) ((div_le_self hYpos.le hnR).trans hsmall)
      rw [abs_mul, abs_div, abs_of_pos hnP, abs_of_nonneg hlogdiv]
      have habs : |(μ n : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact (mul_le_of_le_one_left hlogdiv ((div_le_iff₀ hnP).2 (by simpa using habs.trans hnR))).trans hlogdiv_le
    have hsum : |(∑ n ∈ Icc 1 ⌊Y⌋₊, (μ n : ℝ) / n * Real.log (Y / n)) - 1| ≤ M := by
      calc
        _ ≤ (∑ n ∈ Icc 1 ⌊Y⌋₊, |(μ n : ℝ) / n * Real.log (Y / n)|) + 1 := by
          exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (by simp))
        _ ≤ M := by
          dsimp only [M]
          have hfloor : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ ((⌊Y₀⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast Nat.floor_mono hsmall
          gcongr
          exact (sum_le_sum hterm).trans (by
            rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
            exact mul_le_mul_of_nonneg_right hfloor hlogbound)
    have hlogsmall := Real.log_le_log (by positivity : 0 < 2 * Y) (show 2 * Y ≤ 2 * Y₀ by linarith)
    calc
      _ ≤ M * Real.log (2 * Y₀) ^ k := by gcongr
      _ ≤ A := le_max_right _ _

/-- The modulus Euler product at exponent one is the reciprocal totient
density. Graham 1978, page 86, Lemma 2. -/
theorem graham_factored_reciprocal_hasSum {q : ℕ} (hq : q ≠ 0) :
    HasSum (fun n : Nat.factoredNumbers q.primeFactors => ((n : ℕ) : ℝ)⁻¹)
      ((q : ℝ) / q.totient) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have ht : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hs := factored_reciprocal_power_hasSum q (show (0 : ℝ) < 1 by norm_num)
  simp only [Real.rpow_neg_one] at hs
  convert hs using 1
  have htotient := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at htotient
  rw [Finset.prod_inv_distrib, htotient]
  rw [htotient] at ht
  field_simp [hqR, right_ne_zero_of_mul ht]

/-- The exponent three quarters gives an Euler product bounded by the
reciprocal square root divisor factor. Graham 1978, page 86, Lemma 2. -/
theorem graham_factored_product_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ,
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(3 / 4) : ℝ))⁻¹) ≤
        K * ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2) : ℝ)) := by
  let F (p : ℕ) := (1 - (p : ℝ) ^ (-(3 / 4) : ℝ))⁻¹
  let G (p : ℕ) := 1 + (p : ℝ) ^ (-(1 / 2) : ℝ)
  have hF : ∀ p : ℕ, 2 ≤ p → 1 ≤ F p := by
    intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hlt : (p : ℝ) ^ (-(3 / 4) : ℝ) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hpR (show (-(3 / 4) : ℝ) < 0 by norm_num)
    have hge := Real.rpow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (-(3 / 4) : ℝ)
    dsimp only [F]
    rw [one_le_inv₀ (sub_pos.mpr hlt)]
    linarith
  have hG : ∀ p, 1 ≤ G p := by intro p; exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  let T := Ico 2 16
  let K := ∏ p ∈ T, F p
  have hK : 1 ≤ K :=
    one_le_prod₀ fun p hp => hF p (mem_Ico.mp hp).1
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro q
  let S := q.primeFactors
  let H (p : ℕ) := if p < 16 then F p else 1
  have hlocal : ∀ p ∈ S, F p ≤ H p * G p := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hp16 : p < 16
    · simp only [H, ite_eq_left hp16]
      exact le_mul_of_one_le_right ((zero_le_one : (0 : ℝ) ≤ 1).trans (hF p hp2)) (hG p)
    · have hpR : (16 : ℝ) ≤ p := by exact_mod_cast (le_of_not_gt hp16)
      have hp0 : (0 : ℝ) < p := by linarith
      let u := (p : ℝ) ^ (-(1 / 2) : ℝ)
      let v := (p : ℝ) ^ (-(1 / 4) : ℝ)
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hu1 : u ≤ 1 := by
        dsimp [u]
        apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        norm_num
      have hv : v ≤ 1 / 2 := by
        have heq : (16 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 2 := by
          have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
          nth_rw 1 [h16]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by norm_num)).trans_eq heq
      have huv : (p : ℝ) ^ (-(3 / 4) : ℝ) = u * v := by
        dsimp [u, v]
        rw [← Real.rpow_add hp0]
        norm_num
      have huvle : u * v ≤ u / 2 := by nlinarith [mul_le_mul_of_nonneg_left hv hu]
      have hprod : u * v * (1 + u) ≤ u := by
        calc
          _ ≤ (u / 2) * (1 + u) := mul_le_mul_of_nonneg_right huvle (by linarith)
          _ ≤ u := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
      simp only [H, ite_eq_right hp16, one_mul, F, G, huv]
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      nlinarith
  have hs : (∏ p ∈ S, H p) ≤ K := by
    have heq : (∏ p ∈ S, H p) = ∏ p ∈ S.filter (· < 16), F p := by
      rw [prod_filter]
    rw [heq]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨hqp, hp16⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hqp).two_le, hp16⟩
    · intro p hp
      exact zero_le_one.trans (hF p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    · intro p hp _
      exact hF p (mem_Ico.mp hp).1
  calc
    (∏ p ∈ S, F p) ≤ ∏ p ∈ S, H p * G p :=
      prod_le_prod₀ (fun p hp => (zero_le_one : (0 : ℝ) ≤ 1).trans
        (hF p (Nat.prime_of_mem_primeFactors hp).two_le)) hlocal
    _ ≤ K * ∏ p ∈ S, G p := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hs
        (prod_nonneg fun p _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (hG p))

/-- A uniform bound for every term in the smooth divisor convolution,
including the missing part of its main term. Graham 1978, page 86,
proof of Lemma 2. -/
theorem graham_moebius_log_scaled_error (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ d : ℝ, 1 ≤ d →
        d⁻¹ * |(if d ≤ X then
          ∑ n ∈ Icc 1 ⌊X / d⌋₊, (μ n : ℝ) / n * Real.log ((X / d) / n)
          else 0) - 1| ≤
            (M / Real.log (2 * X) ^ k) * d ^ (-(3 / 4) : ℝ) := by
  obtain ⟨A, hA, hbase⟩ := graham_moebius_log_error_all k
  have hdecay := (isLittleO_log_rpow_rpow_atTop (s := 1 / 8) k (by norm_num)).def
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hdecay
  let X₀ := max 2 Z
  let B := max 1 (A / Real.log 2 ^ k)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let J := max ((2 : ℝ) ^ k) (Real.log (2 * X₀) ^ k)
  let M := max ((2 : ℝ) ^ k * A) (J * B)
  refine ⟨M, (mul_pos (by positivity) hA).trans_le (le_max_left _ _), ?_⟩
  intro X hX₁ d hd
  have hXP : 0 < X := by linarith
  have hdP : 0 < d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2X : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hlog_pow_le : Real.log (2 * X) ^ k ≤ J * X ^ (1 / 8 : ℝ) := by
    by_cases hX : X₀ ≤ X
    · have hX₂ : 2 ≤ X := (le_max_left 2 Z).trans hX
      have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
      have hlog_le : Real.log (2 * X) ≤ 2 * Real.log X := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXP.ne']
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX₂
        linarith
      have hh := hZ X ((le_max_right 2 Z).trans hX)
      change ‖Real.log X ^ (k : ℝ)‖ ≤ 1 * ‖X ^ (1 / 8 : ℝ)‖ at hh
      rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlogX.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXP.le _), one_mul] at hh
      calc
        _ ≤ (2 * Real.log X) ^ k := pow_le_pow_left₀ hlog2X.le hlog_le _
        _ = (2 : ℝ) ^ k * Real.log X ^ k := by rw [mul_pow]
        _ ≤ J * X ^ (1 / 8 : ℝ) := by gcongr; exact le_max_left _ _
    · have hlogmono := Real.log_le_log (show 0 < 2 * X by positivity)
        (show 2 * X ≤ 2 * X₀ by linarith)
      have hpowge : 1 ≤ X ^ (1 / 8 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      calc
        _ ≤ Real.log (2 * X₀) ^ k := pow_le_pow_left₀ hlog2X.le hlogmono _
        _ ≤ J := le_max_right _ _
        _ ≤ J * X ^ (1 / 8 : ℝ) :=
          le_mul_of_one_le_right ((pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k).trans
            (le_max_left _ _)) hpowge
  have hdweight : d⁻¹ = d ^ (-(3 / 4) : ℝ) * d ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hdP]
    norm_num [Real.rpow_neg_one]
  have hdweight_le : d⁻¹ ≤ d ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  let F (Y : ℝ) := ∑ n ∈ Icc 1 ⌊Y⌋₊, (μ n : ℝ) / n * Real.log (Y / n)
  change d⁻¹ * |(if d ≤ X then F (X / d) else 0) - 1| ≤ _
  by_cases hs : d ≤ X ^ (1 / 2 : ℝ)
  · have hroot_le : X ^ (1 / 2 : ℝ) ≤ X := by
      calc
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = X := Real.rpow_one X
    have hdx := hs.trans hroot_le
    have hY : 1 ≤ X / d := by rw [le_div_iff₀ hdP, one_mul]; exact hdx
    have hlogY : 0 < Real.log (2 * (X / d)) := Real.log_pos (by linarith)
    have hlogd := Real.log_le_log hdP hs
    rw [Real.log_rpow hXP] at hlogd
    have hlog_half : Real.log (2 * X) ≤ 2 * Real.log (2 * (X / d)) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXP.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hXP hdP).ne',
        Real.log_div hXP.ne' hdP.ne']
      linarith
    have hratio : A / Real.log (2 * (X / d)) ^ k ≤ M / Real.log (2 * X) ^ k := by
      apply (div_le_div_iff₀ (pow_pos hlogY k) (pow_pos hlog2X k)).2
      have hpows : Real.log (2 * X) ^ k ≤ (2 : ℝ) ^ k * Real.log (2 * (X / d)) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hlog2X.le hlog_half _
      calc
        _ ≤ A * ((2 : ℝ) ^ k * Real.log (2 * (X / d)) ^ k) :=
          mul_le_mul_of_nonneg_left hpows hA.le
        _ = ((2 : ℝ) ^ k * A) * Real.log (2 * (X / d)) ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlogY.le _)
    rw [ite_eq_left hdx, mul_comm (_ / _)]
    exact mul_le_mul hdweight_le ((hbase (X / d) hY).trans hratio)
      (abs_nonneg _) (Real.rpow_nonneg hdP.le _)
  · have hcut : d ^ (-(1 / 4) : ℝ) ≤ X ^ (-(1 / 8) : ℝ) := by
      have hh := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos hXP (1 / 2 : ℝ)) (le_of_not_ge hs)
        (show (-(1 / 4) : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hXP.le] at hh
      convert hh using 1
      norm_num
    have hErr : |(if d ≤ X then F (X / d) else 0) - 1| ≤ B := by
      by_cases hdX : d ≤ X
      · rw [ite_eq_left hdX]
        have hY : 1 ≤ X / d := by rw [le_div_iff₀ hdP, one_mul]; exact hdX
        have hlogY : Real.log 2 ≤ Real.log (2 * (X / d)) :=
          Real.log_le_log (by norm_num) (by linarith)
        exact (hbase (X / d) hY).trans
          ((div_le_div_of_nonneg_left hA.le (pow_pos hlog2 k) (by gcongr)).trans
            (le_max_right _ _))
      · simpa [hdX] using (show 1 ≤ B by exact le_max_left _ _)
    have hcut' : X ^ (-(1 / 8) : ℝ) * B ≤ M / Real.log (2 * X) ^ k := by
      rw [Real.rpow_neg hXP.le]
      apply (le_div_iff₀ (pow_pos hlog2X k)).2
      have hP : 0 < X ^ (1 / 8 : ℝ) := by positivity
      calc
        _ ≤ ((X ^ (1 / 8 : ℝ))⁻¹ * B) * (J * X ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
        _ = J * B := by field_simp
        _ ≤ M := le_max_right _ _
    rw [hdweight, mul_assoc, mul_comm (_ / _)]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (Real.rpow_nonneg hdP.le _)
    exact (mul_le_mul hcut hErr (abs_nonneg _) (Real.rpow_nonneg hXP.le _)).trans hcut'

/-- Graham 1978, pages 86 to 87, display 10 for natural powers of the
logarithm. The constant is independent of the modulus and the cutoff. -/
theorem graham_coprime_moebius_log_power_error_nat (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q ≠ 0 → ∀ X : ℝ, 1 ≤ X →
      |(∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime q),
          (μ n : ℝ) / n * Real.log (X / n)) - (q : ℝ) / q.totient| ≤
        C * (∑ d ∈ q.divisors, |(μ d : ℝ)| * (Real.sqrt (d : ℝ))⁻¹) /
          Real.log (2 * X) ^ k := by
  obtain ⟨M, hM, hscaled⟩ := graham_moebius_log_scaled_error k
  obtain ⟨K, hK, hprod⟩ := graham_factored_product_bound
  refine ⟨M * K, mul_pos hM hK, ?_⟩
  intro q hq X hX
  classical
  rw [coprime_moebius_log_sum_eq hq X]
  let D := Nat.factoredNumbers q.primeFactors
  let S := (Icc 1 ⌊X⌋₊).subtype (fun d => d ∈ D)
  let F (d : ℕ) := ∑ n ∈ Icc 1 ⌊X / (d : ℝ)⌋₊, (μ n : ℝ) / n * Real.log ((X / d) / n)
  let U (d : D) := ((d : ℕ) : ℝ)⁻¹ * (if ((d : ℕ) : ℝ) ≤ X then F d else 0)
  have hd₁ (d : D) : 1 ≤ (d : ℕ) := Nat.one_le_iff_ne_zero.mpr (Nat.mem_factoredNumbers.mp d.property).1
  have hX₀ : 0 ≤ X := by linarith
  have hU : HasSum U (∑ d ∈ (Icc 1 ⌊X⌋₊).filter (fun d => d ∈ D), (d : ℝ)⁻¹ * F d) := by
    have hfin : HasSum U (∑ d ∈ S, U d) := by
      apply hasSum_sum_of_ne_finset_zero
      intro d hd
      dsimp only [U]
      have hdX : ¬ ((d : ℕ) : ℝ) ≤ X := by
        intro hdX
        exact hd (mem_subtype.mpr (mem_Icc.mpr ⟨hd₁ d, Nat.le_floor hdX⟩))
      simp [hdX]
    convert hfin using 1
    rw [← sum_subtype_eq_sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hdX : ((d : ℕ) : ℝ) ≤ X := (Nat.le_floor_iff hX₀).mp (mem_Icc.mp (mem_subtype.mp hd)).2
    simp [U, hdX]
  let V (d : D) := ((d : ℕ) : ℝ)⁻¹
  let W (d : D) := ((d : ℕ) : ℝ) ^ (-(3 / 4) : ℝ)
  have hV : HasSum V ((q : ℝ) / q.totient) := graham_factored_reciprocal_hasSum hq
  have hW : HasSum W (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(3 / 4) : ℝ))⁻¹) :=
    factored_reciprocal_power_hasSum q (by norm_num)
  let E := M / Real.log (2 * X) ^ k
  have hE : 0 ≤ E := by
    have hlog : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
    dsimp [E]
    positivity
  have hpoint (d : D) : ‖U d - V d‖ ≤ E * W d := by
    have hdR : (1 : ℝ) ≤ (d : ℕ) := by exact_mod_cast hd₁ d
    have hdP : (0 : ℝ) < (d : ℕ) := by linarith
    dsimp only [U, V, E, W]
    rw [← mul_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdP.le)]
    exact hscaled X hX (d : ℕ) hdR
  have hdiff := hU.sub hV
  have hbound :
      ‖(∑ d ∈ (Icc 1 ⌊X⌋₊).filter (fun d => d ∈ D), (d : ℝ)⁻¹ * F d) - (q : ℝ) / q.totient‖ ≤
        E * ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(3 / 4) : ℝ))⁻¹ := by
    rw [← hdiff.tsum_eq, ← (hW.mul_left E).tsum_eq]
    exact (norm_tsum_le_tsum_norm hdiff.summable.norm).trans
      (Summable.tsum_le_tsum hpoint hdiff.summable.norm (hW.mul_left E).summable)
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  rw [squarefree_divisor_reciprocal_root_sum hq]
  simp_rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)]
  calc
    _ ≤ E * (K * ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2) : ℝ))) :=
      mul_le_mul_of_nonneg_left (hprod q) hE
    _ = _ := by dsimp [E]; ring

/-- Graham 1978, pages 86 to 87, display 10. This is the logarithmic
coprime Möbius sum for any positive real error exponent. -/
theorem graham_coprime_moebius_log_power_error (a : ℝ) (_ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q ≠ 0 → ∀ X : ℝ, 1 ≤ X →
      |(∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime q),
          (μ n : ℝ) / n * Real.log (X / n)) - (q : ℝ) / q.totient| ≤
        C * (∑ d ∈ q.divisors, (Real.sqrt (d : ℝ))⁻¹) /
          Real.log (2 * X) ^ a := by
  let k := ⌈a⌉₊
  have hk : a ≤ (k : ℝ) := Nat.le_ceil _
  obtain ⟨C, hC, hmain⟩ := graham_coprime_moebius_log_power_error_nat k
  let B := Real.log 2 ^ (a - (k : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := Real.rpow_pos_of_pos hlog2 _
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro q hq X hX
  let L := Real.log (2 * X)
  let S := ∑ d ∈ q.divisors, |(μ d : ℝ)| * (Real.sqrt (d : ℝ))⁻¹
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2 * X by linarith)
  have hL : 0 < L := hlog2.trans_le hlog
  have hS : 0 ≤ S := sum_nonneg fun d _ => mul_nonneg (abs_nonneg _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcompare : L ^ (a - (k : ℝ)) ≤ B :=
    Real.rpow_le_rpow_of_nonpos hlog2 hlog (sub_nonpos.mpr hk)
  have hSle : S ≤ ∑ d ∈ q.divisors, (Real.sqrt (d : ℝ))⁻¹ := by
    apply sum_le_sum
    intro d _
    have hμ : |(μ d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) hμ
  refine (hmain q hq X hX).trans ?_
  have hLpow := Real.rpow_pos_of_pos hL a
  apply (le_div_iff₀ hLpow).2
  calc
    (C * S / L ^ k) * L ^ a = L ^ (a - (k : ℝ)) * (C * S) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hL.le]
      rw [mul_assoc, ← Real.rpow_add hL, neg_add_eq_sub, mul_comm]
    _ ≤ B * (C * S) := mul_le_mul_of_nonneg_right hcompare (mul_nonneg hC.le hS)
    _ = (B * C) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSle (mul_nonneg hB.le hC.le)

end LeanLab.LPZ2007.SplitDensity837
