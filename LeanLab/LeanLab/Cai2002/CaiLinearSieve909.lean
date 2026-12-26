import LeanLab.Cai2002.CaiA2Product909
import LeanLab.AlmostPrimeSums.Decomp1527b

/-!
Cai 2002 page 598 Lemma 1 for weighted finite sieves with positive
local densities. The normalized Rosser profiles are the solutions
of the delay equations in the paper.
AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real
open LeanLab.AlmostPrimeSums LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserDelay759

noncomputable section
namespace LeanLab.Cai2002

/-- Cai 2002 page 598, Lemma 1. The upper half of A2 on the additive
scale suffices for both signed errors of order log to the minus one third
in a finite bounding sieve with fixed prime densities. -/
theorem cai_linear_sieve_of_additive_density_909 (g : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ p : ℕ, 2 ≤ p → 0 ≤ g p ∧ g p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : BoundingSieve),
      (∀ p ∈ A.prodPrimes.primeFactors, g p = A.nu p) →
      (∀ w z : ℝ, 2 ≤ w → w < z →
        ∑ p ∈ A.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
          g p ≤ log (log z / log w) + K / log w) →
      ∀ z D : ℝ, 2 ≤ z → z ≤ D →
      (∀ p ∈ A.prodPrimes.primeFactors, (p : ℝ) < z) → 0 ≤ A.totalMass →
      let V := ∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p)
      let R := ∑ d ∈ A.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |A.rem d|
      let s := log D / log z
      (A.siftedSum ≤ A.totalMass * (V * (jr1965F s + C * log D ^ (-(1 / 3 : ℝ)))) + R) ∧
      (A.totalMass * (V * (jr1965f s - C * log D ^ (-(1 / 3 : ℝ)))) - R ≤ A.siftedSum) := by
  obtain ⟨E, hE, hprod⟩ := cai_a2_product_condition_909 g K hK hg
  obtain ⟨C, hC, hc⟩ := allStopping535_global_comparison759 E hE
  refine ⟨3 * C, by positivity, ?_⟩
  intro A heq hA z D hz hzD hcut hX
  let V := ∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p)
  let R := ∑ d ∈ A.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |A.rem d|
  let s := log D / log z
  let e := log D ^ (-(1 / 3 : ℝ))
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by linarith
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs : 1 ≤ s := (one_le_div hlogz).2 (log_le_log hz0 hzD)
  have he0 : 0 ≤ e := rpow_nonneg (log_pos hD).le _
  have hV : 0 ≤ V := prod_nonneg fun p hp =>
    (sub_pos.mpr (A.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hden : LinearDensity A E := by
    intro w b hw hwb
    have hgprod := hprod A.prodPrimes.primeFactors
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) hA w b hw hwb
    refine (le_of_eq ?_).trans hgprod
    apply prod_congr rfl
    intro p hp
    rw [heq p (mem_filter.mp hp).1]
  have hweight (b : Bool) : jrWeight759 b s ≤ 3 := by
    cases b
    case false =>
      change (if s ≤ 3 then exp (-s) else 3 * exp (-s) / s) ≤ 3
      split_ifs
      · exact (exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
      · calc
          _ ≤ 3 * exp (-s) := div_le_self (by positivity) hs
          _ ≤ 3 := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (exp_le_one_iff.mpr (show -s ≤ 0 by linarith)) (by norm_num : (0 : ℝ) ≤ 3)
    case true =>
      change 3 * exp (-max s 3) / s ≤ 3
      calc
        _ ≤ 3 * exp (-max s 3) := div_le_self (by positivity) hs
        _ ≤ 3 := by
          have hm : 3 ≤ max s 3 := le_max_right _ _
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (exp_le_one_iff.mpr (show -max s 3 ≤ 0 by linarith)) (by norm_num : (0 : ℝ) ≤ 3)
  have hfilter := filter_eq_self.mpr hcut
  have hstop (b : Bool) (hlower : b = false → 2 ≤ s) :
      RosserRecursion759.allStopping535 A b D z ≤ V * (jrResidual759 b s + (3 * C) * e) := by
    have h := hc A b D z hz hD (fun _ => hs) hlower hden
    simp only [RosserRecursion759.prefixVolume535, hfilter] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hV)
    calc
      _ ≤ (C * e) * 3 := mul_le_mul_of_nonneg_left (hweight b) (mul_nonneg hC.le he0)
      _ = _ := by ring
  change (A.siftedSum ≤ A.totalMass * (V * (jr1965F s + (3 * C) * e)) + R) ∧
    (A.totalMass * (V * (jr1965f s - (3 * C) * e)) - R ≤ A.siftedSum)
  constructor
  · have hrec := RosserRecursion759.subsetMain535_eq_stopping A D z true
    simp only [hfilter, RosserRecursion759.subsetMain535_eq_mainSum,
      RosserRecursion759.prefixVolume535, ite_true] at hrec
    have hsieve := A.siftedSum_le_mainSum_errSum_of_upperMoebius _
      (rosser_upper_isUpperMoebius D)
    have herr := errSum_rosser_le A z D hzD hD hcut true
    have hmain : A.mainSum (rosserWeight D true) ≤ V * (jr1965F s + (3 * C) * e) := by
      have h := hstop true (by simp)
      simp only [jrResidual759, ite_true] at h
      rw [hrec]
      change V + RosserRecursion759.allStopping535 A true D z ≤ _
      linarith only [h]
    linarith only [hsieve, herr, mul_le_mul_of_nonneg_left hmain hX]
  · by_cases hDsq : z ^ 2 ≤ D
    · have hs2 : 2 ≤ s := by
        apply (le_div_iff₀ hlogz).2
        simpa only [log_pow, Nat.cast_ofNat] using log_le_log (pow_pos hz0 2) hDsq
      have hrec := RosserRecursion759.subsetMain535_eq_stopping A D z false
      simp only [hfilter, RosserRecursion759.subsetMain535_eq_mainSum,
        RosserRecursion759.prefixVolume535, Bool.false_eq_true, ite_false] at hrec
      have hsieve := siftedSum_ge_of_lower A _ (rosser_lower_le D)
      have herr := errSum_rosser_le A z D hzD hD hcut false
      have hmain : V * (jr1965f s - (3 * C) * e) ≤ A.mainSum (rosserWeight D false) := by
        have h := hstop false (fun _ => hs2)
        simp only [jrResidual759, Bool.false_eq_true, ite_false] at h
        rw [hrec]
        change _ ≤ V + -RosserRecursion759.allStopping535 A false D z
        linarith only [h]
      linarith only [hsieve, herr, mul_le_mul_of_nonneg_left hmain hX]
    · have hs2 : s ≤ 2 := by
        apply (div_le_iff₀ hlogz).2
        simpa only [log_pow, Nat.cast_ofNat] using
          log_le_log (by linarith : 0 < D) (le_of_not_ge hDsq)
      have hterm : A.totalMass * (V * (jr1965f s - (3 * C) * e)) ≤ 0 := by
        rw [jr1965f_initial hs2, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos hX
          (mul_nonpos_of_nonneg_of_nonpos hV (neg_nonpos.mpr (by positivity)))
      have hR : 0 ≤ R := sum_nonneg (fun _ _ => abs_nonneg _)
      have hS : 0 ≤ A.siftedSum := by
        unfold BoundingSieve.siftedSum
        apply sum_nonneg
        intro d _
        split_ifs
        · exact A.weights_nonneg d
        · exact le_rfl
      linarith only [hterm, hR, hS]

end LeanLab.Cai2002
