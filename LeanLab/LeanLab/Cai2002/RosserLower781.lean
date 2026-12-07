/-
Cai 2002 pages 598 and 601. An alternative lower sieve route using
the uniform two cutoff density condition and the global Rosser comparison.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp306b
import LeanLab.Cai2002.Split306Theorem6
import LeanLab.AlmostPrimeSums.Decomp1527b

open Finset Real
open LeanLab.AlmostPrimeSums
open LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserDelay759
noncomputable section
namespace LeanLab.Cai2002

/-- The normalized Jurkat Richert profiles and the Cai profiles agree on
the positive line. Both satisfy BJS page 5 equation 8 and Cai page 598
Lemma 1. -/
theorem cai_jr_profiles781 (s : ℝ) (hs : 0 < s) :
    jr1965F s = sieveUpper306 s ∧ jr1965f s = sieveLower306 s := by
  have hjr : LeanLab.ChenExplicit.IsLinearSieveFns jr1965F jr1965f :=
    ⟨fun _ _ ht => ⟨jr1965F_initial ht, jr1965f_initial ht⟩,
      continuousOn_jr1965F, continuousOn_jr1965f,
      fun _ ht => ⟨hasDerivAt_mul_jr1965F ht, hasDerivAt_mul_jr1965f ht⟩⟩
  exact leaf306_unique8 _ _ _ _ hjr sieveFns306 s hs

/-- The lower finite sieve with the Cai profile at all ratios at least two.
Cai page 598 Lemma 1 and page 601 before equation 4.4. The one third error
comes from the global comparison for Iwaniec pages 171 to 172. -/
theorem cai_jr_lower_global781 (K : ℝ) (hK : 0 ≤ K) :
    ∃ E : ℝ, 0 < E ∧ ∀ (A : BoundingSieve) (z D : ℝ),
      2 ≤ z → z ^ 2 ≤ D → (∀ p ∈ A.prodPrimes.primeFactors, (p : ℝ) < z) →
      LinearDensity A K → 0 ≤ A.totalMass →
      A.totalMass * ((∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p)) *
        (sieveLower306 (log D / log z) - E * log D ^ (-(1 / 3 : ℝ)))) -
        ∑ d ∈ A.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |A.rem d|
          ≤ A.siftedSum := by
  obtain ⟨E, hE, hcompare⟩ := allStopping535_global_comparison759 K hK
  refine ⟨3 * E, by positivity, ?_⟩
  intro A z D hz hzD hP hden hX
  let u := log D / log z
  let V := ∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p)
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by nlinarith
  have hzD' : z ≤ D := (show z ≤ z ^ 2 by nlinarith).trans hzD
  have hu : 2 ≤ u := by
    apply (le_div_iff₀ (log_pos (by linarith))).mpr
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (pow_pos hz0 2) hzD
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (A.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hfilter := Finset.filter_eq_self.mpr hP
  have hstop := RosserRecursion759.subsetMain535_eq_stopping A D z false
  simp only [hfilter, RosserRecursion759.subsetMain535_eq_mainSum,
    RosserRecursion759.prefixVolume535, Bool.false_eq_true, ite_false] at hstop
  have hb := hcompare A false D z hz hD (by simp) (fun _ => hu) hden
  simp only [RosserRecursion759.prefixVolume535, hfilter, jrResidual759,
    Bool.false_eq_true, ite_false] at hb
  change RosserRecursion759.allStopping535 A false D z ≤ V *
    (1 - jr1965f u + E * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 false u) at hb
  rw [(cai_jr_profiles781 u (by linarith)).2] at hb
  have hw : jrWeight759 false u ≤ 3 := by
    have hexp : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    change (if u ≤ 3 then exp (-u) else 3 * exp (-u) / u) ≤ 3
    split
    · linarith
    · apply (div_le_iff₀ (show 0 < u by linarith)).mpr
      linarith
  have he := mul_le_mul_of_nonneg_left hw
    (mul_nonneg hE.le (rpow_nonneg (log_pos hD).le (-(1 / 3 : ℝ))))
  have hmain : V * (sieveLower306 u - (3 * E) * log D ^ (-(1 / 3 : ℝ))) ≤
      A.mainSum (rosserWeight D false) := by
    rw [hstop]
    change _ ≤ V + -RosserRecursion759.allStopping535 A false D z
    linarith only [hb, mul_le_mul_of_nonneg_left he hV]
  have hm := mul_le_mul_of_nonneg_left hmain hX
  have hs := siftedSum_ge_of_lower A _ (rosser_lower_le D)
  have hr := errSum_rosser_le A z D hzD' hD hP false
  linarith only [hm, hs, hr]

end LeanLab.Cai2002
