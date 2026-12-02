/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Consequences of the checked Rosser comparison for the existing leaves.
-/
import LeanLab.AlmostPrimeSums.RosserComparison759
import LeanLab.AlmostPrimeSums.RosserDefect
import LeanLab.AlmostPrimeSums.Decomp535a
import LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Finset Real BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a

/-- The unsigned upper first failure tail has the exact coefficient
of Iwaniec p. 172 Theorem 1. The signs follow from the finite
Buchstab expansion on BJS pp. 10 to 11 equations 28 and 34. -/
theorem rosser_upper_tail_le_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D true e = 0 ∧ rosserWeight D true (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) - 1 + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_upper K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hDz hP hden
  have hm := hmain s z D hz hzD hDz hP hden
  have he := Decomp1527bFeed1122JR.rosser_mainSum_eq_tail s D true
  simp only [ite_true, neg_mul] at he
  nlinarith only [hm, he]

/-- The unsigned lower first failure tail has the exact coefficient
of Iwaniec p. 172 Theorem 1. The signs follow from the finite
Buchstab expansion on BJS pp. 10 to 11 equations 28 and 34. -/
theorem rosser_lower_tail_le_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D false e = 0 ∧ rosserWeight D false (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (1 - fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_lower K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hDz hP hden
  have hm := hmain s z D hz hzD hDz hP hden
  have he := Decomp1527bFeed1122JR.rosser_mainSum_eq_tail s D false
  simp only [Bool.false_eq_true, ite_false, one_mul] at he
  nlinarith only [hm, he]

/-- The full Selberg defect moment for either Rosser weight decays
exponentially at large sifting ratios. Iwaniec pp. 171 to 172 Theorem 1
and pp. 197 to 202 give the model and error. The normalized finite
defect is Heath Brown p. 35. -/
theorem rosser_defect_moment_exp_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∀ b : Bool, (∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n * rosserDefect D b n) ≤
        C * exp (-(log D / log z)) := by
  obtain ⟨C, hC, hglobal⟩ := allStopping535_global_comparison759 K hK
  obtain ⟨M, hM, _, hmodel⟩ := jrComparison_coefficient759
  refine ⟨3 * (M + C), by linarith, ?_⟩
  intro s z D hz hzD hP hd b
  let u := log D / log z
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  let A := ∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n * rosserDefect D b n
  have hz0 : 0 < z := by linarith
  have hD1024 : 1024 ≤ D :=
    (show (1024 : ℝ) ≤ z ^ (10 : ℕ) by
      simpa only [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hz 10).trans hzD
  have hD : 1 < D := by linarith
  have hL0 : 1 ≤ log D := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans (by linarith))
  have hlz : 0 < log z := log_pos (by linarith)
  have hu : 10 ≤ u := by
    apply (le_div_iff₀ hlz).mpr
    have h := log_le_log (pow_pos hz0 10) hzD
    simpa only [log_pow, Nat.cast_ofNat] using h
  have huv : 0 ≤ log D ^ (-(1 / 3 : ℝ)) := rpow_nonneg (log_pos hD).le _
  have hE : C * log D ^ (-(1 / 3 : ℝ)) ≤ C := by
    apply mul_le_of_le_one_right hC.le
    exact rpow_le_one_of_one_le_of_nonpos hL0 (by norm_num)
  have hW : jrWeight759 b u = 3 * exp (-u) / u := by
    cases b
    · simp only [jrWeight759, Bool.false_eq_true, ite_false, lowerLogWeight759,
        ite_eq_right (show ¬u ≤ 3 by linarith)]
    · simp only [jrWeight759, ite_true, upperLogWeight759, max_eq_left (show 3 ≤ u by linarith)]
  have hW0 : 0 ≤ jrWeight759 b u := by rw [hW]; positivity
  have hWle : jrWeight759 b u ≤ 3 * exp (-u) := by
    rw [hW]
    exact div_le_self (by positivity) (by linarith)
  have hR := (hmodel b u 0 (by linarith) (fun _ => by linarith) le_rfl).1
  have hc := hglobal s b D z hz hD (fun _ => by linarith) (fun _ => by linarith) hd
  have hFilter := Finset.filter_eq_self.mpr hP
  have hSum := RosserRecursion759.subsetMain535_eq_stopping s D z b
  simp only [hFilter, RosserRecursion759.subsetMain535_eq_mainSum,
    RosserRecursion759.prefixVolume535] at hSum hc
  have he := rosser_mainSum_eq_defect s D b
  have hId : RosserRecursion759.allStopping535 s b D z = V * A := by
    cases b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at hSum he <;>
      dsimp only [A, V] <;>
      linarith only [he, hSum]
  rw [hId] at hc
  have hV : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr (s.nu_lt_one_of_prime p
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hb := (mul_le_mul_iff_right₀ hV).mp hc
  refine hb.trans ?_
  have hcoeff := mul_le_mul_of_nonneg_right hE hW0
  have hmul := mul_le_mul_of_nonneg_left hWle (by linarith : 0 ≤ M + C)
  change jrResidual759 b u + C * log D ^ (-(1 / 3 : ℝ)) * jrWeight759 b u ≤
    (3 * (M + C)) * exp (-u)
  linarith only [hR, hcoeff, hmul]

/-- Every subsum inherits the full exponential moment bound. This
uses the sign of the actual Rosser divisor defect. Derived from
Heath Brown pp. 31 to 35 and Iwaniec pp. 171 to 172 Theorem 1. -/
theorem rosser_defect_subsum_exp_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∀ (b : Bool) (Q : Finset ℕ), Q ⊆ s.prodPrimes.divisors →
      (∑ n ∈ Q, s.selbergTerms n * rosserDefect D b n) ≤
        C * exp (-(log D / log z)) := by
  obtain ⟨C, hC, hfull⟩ := rosser_defect_moment_exp_of_comparison759 K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hP hd b Q hQ
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hQ ?_) (hfull s z D hz hzD hP hd b)
  intro n hn _
  exact mul_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hn)).le (rosserDefect_nonneg D b n)

/-- The dimension one fundamental lemma with the original upper and
lower Rosser weights. The full defect moment gives the common
exponential error. Iwaniec Kowalski Lemma 6.3 and Theorem 6.9 and
Iwaniec pp. 171 to 172 Theorem 1. -/
theorem fundamental_lemma_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∃ lp lm : ℕ → ℝ,
        (∀ d, |lp d| ≤ 1 ∧ |lm d| ≤ 1) ∧ lp 1 = 1 ∧ lm 1 = 1 ∧
        (∀ d, lp d ≠ 0 → d ∣ s.prodPrimes ∧ (d : ℝ) < D) ∧
        (∀ d, lm d ≠ 0 → d ∣ s.prodPrimes ∧ (d : ℝ) < D) ∧
        IsUpperMoebius lp ∧
        (∀ n : ℕ, n ∣ s.prodPrimes → ∑ d ∈ n.divisors, lm d ≤ if n = 1 then 1 else 0) ∧
        |s.mainSum lp - ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
          C * exp (-(log D / log z)) * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) ∧
        |s.mainSum lm - ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
          C * exp (-(log D / log z)) * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  obtain ⟨C, hC, hmoment⟩ := rosser_defect_moment_exp_of_comparison759 K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hD hP hden
  have hzD : z ≤ D := calc
    z = z ^ 1 := (pow_one z).symm
    _ ≤ z ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ D := hD
  have hD1 : 1 < D := by linarith
  obtain ⟨lp, lm, hb, hp1, hm1, hsp, hsm, hu, hl, hmp, hmm⟩ :=
    rosser_fundamental_weights s z D hzD hD1 hP
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have herror (b : Bool) :
      |s.mainSum (rosserWeight D b) - V| ≤ C * exp (-(log D / log z)) * V := by
    rw [rosser_mainSum_error_eq]
    exact (mul_le_mul_of_nonneg_left (hmoment s z D hz hD hP hden b) hV).trans_eq (mul_comm ..)
  exact ⟨lp, lm, hb, hp1, hm1, hsp, hsm, hu, hl,
    by simpa only [hmp] using herror true, by simpa only [hmm] using herror false⟩

/-- The integral range of the existing upper defect estimate follows
from the exact upper main sum. Nathanson pp. 266 to 267 Theorem 9.8. -/
theorem jr_upper_integral_ratio326_of_comparison759 (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ),
      2 ≤ z → max 8 (exp (K + 2)) < z → z ≤ D → D ≤ z ^ 5 →
      3 < log D / log z →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n * rosserDefect D true n) ≤
        2 * exp eulerMascheroniConstant / (log D / log z) *
          (1 + ∫ t in (2 : ℝ)..(log D / log z - 1), log (t - 1) / t) - 1 +
          C * log D ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_upper K hK.le
  refine ⟨C, hC, ?_⟩
  intro s z D hz _hzlarge hzD hDz hratio hP hd
  have hsum := hmain s z D hz hzD hDz hP hd
  have h := (rosser_upper_mainSum_iff_defect s D _).mp hsum
  rw [Fsieve, ite_eq_right (not_le.mpr hratio)] at h
  linarith only [h]

private theorem stopping535_copy_eq759 (s : BoundingSieve) (k : ℕ) (D z : ℝ) :
    RosserRecursion759.stopping535 s k D z = stopping535 s k D z := by
  induction k generalizing D z with
  | zero => simp only [RosserRecursion759.stopping535, stopping535]
  | succ k ih =>
    simp only [RosserRecursion759.stopping535, stopping535]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ih]

private theorem allStopping535_copy_eq759 (s : BoundingSieve) (b : Bool) (D z : ℝ) :
    RosserRecursion759.allStopping535 s b D z = allStopping535 s b D z := by
  unfold RosserRecursion759.allStopping535 allStopping535
  apply Finset.sum_congr rfl
  intro k hk
  rw [stopping535_copy_eq759]

/-- The existing higher odd estimate on the first upper range
follows from the actual cube endpoint. The transport retains the
finite density factor. Nathanson p. 256 Theorem 9.6 and BJS p. 12
equation 39. -/
theorem jr_upper_small_ratio326_of_comparison759 (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ),
      2 ≤ z → max 8 (exp (K + 2)) < z → z ≤ D → D ≤ z ^ 5 →
      log D / log z ≤ 3 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∑ n ∈ s.prodPrimes.divisors, s.selbergTerms n * rosserDefect D true n) -
          rosserFirstBoundary s (exp (log D / 3)) /
            (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) ≤
        (2 * exp eulerMascheroniConstant - 3) / (log D / log z) +
          C * log D ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hglobal⟩ := allStopping535_global_comparison759 K hK.le
  let A := 2 * exp eulerMascheroniConstant - 3
  have hA : 0 ≤ A := by
    dsimp [A]
    linarith [sieve_exp_gamma_bounds.1]
  refine ⟨3 * A * K + 3 * C + 9 * K * C, by positivity, ?_⟩
  intro s z D hz hzlarge hzD _hDz hu hP hd
  have hD8 : 8 ≤ D := (le_max_left (8 : ℝ) _).trans (hzlarge.le.trans hzD)
  have hD0 : 0 < D := by linarith
  let w := exp (log D / 3)
  have hwD : w ^ 3 = D := rosser_first_threshold_cube D hD0
  have hw : 2 ≤ w := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (exp_pos _).le
    rw [hwD]
    simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using hD8
  have hL : 0 < log D := log_pos (by linarith)
  have hratio : log D / log w = 3 := by
    dsimp [w]
    rw [log_exp]
    field_simp [hL.ne']
  have h := hglobal s true D w hw (by linarith) (fun _ => by rw [hratio]; norm_num)
    (by simp) hd
  rw [hratio] at h
  have hR : jrResidual759 true 3 = A / 3 := by
    change LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F 3 - 1 = _
    rw [LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F_eq_of_le_three le_rfl]
    dsimp [A]
    ring
  have hW : jrWeight759 true 3 ≤ 1 := by
    change 3 * exp (-max (3 : ℝ) 3) / 3 ≤ 1
    rw [max_self, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact exp_le_one_iff.mpr (by norm_num)
  rw [hR] at h
  rw [allStopping535_copy_eq759] at h
  change allStopping535 s true D w ≤ prefixVolume535 s w * _ at h
  rw [allStopping535_upper_eq_first_add, stopping535_eq_zero_of_level s 0 D w hw
    (by simpa only [zero_add] using hwD.le), zero_add] at h
  have hV : 0 ≤ prefixVolume535 s w := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le
  have hE : 0 ≤ C * log D ^ (-(1 / 3 : ℝ)) := mul_nonneg hC.le (rpow_nonneg hL.le _)
  have hend : higherOdd535 s D w ≤ prefixVolume535 s w * (A / 3 + C * log D ^ (-(1 / 3 : ℝ))) :=
    h.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_of_le_one_right hE hW) (A / 3)) hV)
  exact upper_small_ratio_of_endpoint535 s K C D z hK.le hC.le hD8 hz hzD hu hP hd hend

end LeanLab.AlmostPrimeSums.Decomp1527b
