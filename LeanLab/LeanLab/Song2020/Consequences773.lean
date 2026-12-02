/-
AI wrote the Lean code. CODEX task773.
Source: https://arxiv.org/pdf/2012.06322v1, pages 2, 3 and 9.
The exact window deduction uses the new transfer. The two counts are audited
using the same orthogonality identity.
Binary Goldbach is open.
-/
import LeanLab.Song2020.False1122F1601
import LeanLab.Song2020.DecompF2863
import LeanLab.Song2020.Palomar1122Song

namespace LeanLab.Song2020.Consequences773

open LeanLab.Song2020 LeanLab.Song2020.State1562
open scoped Classical

noncomputable section

/-- Page 9. The duplicate universal D leaf has the same false type as F1601. -/
theorem leaf_final_transfer_F2863_type_false :
    ¬ (type_of% @DecompF2863.leaf_final_transfer_F2863) :=
  False1122F1601.leaf_final_transfer_F1601_type_false

/-- Pages 2 and 9. The exact window Theorem 1 is CONDITIONAL ON the cited Lemma 3. -/
theorem songTheorem1_of_lemma3_773 (H3 : Lemma3 (7 / 8)) : SongTheorem1 :=
  Palomar1122Song.songTheorem1_of_lemma3_logTransfer H3
    (Decomp139b.logarithmic_transfer139 song_lemma4)

/-- Page 3, Lemma 3. Orthogonality identifies the cubic g integral with the count
of ordered triples of ordinary primes in the strict window. -/
theorem gCube_eq_count773 (n : ℕ) (y : ℝ) :
    gCube n y = ∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
      if p + q + r = n then (1 : ℂ) else 0 := by
  simpa [gCube, gS] using ternary_nat139 (windowPrimes n y) (fun _ => (1 : ℂ)) n

/-- Page 9, first display. For gamma strictly between zero and one every contributing
triple has product weight above one. If the strict window contains a representation,
the unweighted count is strictly below the real part of the cubic f integral. -/
theorem unweighted_lt_weighted773 (γ : ℝ) (n : ℕ) (y : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    let s := (windowPrimes n y).filter (fun p => IsPSPrime γ p)
    (∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, p + q + r = n) →
      (∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, if p + q + r = n then (1 : ℝ) else 0) < (RS γ n y).re := by
  intro s h
  obtain ⟨p, hp, q, hq, r, hr, he⟩ := h
  have hweight (x : ℕ) (hx : x ∈ s) : 1 < psWeight γ x := by
    have hprime : x.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hprime.one_lt.le
    calc
      _ < 1 / γ := (one_lt_div hγ).mpr hγ1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
  have hprod (p q r : ℕ) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) :
      1 < psWeight γ p * psWeight γ q * psWeight γ r := by
    have hp1 := hweight p hp
    have hq1 := hweight q hq
    have hr1 := hweight r hr
    calc
      _ < psWeight γ p := hp1
      _ ≤ psWeight γ p * psWeight γ q := le_mul_of_one_le_right (by linarith) hq1.le
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hr1.le
  have hre (p q r : ℕ) :
      (if p + q + r = n then (psWeight γ p : ℂ) * (psWeight γ q : ℂ) * (psWeight γ r : ℂ)
        else 0).re = if p + q + r = n then psWeight γ p * psWeight γ q * psWeight γ r else 0 := by
    split_ifs <;> simp [← Complex.ofReal_mul]
  have hle (p q r : ℕ) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) :
      (if p + q + r = n then (1 : ℝ) else 0) ≤
        (if p + q + r = n then psWeight γ p * psWeight γ q * psWeight γ r else 0) := by
    split_ifs
    · exact (hprod p q r hp hq hr).le
    · exact le_rfl
  rw [RS_eq_sum139]
  simp only [Complex.re_sum, hre]
  refine Finset.sum_lt_sum (fun p hp => Finset.sum_le_sum fun q hq =>
    Finset.sum_le_sum fun r hr => hle p q r hp hq hr) ⟨p, hp, ?_⟩
  refine Finset.sum_lt_sum (fun q hq => Finset.sum_le_sum fun r hr => hle p q r hp hq hr) ⟨q, hq, ?_⟩
  refine Finset.sum_lt_sum (fun r hr => hle p q r hp hq hr) ⟨r, hr, ?_⟩
  simpa only [he, ↓reduceIte] using hprod p q r hp hq hr

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
/-- Page 9, first display. An explicit witness in the strict Song window where
the unweighted count is below the weighted integral. -/
theorem weighted_count_mismatch_witness773 :
    (44 : ℝ) / 45 < 511 / 512 ∧ (511 : ℝ) / 512 < 1 ∧ Odd (24573 : ℕ) ∧
    (24573 : ℝ) ^ songExponent (511 / 512) < 8191 ∧ (8191 : ℝ) ≤ 24573 / 3 ∧
    let s := (windowPrimes 24573 8191).filter (fun p => IsPSPrime (511 / 512) p)
    (∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, if p + q + r = 24573 then (1 : ℝ) else 0) <
      (RS (511 / 512) 24573 8191).re := by
  have hθ : songExponent (511 / 512) ≤ (8 : ℝ) / 9 := by unfold songExponent; norm_num
  have hroot : (3 : ℝ) < (24573 : ℝ) ^ ((1 : ℝ) / 9) := by
    calc
      _ = ((3 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      _ < _ := Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hprod : (24573 : ℝ) ^ ((8 : ℝ) / 9) * (24573 : ℝ) ^ ((1 : ℝ) / 9) = 24573 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 24573)]
    norm_num
  have hsmall : (24573 : ℝ) ^ ((8 : ℝ) / 9) < 8191 := by
    linarith [mul_lt_mul_of_pos_left hroot (by positivity : 0 < (24573 : ℝ) ^ ((8 : ℝ) / 9))]
  have hv : (24573 : ℝ) ^ songExponent (511 / 512) < 8191 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ).trans_lt hsmall
  refine ⟨by norm_num, by norm_num, ⟨12286, by norm_num⟩, hv, by norm_num, ?_⟩
  have hp : Nat.Prime 8191 := by norm_num1
  have hps : IsPSPrime (511 / 512) 8191 := by
    apply (Characteristic139.isPSPrime_iff_witness_interval139 _ (by norm_num) _ hp).mpr
    refine ⟨8049, ?_, ?_⟩
    · norm_num only [Nat.cast_ofNat]
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (512 : ℕ) ≠ 0)).mp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8191),
        show (511 : ℝ) / 512 * (512 : ℕ) = 511 by norm_num]
      rw [show (511 : ℝ) = ((511 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (show (8191 : ℕ) ^ 511 ≤ 8049 ^ 512 by decide)
    · norm_num only [Nat.cast_ofNat, show (8191 : ℝ) + 1 = 8192 by norm_num]
      apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (512 : ℕ) ≠ 0)).mp
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8192),
        show (511 : ℝ) / 512 * (512 : ℕ) = 511 by norm_num]
      rw [show (511 : ℝ) = ((511 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (show (8049 : ℕ) ^ 512 < 8192 ^ 511 by decide)
  have hm : 8191 ∈ (windowPrimes 24573 8191).filter (fun p => IsPSPrime (511 / 512) p) := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, hps⟩
    rw [windowPrimes, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp, ?_⟩
    · have hceil : (8191 : ℝ) ≤ (Nat.ceil ((24573 : ℝ) / 3 + 8191) : ℝ) :=
        (by norm_num : (8191 : ℝ) ≤ (24573 : ℝ) / 3 + 8191).trans (Nat.le_ceil _)
      exact Nat.lt_succ_of_le (by exact_mod_cast hceil)
    · norm_num
  exact unweighted_lt_weighted773 _ _ _ (by norm_num) (by norm_num)
    ⟨8191, hm, 8191, hm, 8191, hm, by decide⟩

/-- Page 2, display 2. The two full window main term coefficients three and
one half differ by more than any fourth logarithm error on arbitrarily large
odd arguments. Compare Balog and Friedlander 1992, pages 45 and 47. -/
theorem display2_gap773 (C : ℝ) (N₀ : ℕ) :
    ∃ n : ℕ, Odd n ∧ N₀ ≤ n ∧
      C * ((n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 4) <
        |singular3 n * (3 * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3) -
          singular3 n * ((1 / 2) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3)| := by
  obtain ⟨c, hc, hsing⟩ := singular_lower
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (C / (5 * c / 2)))
  let n := 2 * max 2 (max N₀ N) + 1
  have hn : max 2 (max N₀ N) ≤ n := by dsimp [n]; omega
  have hn₂ : 2 ≤ n := by omega
  have hn₀ : N₀ ≤ n := by omega
  have hodd : Odd n := ⟨max 2 (max N₀ N), rfl⟩
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : c ≤ singular3 n := hsing n hodd
  have hs₀ : 0 < singular3 n := hc.trans_le hs
  have hlt : C < (5 / 2) * singular3 n * Real.log (n : ℝ) := by
    have hC := (div_lt_iff₀ (show 0 < 5 * c / 2 by positivity)).mp (hN n (by omega))
    nlinarith only [hC, mul_le_mul_of_nonneg_right hs hl.le]
  refine ⟨n, hodd, hn₀, ?_⟩
  have he : singular3 n * (3 * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3) -
      singular3 n * ((1 / 2) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3) =
      ((5 / 2) * singular3 n * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 4) := by
    field_simp
    ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [he, abs_of_nonneg (by positivity)]
  exact mul_lt_mul_of_pos_right hlt (by positivity)

/-- Pages 5 and 8, scalar audit. At the lower window exponent the balanced S2
budget has a smaller exponent than the short window discrepancy bound. -/
theorem fourier_balance_gap773 (γ : ℝ) (hγ : γ < 1) :
    1 - 2 * γ / 3 + songExponent γ / 3 <
      songExponent γ + γ - 1 - (1 - γ) / 10 := by
  unfold songExponent
  linarith

end

end LeanLab.Song2020.Consequences773

#print axioms LeanLab.Song2020.Consequences773.leaf_final_transfer_F2863_type_false
#print axioms LeanLab.Song2020.Consequences773.songTheorem1_of_lemma3_773
#print axioms LeanLab.Song2020.Consequences773.gCube_eq_count773
#print axioms LeanLab.Song2020.Consequences773.unweighted_lt_weighted773

#print axioms LeanLab.Song2020.Consequences773.weighted_count_mismatch_witness773

#print axioms LeanLab.Song2020.Consequences773.display2_gap773

#print axioms LeanLab.Song2020.Consequences773.fourier_balance_gap773
