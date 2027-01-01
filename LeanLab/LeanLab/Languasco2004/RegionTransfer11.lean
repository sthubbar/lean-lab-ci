/-
Jia 1996 pages 208, 253, 261 to 263, 270, 280 and 283.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Feed564bPrime
import LeanLab.Languasco2004.Bounds578
import LeanLab.Languasco2004.Decomp588d
import LeanLab.Languasco2004.Sieve565

namespace LeanLab.Languasco2004.RegionTransfer11
open Finset Decomp279a Model564 Feed564bPrime
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia page 208. The two window exponents give a strict obstruction
at one ninth and a valid upper bound at one eighth for small epsilon. -/
theorem windowLength_cutoffs {N ε : ℝ} (hN : 1 < N) (hε : 0 < ε)
    (he : ε ≤ 7 / 10260) :
    (localization N ε) ^ (1 / 9 : ℝ) < windowLength N ε ∧
      windowLength N ε ≤ (localization N ε) ^ (1 / 8 : ℝ) := by
  have hN0 : 0 ≤ N := (zero_lt_one.trans hN).le
  unfold localization windowLength
  rw [← Real.rpow_mul hN0, ← Real.rpow_mul hN0]
  exact ⟨(Real.rpow_lt_rpow_left_iff hN).2 (by linarith),
    (Real.rpow_le_rpow_left_iff hN).2 (by linarith)⟩

/-- LEAF: Jia pages 208 and 263. Every integer in the basic window has a positive
offset from N of size at most the one eighth power of the localization length. -/
theorem window_offset_bounds {N ε : ℝ} (hN : 1 < N) (hε : 0 < ε)
    (he : ε ≤ 7 / 10260) {n : ℕ} (hn : n ∈ window N ε) :
    0 < (n : ℝ) - N ∧ (n : ℝ) - N ≤ (localization N ε) ^ (1 / 8 : ℝ) := by
  obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  have hlen : 0 ≤ windowLength N ε := Real.rpow_nonneg (by linarith) _
  have hnN : N < (n : ℝ) := Nat.lt_of_floor_lt hleft
  have hnA : (n : ℝ) ≤ N + windowLength N ε :=
    (Nat.cast_le.mpr hright).trans (Nat.floor_le (by linarith))
  exact ⟨sub_pos.mpr hnN, (sub_le_iff_le_add'.mpr hnA).trans
    (windowLength_cutoffs hN hε he).2⟩

/-- LEAF: Jia pages 261 and 262, displays 40 and 41 and Lemma 21.
CONDITIONAL ON Lemma 21. The upper bound uses the canonical Buchstab solution
and its bound by one. -/
theorem rough_count_upper_of_lemma21
    (h21 : ∀ η : ℝ, 0 < η → ∃ T Z : ℝ, 1 < T ∧ 1 < Z ∧
      ∀ t z : ℝ, T ≤ t → Z ≤ z → z ≤ t →
        |((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) -
          Buchstab578.buchstab (Real.log t / Real.log z) * (t / Real.log z)| ≤
            η * (t / Real.log z))
    {η : ℝ} (hη : 0 < η) :
    ∃ T Z : ℝ, 1 < T ∧ 1 < Z ∧
      ∀ t z : ℝ, T ≤ t → Z ≤ z → z ≤ t →
        ((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) ≤
          (1 + η) * (t / Real.log z) := by
  obtain ⟨T, Z, hT, hZ, hrough⟩ := h21 η hη
  refine ⟨T, Z, hT, hZ, ?_⟩
  intro t z ht hz hzt
  have hz1 := hZ.trans_le hz
  have hlogz := Real.log_pos hz1
  have hlog := Real.log_le_log (zero_lt_one.trans hz1) hzt
  have hu : 1 ≤ Real.log t / Real.log z := (le_div_iff₀ hlogz).2 (by simpa using hlog)
  have hwt := (Bounds578.buchstab_basic_bounds _ hu).2
  have hs : 0 ≤ t / Real.log z := div_nonneg (by linarith) hlogz.le
  have hmain := mul_le_mul_of_nonneg_right hwt hs
  have herr := (abs_le.mp (hrough t z ht hz hzt)).2
  linarith

/-- LEAF: Jia pages 270 and 283, the reciprocal prime weights in the integral
and display 60. The weight of a rectangle tends to the product of its log ratios. -/
theorem reciprocal_prime_rectangle_limit {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Filter.Tendsto (fun Y : ℝ =>
      ∑ p ∈ (Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime,
        ∑ q ∈ (Ioc ⌊Y ^ c⌋₊ ⌊Y ^ d⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * (q : ℝ)))
      Filter.atTop (nhds (Real.log (b / a) * Real.log (d / c))) := by
  simpa only [Finset.sum_mul_sum, one_div_mul_one_div] using
    (Decomp588d.reciprocal_power_limit a b ha hab).mul
      (Decomp588d.reciprocal_power_limit c d hc hcd)

/-- LEAF: Jia pages 262 and 270. When the localization exponent is at most one,
the error unit with two logarithms of N is at most the scale from display 44. -/
theorem jia_error_unit_le_scale {N ε : ℝ} (n : ℕ) (hN : 1 < N)
    (hε : 0 < ε) (he : ε ≤ 5 / 12) :
    singular n * localization N ε / Real.log N ^ 2 ≤ scale N (localization N ε) n := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hα : 0 < (7 / 12 : ℝ) + ε := by linarith
  have hα₁ : (7 / 12 : ℝ) + ε ≤ 1 := by linarith
  have hY : 0 < localization N ε := Real.rpow_pos_of_pos hN0 _
  have hlog : Real.log (localization N ε) = (7 / 12 + ε) * Real.log N :=
    Real.log_rpow hN0 _
  unfold scale
  rw [hlog]
  apply div_le_div_of_nonneg_left (mul_nonneg (Decomp316a.singular_nonneg n) hY.le)
    (mul_pos (mul_pos hα hL) hL)
  calc
    (7 / 12 + ε) * Real.log N * Real.log N =
        (7 / 12 + ε) * Real.log N ^ 2 := by ring
    _ ≤ Real.log N ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hα₁

/-- LEAF: Jia pages 208 and 263. An exceptional count with a larger logarithmic
saving exponent also has the smaller saving once the logarithm is at least one. -/
theorem exceptional_log_power_weaken {C A L B B' : ℝ}
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hB : B ≤ B') :
    C * A / L ^ B' ≤ max C 0 * A / L ^ B := by
  have hpos : 0 < L ^ B := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hpow := Real.rpow_le_rpow_of_exponent_le hL hB
  calc
    C * A / L ^ B' ≤ max C 0 * A / L ^ B' :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
        (hpos.trans_le hpow).le
    _ ≤ max C 0 * A / L ^ B :=
      div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) hA) hpos hpow

/-- LEAF: Jia pages 263 and 270. Raising the pointwise reserve shrinks the
exceptional set. The comparison also allows a change in the unit of the reserve. -/
theorem exceptional_card_le_of_reserve (s : Finset ℕ)
    (primeCount target smallReserve largeReserve : ℕ → ℝ)
    (h : ∀ n ∈ s, smallReserve n ≤ largeReserve n) :
    ((s.filter (fun n => primeCount n + largeReserve n < target n)).card : ℝ) ≤
      ((s.filter (fun n => primeCount n < target n - smallReserve n)).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hs, by linarith [h n hs]⟩

/-- Jia pages 253, 260, 270 and 280. The conclusion is the sealed transfer.
CONDITIONAL ON the one sided estimate for each row, with both the error constant
and the epsilon threshold chosen before the logarithmic saving exponent. -/
theorem region_transfer11_of_uniform_jia
    (hJ : ∀ i ∈ labels11, ∃ c ε₁ B₀ : ℝ, 0 < c ∧ 0 < ε₁ ∧
      ∀ ε B : ℝ, 0 < ε → ε < ε₁ → B₀ ≤ B →
        ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
          (((window N ε).filter (fun n =>
            pairModel {i} N (localization N ε) n <
              singular n / Real.log N * roughModel {i} (localization N ε) -
                c * ε * (singular n * localization N ε / Real.log N ^ 2))).card : ℝ) ≤
            C * windowLength N ε / Real.log N ^ B) :
    type_of% Feed564bPrime.region_transfer11 := by
  intro i hi δ hδ
  obtain ⟨c, ε₁, B₀, hc, hε₁, hstep⟩ := hJ i hi
  refine ⟨min ε₁ (min (δ / c) (5 / 12)), lt_min hε₁ (lt_min (div_pos hδ hc) (by norm_num)), ?_⟩
  intro ε B hε hsmall _
  have hinner := hsmall.trans_le (min_le_right ε₁ (min (δ / c) (5 / 12)))
  have he : ε ≤ 5 / 12 := hinner.le.trans (min_le_right _ _)
  have hce : c * ε ≤ δ := by
    have hec := hinner.le.trans (min_le_left (δ / c) (5 / 12))
    simpa only [mul_comm c ε] using (le_div_iff₀ hc).mp hec
  obtain ⟨C, N₀, hC⟩ := hstep ε (max B B₀) hε
    (hsmall.trans_le (min_le_left _ _)) (le_max_right _ _)
  refine ⟨max C 0, max N₀ (Real.exp 1), ?_⟩
  intro N hN
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 < N :=
    (by linarith only [Real.add_one_le_exp (1 : ℝ)] : 1 < Real.exp 1).trans_le hNe
  have hlog : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNe
  have hA : 0 ≤ windowLength N ε := Real.rpow_nonneg (by linarith) _
  let Y := localization N ε
  have hY : 1 ≤ Y := (Real.one_lt_rpow hN1 (by linarith : 0 < 7 / 12 + ε)).le
  have hcards := exceptional_card_le_of_reserve (window N ε) (pairModel {i} N Y)
    (fun n => singular n / Real.log N * roughModel {i} Y)
    (fun n => c * ε * (singular n * Y / Real.log N ^ 2))
    (fun n => δ * scale N Y n) (by
      intro n _
      exact (mul_le_mul_of_nonneg_left (jia_error_unit_le_scale n hN1 hε he)
        (mul_nonneg hc.le hε.le)).trans
          (mul_le_mul_of_nonneg_right hce (Decomp316a.scale_nonneg n hN1.le hY)))
  exact hcards.trans ((hC N ((le_max_left _ _).trans hN)).trans
    (exceptional_log_power_weaken hA hlog (le_max_left _ _)))

#print axioms windowLength_cutoffs
#print axioms window_offset_bounds
#print axioms rough_count_upper_of_lemma21
#print axioms reciprocal_prime_rectangle_limit
#print axioms jia_error_unit_le_scale
#print axioms exceptional_log_power_weaken
#print axioms exceptional_card_le_of_reserve
#print axioms region_transfer11_of_uniform_jia

end
end LeanLab.Languasco2004.RegionTransfer11
