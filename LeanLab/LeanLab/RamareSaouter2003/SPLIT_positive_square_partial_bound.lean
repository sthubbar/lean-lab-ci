import LeanLab.RamareSaouter2003.Decomp359b

/-!
Split of the sealed positive square partial bound `positive_square_partial_bound`.
The proof separates the explicit two-sided zero count error into its upper and
lower one-sided estimates, each on a lower and an upper height range. The
assembly derives the count bound, applies the two-sided finite square bound by
reflection, and keeps no sorry.
-/

namespace LeanLab.RamareSaouter2003.Decomp359b

open L3Zeta L3Zeros

/-- LEAF. Upper zero count error on the lower height range: for 1000 at most T
at most 10000, the true positive zero count does not exceed its main term by
more than the explicit logarithmic error. -/
theorem zero_count_error_upper_low (T : ℝ) (hT : 1000 ≤ T) (hTb : T ≤ 10000) :
    L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  sorry

/-- LEAF. Upper zero count error on the upper height range: for T at least
10000, the true positive zero count does not exceed its main term by more than
the explicit logarithmic error. -/
theorem zero_count_error_upper_high (T : ℝ) (hT : 10000 ≤ T) :
    L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  sorry

/-- LEAF. Lower zero count error on the lower height range: for 1000 at most T
at most 10000, the main term does not exceed the true positive zero count by
more than the explicit logarithmic error. -/
theorem zero_count_error_lower_low (T : ℝ) (hT : 1000 ≤ T) (hTb : T ≤ 10000) :
    -(L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8)) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  sorry

/-- LEAF. Lower zero count error on the upper height range: for T at least
10000, the main term does not exceed the true positive zero count by more than
the explicit logarithmic error. -/
theorem zero_count_error_lower_high (T : ℝ) (hT : 10000 ≤ T) :
    -(L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8)) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  sorry

private lemma zero_count_error_upper (T : ℝ) (hT : 1000 ≤ T) :
    L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  by_cases h : T ≤ 10000
  · exact zero_count_error_upper_low T hT h
  · exact zero_count_error_upper_high T (by linarith)

private lemma zero_count_error_lower (T : ℝ) (hT : 1000 ≤ T) :
    -(L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8)) ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  by_cases h : T ≤ 10000
  · exact zero_count_error_lower_low T hT h
  · exact zero_count_error_lower_high T (by linarith)

private lemma zero_count_twosided (T : ℝ) (hT : 1000 ≤ T) :
    |L1Zeta.NZr T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
          T / (2 * Real.pi) + 7 / 8)| ≤
      0.67 * Real.log (T / (2 * Real.pi)) := by
  rw [abs_le]
  exact ⟨by linarith [zero_count_error_lower T hT], zero_count_error_upper T hT⟩

theorem positive_square_partial_bound_split (s : Finset ZI) :
    (∑ i ∈ s, if (1000 : ℝ) < gZ i then 1 / (gZ i) ^ 2 else 0) ≤
      L2 1 1000 / (2 * 1000) := by
  classical
  have hN : L1Zeta.Lemma1N := by
    unfold L1Zeta.Lemma1N
    exact zero_count_twosided
  let p := s.filter (fun i => (1000 : ℝ) < gZ i)
  let q := p.image σZ
  have hp (i : ZI) (hi : i ∈ p) : (1000 : ℝ) < gZ i := (Finset.mem_filter.mp hi).2
  have hq (i : ZI) (hi : i ∈ q) : gZ i < -1000 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [L1Zeta.gZ_σ_neg]
    linarith [hp j hj]
  have hd : Disjoint p q := Finset.disjoint_left.mpr (by
    intro i hi hj
    linarith [hp i hi, hq i hj])
  have hall : (p ∪ q).filter (fun i => (1000 : ℝ) < |gZ i|) = p ∪ q := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hp i hi).trans_le (le_abs_self _)
    · have hn := hq i hi
      rw [abs_of_neg (by linarith : gZ i < 0)]
      linarith
  have hb := lemma2_upper (L1Zeta.lemma1Count_zeta hN) (m := 1) (by norm_num)
    (T := 1000) (by norm_num) (p ∪ q)
  rw [hall, Finset.sum_union hd] at hb
  have hsp : (∑ i ∈ p, 1 / |gZ i| ^ (1 + 1)) = ∑ i ∈ p, 1 / (gZ i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_of_pos (by linarith [hp i hi] : 0 < gZ i)]
  have hsq : (∑ i ∈ q, 1 / |gZ i| ^ (1 + 1)) = ∑ i ∈ p, 1 / (gZ i) ^ 2 := by
    dsimp [q]
    rw [Finset.sum_image (fun _ _ _ _ hh => σZ_injective hh)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [gZ_σ, abs_of_pos (by linarith [hp i hi] : 0 < gZ i)]
  rw [hsp, hsq, pow_one] at hb
  have hsum : (∑ i ∈ s, if (1000 : ℝ) < gZ i then 1 / (gZ i) ^ 2 else 0) =
      ∑ i ∈ p, 1 / (gZ i) ^ 2 := by
    symm
    exact Finset.sum_filter _ _
  rw [hsum]
  linarith

end LeanLab.RamareSaouter2003.Decomp359b

#print axioms LeanLab.RamareSaouter2003.Decomp359b.positive_square_partial_bound_split
