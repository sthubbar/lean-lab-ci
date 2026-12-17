import LeanLab.KumchevLiu2007.SPLIT_lemma34_second_sum_dyadic_interior_Leaves

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The mean square of a short sum over a finite set is at most twice the sum of
the mean squares over a predicate part and its complement. -/
private theorem split_filter_sum_sq_interval_le (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (c : ℕ → ℂ) (H a b K1 K2 : ℝ) (hab : a ≤ b)
    (e1 : (∫ t in a..b,
      ‖∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ K1)
    (e2 : (∫ t in a..b,
      ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ K2) :
    (∫ t in a..b,
      ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      2 * K1 + 2 * K2 := by
  have hI0 := short_sum_sq_intervalIntegrable S c H a b
  have hI1 := short_sum_sq_intervalIntegrable (S.filter P) c H a b
  have hI2 := short_sum_sq_intervalIntegrable (S.filter (fun m : ℕ => ¬ P m)) c H a b
  have hle : (∫ t in a..b,
        ‖∑ m ∈ S.filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      ∫ t in a..b,
        (2 * ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
          2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hI0
      ((hI1.const_mul 2).add (hI2.const_mul 2)) ?_
    intro t _
    have hsum : (∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) =
        (∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) +
        (∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)) P c]
      congr 1
      · apply Finset.sum_congr
        · ext m
          simp only [Finset.mem_filter]
          tauto
        · intro m _
          rfl
      · apply Finset.sum_congr
        · ext m
          simp only [Finset.mem_filter]
          tauto
        · intro m _
          rfl
    rw [hsum]
    set u := ∑ m ∈ (S.filter P).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    set v := ∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    have h := norm_add_le u v
    have hu := norm_nonneg u
    have hv := norm_nonneg v
    have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hadd : (∫ t in a..b,
        2 * ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
          2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) =
      2 * (∫ t in a..b,
        ‖∑ m ∈ (S.filter P).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
      2 * (∫ t in a..b,
        ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hI1.const_mul 2) (hI2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  calc (∫ t in a..b,
        ‖∑ m ∈ S.filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)
      ≤ ∫ t in a..b,
          (2 * ‖∑ m ∈ (S.filter P).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
            2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := hle
    _ = 2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
        2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := hadd
    _ ≤ 2 * K1 + 2 * K2 := by linarith

/-- LEAF Lower-band step: prove the logarithmically saved mean-square estimate after
restricting the square-window indices to squares at most half the window size. -/
theorem leaf_left_half_lemma34_lower_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ ((squareWindow (Y)).filter
              (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  sorry

/-- LEAF Upper-band step: prove the logarithmically saved mean-square estimate on the
complementary square-window indices, whose squares exceed half the window size. -/
theorem leaf_left_half_lemma34_upper_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ ((squareWindow (Y)).filter
              (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ Y / 2))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  sorry

/-- Assemble the two disjoint index bands, paying two factors of two in the constant. -/
theorem leaf_left_half_lemma34_instance_split (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ, x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 → IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log (Y / 4) ^ B → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → 1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) → 2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) → (∫ t in (Y / 4)..(Y / 2), ‖∑ m ∈ (squareWindow (Y)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M), roughWeight (w) (m / p)) * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_left_half_lemma34_lower_band A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_left_half_lemma34_upper_band A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  refine ⟨2 * C1 + 2 * C2, max x1 x2, by linarith, hx1.trans (le_max_left _ _), ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hxa : x1 ≤ Y / 4 := (le_max_left _ _).trans hx
  have hxb : x2 ≤ Y / 4 := (le_max_right _ _).trans hx
  have e1 := k1 Y z1 z0 w H α q a M hxa hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have e2 := k2 Y z1 z0 w H α q a M hxb hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hsplit := split_filter_sum_sq_interval_le
    (squareWindow Y)
    (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)
    (fun m : ℕ =>
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧
          (p : ℝ) < z0 ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight (w) (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) (Y / 2) (C1 * H ^ 2 / Real.log (Y / 4) ^ A)
    (C2 * H ^ 2 / Real.log (Y / 4) ^ A) (by linarith) e1 e2
  refine hsplit.trans ?_
  have hk : (2 * C1 + 2 * C2) * H ^ 2 / Real.log (Y / 4) ^ A =
      2 * (C1 * H ^ 2 / Real.log (Y / 4) ^ A) +
        2 * (C2 * H ^ 2 / Real.log (Y / 4) ^ A) := by
    ring
  rw [hk]

end LeanLab.KumchevLiu2007.Eq33RouteD
