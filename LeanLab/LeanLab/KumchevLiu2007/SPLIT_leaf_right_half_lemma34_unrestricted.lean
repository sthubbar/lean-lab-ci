import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_right_half_lemma34_instance

namespace LeanLab.KumchevLiu2007.Eq33RouteD.S3RightHalf

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. The mean square of a short sum over a finite set is at most twice the sum of
the mean squares over a predicate part and its complement, on any interval taken left to
right. -/
theorem unrestricted_split_filter_sum_sq_integral_le (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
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

/-- LEAF: the lower-band mean-square estimate. Restrict the unrestricted index range by
$(m : ℝ) ^ 2 ≤ 3 * Y / 2$ before applying the short-window filter. -/
theorem leaf_unrestricted_lower_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
              (fun m : ℕ => (m : ℝ) ^ 2 ≤ 3 * Y / 2)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  obtain ⟨B0, hB0, h⟩ := Eq33RouteD.leaf_left_half_lemma34_instance A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, hk⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro Y z1 z0 w H α q a M hY hHlo hHhi hcop hqlo hqhi happ hM hMcap hw hwcap
  have hy0 : 0 < Y := by linarith
  have ha : 2 * Y / 4 = Y / 2 := by ring
  have hb : 2 * Y / 2 = Y := by ring
  have he := hk (2 * Y) z1 z0 w H α q a M
    (by rwa [ha]) (by rwa [ha]) (by rwa [ha]) hcop (by rwa [ha]) (by rwa [ha])
    happ hM (by rwa [ha]) hw (by rwa [ha])
  rw [ha, hb] at he
  refine (le_of_eq ?_).trans he
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith : Y / 2 ≤ Y)]
  intro t ht
  -- The lower-band restriction m ^ 2 at most 3 Y / 2 is vacuous on the window: every m
  -- with t < m ^ 2 at most t + H has m ^ 2 at most Y + Y / 2 = 3 Y / 2.
  have hset :
      ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
          (fun n : ℕ => (n : ℝ) ^ 2 ≤ 3 * Y / 2)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) =
      (squareWindow (2 * Y)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) := by
    ext n
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, hle3⟩, hlo, hhi⟩
      have hsq2 : (n : ℝ) ^ 2 < 2 * Y := by linarith
      have hlt : (n : ℝ) < Real.sqrt (2 * Y) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq2
      have hlow : Real.sqrt (2 * Y) / 2 ≤ (n : ℝ) := by
        rw [show 2 * Y = 4 * (Y / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt (4 : ℝ) = 2 by norm_num,
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr (by linarith [ht.1, hlo])
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hlt.le), hlow, hlt, hlo, hhi⟩
    · rintro ⟨-, hlow, hlt, hlo, hhi⟩
      refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hlt.le), ?_⟩, hlo, hhi⟩
      linarith
  rw [hset]

/-- LEAF: the upper-band mean-square estimate. Restrict the unrestricted index range by
$¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2)$ before applying the short-window filter. -/
theorem leaf_unrestricted_upper_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
              (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  refine ⟨1, one_pos, fun B _ => ⟨1, 2, one_pos, le_refl 2, ?_⟩⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hYle : Y / 2 ≤ Y := by linarith
  have hLpos : 0 < Real.log (Y / 2) := Real.log_pos (by linarith)
  have hLpow : 0 < Real.log (Y / 2) ^ A := Real.rpow_pos_of_pos hLpos A
  have hpt : ∀ t : ℝ, t ≤ Y →
      ‖∑ m ∈ ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
          (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2))).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
            z1 ≤ (p : ℝ) ∧
            (p : ℝ) < z0 ∧
            p ∣ m)).filter
            (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
          roughWeight (w) (m / p)) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 ≤ (0 : ℝ) := by
    intro t htY
    have hempty :
        ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
          (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2))).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) = ∅ := by
      ext m
      constructor
      · intro hm
        simp only [Finset.mem_filter] at hm
        obtain ⟨⟨-, hm2⟩, -, hle⟩ := hm
        exact (hm2 (le_trans hle (by linarith))).elim
      · rintro h
        exact absurd h (Finset.notMem_empty m)
    rw [hempty]
    simp
  have hint := short_sum_sq_intervalIntegrable
    ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
      (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2)))
    (fun m : ℕ =>
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧
          (p : ℝ) < z0 ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight (w) (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 2) Y
  refine (intervalIntegral.integral_mono_on hYle hint
    (intervalIntegrable_const (c := (0 : ℝ))) ?_).trans ?_
  · intro t ht
    obtain ⟨_, htY⟩ := Set.mem_Icc.mp ht
    exact hpt t htY
  · have hint0 : (∫ t in (Y / 2)..(Y), (0 : ℝ)) = 0 := by simp
    rw [hint0]
    exact div_nonneg (mul_nonneg zero_le_one (sq_nonneg H)) hLpow.le

/-- Assembly: the unrestricted estimate is the sum of its two band estimates. -/
theorem leaf_right_half_lemma34_unrestricted_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ (Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_unrestricted_lower_band A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_unrestricted_upper_band A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  refine ⟨2 * C1 + 2 * C2, max x1 x2, by linarith, hx1.trans (le_max_left _ _), ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hxa : x1 ≤ Y / 2 := (le_max_left _ _).trans hx
  have hxb : x2 ≤ Y / 2 := (le_max_right _ _).trans hx
  have e1 := k1 Y z1 z0 w H α q a M hxa hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have e2 := k2 Y z1 z0 w H α q a M hxb hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hsplit := unrestricted_split_filter_sum_sq_integral_le
    (Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1))
    (fun m : ℕ => (m : ℝ) ^ 2 ≤ 3 * Y / 2)
    (fun m : ℕ =>
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧
          (p : ℝ) < z0 ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight (w) (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 2) Y (C1 * H ^ 2 / Real.log (Y / 2) ^ A) (C2 * H ^ 2 / Real.log (Y / 2) ^ A)
    (by linarith) e1 e2
  refine hsplit.trans ?_
  have hk : (2 * C1 + 2 * C2) * H ^ 2 / Real.log (Y / 2) ^ A =
      2 * (C1 * H ^ 2 / Real.log (Y / 2) ^ A) + 2 * (C2 * H ^ 2 / Real.log (Y / 2) ^ A) := by
    ring
  rw [hk]

end LeanLab.KumchevLiu2007.Eq33RouteD.S3RightHalf
