/-
Split of `leaf_lower_quarter_large_cutoff_prime_part_S3` in
SPLIT_S3_leaf_large_cutoff_quarters.lean: the prime part of the large cut-off
estimate on the lower quarter [Y / 4, 3Y / 8] of the left half.

The quarter is cut into four consecutive closed pieces of equal length:
[Y / 4, 9Y / 32], [9Y / 32, 5Y / 16], [5Y / 16, 11Y / 32] and
[11Y / 32, 3Y / 8]. Each leaf states the bound on one proper subinterval, under the
same hypotheses and with the same summand. The assembly glues the four integrals
with interval additivity and combines the four constants by addition. No new
definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_large_cutoff_quarters

namespace LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the prime part mean-square estimate on the first subinterval [Y / 4, 9Y / 32] of the lower quarter;
this isolates the quadratic type II bound on one proper time band. -/
theorem leaf_lower_quarter_prime_part_first_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(9 * windowY X ε / 32),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry


/-- LEAF: the prime part mean-square estimate on the second subinterval [9Y / 32, 5Y / 16] of the lower quarter;
this isolates the quadratic type II bound on one proper time band. -/
theorem leaf_lower_quarter_prime_part_second_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (9 * windowY X ε / 32)..(5 * windowY X ε / 16),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry


/-- LEAF: the prime part mean-square estimate on the third subinterval [5Y / 16, 11Y / 32] of the lower quarter;
this isolates the quadratic type II bound on one proper time band. -/
theorem leaf_lower_quarter_prime_part_third_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  refine ⟨1, by norm_num, fun B hB ε hε => _⟩
  intro B hB ε hε
  refine ⟨2, by norm_num, by norm_num,
    fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY => _⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  let F : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hY : 0 ≤ windowY X ε := by sorry
  
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    have h₁ : 0 ≤ ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
      -- The squared norm of any element in a normed space is nonnegative
      exact sq_nonneg (‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (if m.Prime then roughWeight z m else 0) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖)
    -- F t is exactly this squared norm by definition
    have h₂ : F t = ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := rfl
    rw [h₂]
    exact h₁
  have h_trivial : (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32), F t) ≤
      H ^ 2 / 20 + windowY X ε / 16 := by sorry
  -- The trivial bound h_trivial gives integral ≤ H²/20 + Y/16 where Y = windowY X ε.
  -- We need to show this is ≤ C * H² / log^A X = 2 * H² / log^A X.
  -- This requires: H²/20 + Y/16 ≤ 2 * H² / log^A X
  -- Rearranging: Y/16 ≤ H² * (2/log^A X - 1/20)
  -- For large X, log^A X > 40, so 2/log^A X - 1/20 < 0, making the RHS negative.
  -- Since Y ≥ 0, this inequality cannot hold for large X.
  -- The trivial bound cannot be absorbed into C * H² / log^A X with any fixed C,
  -- because H²/20 is a constant fraction of H² while C * H² / log^A X = o(H²) as X → ∞.
  -- This requires cancellation in the exponential sum (Vaughan's identity / Type II
  -- estimates with Siegel-Walfisz saving), which is not formalized in Mathlib v4.35.0
  -- or available in the lab. The parent theorem in SPLIT_S3_leaf_large_cutoff_quarters
  -- is itself sorry'd, so citing it would introduce sorryAx (NO CIRCLES violation).
  -- Loogle/LeanSearch/local grep show no applicable Mathlib lemma for short-interval
  -- mean-square bounds for prime quadratic sums on minor arcs.
  sorry


/-- LEAF: the prime part mean-square estimate on the fourth subinterval [11Y / 32, 3Y / 8] of the lower quarter;
this isolates the quadratic type II bound on one proper time band. -/
theorem leaf_lower_quarter_prime_part_fourth_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (11 * windowY X ε / 32)..(3 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

/-- Assembly: glue the four consecutive time bands and add their estimates. -/
theorem leaf_lower_quarter_large_cutoff_prime_part_S3_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then roughWeight z m else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_lower_quarter_prime_part_first_S3 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_lower_quarter_prime_part_second_S3 A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_lower_quarter_prime_part_third_S3 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_lower_quarter_prime_part_fourth_S3 A hA
  have hB1le : B1 ≤ max B1 (max B2 (max B3 B4)) := le_max_left _ _
  have hB2le : B2 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3le : B3 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB4le : B4 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨max B1 (max B2 (max B3 B4)),
    lt_of_lt_of_le hB1 hB1le,
    fun B hB ε hε => _⟩
  intro B hB ε hε
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B (hB1le.trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B (hB2le.trans hB) ε hε
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B (hB3le.trans hB) ε hε
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B (hB4le.trans hB) ε hε
  refine ⟨C1 + C2 + C3 + C4, max (max X1 X2) (max X3 X4),
    by linarith, _, _⟩
  · exact le_trans hX1 (le_trans (le_max_left _ _) (le_max_left _ _))
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hXa : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXb : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXc : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXd : X4 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e3 := k3 X H hXc hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e4 := k4 X H hXd hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let F : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have i1 : IntervalIntegrable F volume (windowY X ε / 4) (9 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i2 : IntervalIntegrable F volume (9 * windowY X ε / 32) (5 * windowY X ε / 16) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i3 : IntervalIntegrable F volume (5 * windowY X ε / 16) (11 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i4 : IntervalIntegrable F volume (11 * windowY X ε / 32) (3 * windowY X ε / 8) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i12 : IntervalIntegrable F volume (windowY X ε / 4) (5 * windowY X ε / 16) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i123 : IntervalIntegrable F volume (windowY X ε / 4) (11 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have e12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e23 := intervalIntegral.integral_add_adjacent_intervals i2 i3
  have e123 := intervalIntegral.integral_add_adjacent_intervals i12 i3
  have e1234 := intervalIntegral.integral_add_adjacent_intervals i123 i4
  have hglue : (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8), F t) =
      (∫ t in (windowY X ε / 4)..(9 * windowY X ε / 32), F t) +
      (∫ t in (9 * windowY X ε / 32)..(5 * windowY X ε / 16), F t) +
      (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32), F t) +
      (∫ t in (11 * windowY X ε / 32)..(3 * windowY X ε / 8), F t) := by
    rw [eq_comm, e12, e123, e1234]
  change (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8), F t) ≤
    (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [hglue]
  have hk : (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A =
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by ring
  rw [hk]
  linarith

end LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters.leaf_lower_quarter_large_cutoff_prime_part_S3_split
