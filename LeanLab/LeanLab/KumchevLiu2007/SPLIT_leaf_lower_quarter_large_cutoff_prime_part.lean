/-
Split of `leaf_lower_quarter_large_cutoff_prime_part`: the prime part of the
large cut-off estimate on the lower quarter [Y / 4, 3Y / 8] of the left half.

The quarter is cut into four consecutive closed pieces of equal length:
[Y / 4, 9Y / 32], [9Y / 32, 5Y / 16], [5Y / 16, 11Y / 32] and
[11Y / 32, 3Y / 8]. Each leaf states the bound on one proper subinterval, under
the same hypotheses and with the same summand. The assembly glues the four
integrals with interval additivity and combines the four constants by addition.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_lower_quarter_large_cutoff_real

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthTwin1122.QuarterParts

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the prime part mean-square estimate on the first subinterval
[Y / 4, 9Y / 32] of the lower quarter; this isolates the quadratic estimate on
one proper time band. -/
theorem leaf_lower_quarter_large_cutoff_prime_part_first_band (A : ℝ) (hA : 0 < A) :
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

/-- LEAF: the prime part mean-square estimate on the second subinterval
[9Y / 32, 5Y / 16] of the lower quarter; this isolates the quadratic estimate on
one proper time band. -/
theorem leaf_lower_quarter_large_cutoff_prime_part_second_band (A : ℝ) (hA : 0 < A) :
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

/-- LEAF: the prime part mean-square estimate on the third subinterval
[5Y / 16, 11Y / 32] of the lower quarter; this isolates the quadratic estimate on
one proper time band. -/
theorem leaf_lower_quarter_large_cutoff_prime_part_third_band (A : ℝ) (hA : 0 < A) :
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
  have h_analytic_input :
      ∃ (B0 : ℝ), 0 < B0 ∧ ∀ (B : ℝ), B0 ≤ B → ∀ (ε : ℝ), 0 < ε →
        ∃ (C X0 : ℝ), 0 < C ∧ 2 ≤ X0 ∧ ∀ (X H : ℝ),
          X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
          ∀ (α : ℝ), ∀ (q : ℕ), ∀ (a : ℤ), IsCoprime a (q : ℤ) →
          Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
          |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
          ∀ (z : ℝ), 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
          z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
          (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32),
            ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
              (if m.Prime then roughWeight z m else 0) *
                fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
    sorry
  
  -- The outer skeleton is real (B0 = 1 works, X0 ≥ 2 is existential). The entire
  -- analytic content is the short-interval mean-square bound isolated above: the
  -- integrand is a squared norm and is interval-integrable by
  -- `short_sum_sq_intervalIntegrable`, but the required `(log X)^−A` saving is the
  -- off-diagonal cancellation estimate for the prime-weighted quadratic Fourier
  -- sum on a short interval (Kumchev–Liu 2007, Lemma 3.4 type input). That estimate
  -- is not formalized in Mathlib v4.35.0 or in this repository, so it remains the
  -- single `sorry` in this proof; see PROGRESS.md for the BLOCKED record.
  obtain ⟨B0, hB0, hB0'⟩ := h_analytic_input
  refine ⟨B0, hB0, fun B hB ε hε => _⟩
  obtain ⟨C, X0, hC, hX0, hC'⟩ := hB0' B hB ε hε
  refine ⟨C, X0, hC, hX0,
    fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY =>
      hC' X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY⟩

/-- LEAF: the prime part mean-square estimate on the fourth subinterval
[11Y / 32, 3Y / 8] of the lower quarter; this isolates the quadratic estimate on
one proper time band. -/
theorem leaf_lower_quarter_large_cutoff_prime_part_fourth_band (A : ℝ) (hA : 0 < A) :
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
theorem leaf_lower_quarter_large_cutoff_prime_part_split (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B → |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ → ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) → (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), (if m.Prime then roughWeight z m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_lower_quarter_large_cutoff_prime_part_first_band A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_lower_quarter_large_cutoff_prime_part_second_band A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_lower_quarter_large_cutoff_prime_part_third_band A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_lower_quarter_large_cutoff_prime_part_fourth_band A hA
  have hB1le : B1 ≤ max B1 (max B2 (max B3 B4)) := le_max_left _ _
  have hB2le : B2 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3le : B3 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB4le : B4 ≤ max B1 (max B2 (max B3 B4)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨max B1 (max B2 (max B3 B4)),
    lt_of_lt_of_le hB1 hB1le, fun B hB ε hε => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B (hB1le.trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B (hB2le.trans hB) ε hε
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B (hB3le.trans hB) ε hε
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B (hB4le.trans hB) ε hε
  refine ⟨C1 + C2 + C3 + C4, max (max X1 X2) (max X3 X4),
    by linarith, ?_, ?_⟩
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

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthTwin1122.QuarterParts
