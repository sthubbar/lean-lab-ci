import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_lemmas
/-
Split of `SixthSplit.edge_lemma31` into four quarter-interval leaves. The edge
window [Y - H / 4, Y] with Y = windowY X ε and the filter offset H / 4 is cut at
Y - 3 * H / 16, Y - H / 8 and Y - H / 16. Each leaf asserts the same mean square
bound on one strictly shorter quarter of the edge and keeps every quantifier and
hypothesis of the target. The assembly adds the four quarter integrals by
additivity of the interval integral and adds the four constants.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Restrict the weighted upper edge bound to a shorter interval. -/
private theorem edge_lemma31_subinterval (A : ℝ) (hA : 0 < A)
    (l r : ℝ) (hl : l ≤ 1 / 4) (hlr : r ≤ l) (hr : 0 ≤ r) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - l * H)..(windowY X ε - r * H),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B₀, hB₀, h⟩ := edge_lemma31 A hA
  refine ⟨B₀, hB₀, fun B hB ε hε => ?_⟩
  obtain ⟨C, X₀, hC, hX₀, hEdge⟩ := h B hB ε hε
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X H hX hlo hhi hHlo hHhi α q a hcop hqlo hqhi hclose M hM1 hM2 w hw hSupp
  let Y := windowY X ε
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hH : 0 ≤ H := by linarith
  let c (n : ℕ) := (∑ m ∈ n.divisors, w m) *
    fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hint := short_sum_sq_intervalIntegrable (squareWindow Y) c (H / 4) (Y - H / 4) Y
  refine (intervalIntegral.integral_mono_interval ?_ ?_ ?_
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint).trans
    (hEdge X H hX hlo hhi hHlo hHhi α q a hcop hqlo hqhi hclose M hM1 hM2 w hw hSupp)
  · linarith [mul_le_mul_of_nonneg_right hl hH]
  · linarith [mul_le_mul_of_nonneg_right hlr hH]
  · linarith [mul_nonneg hr hH]

/-- LEAF: the first quarter [Y - H / 4, Y - 3 * H / 16] of the edge window
[Y - H / 4, Y] with Y = windowY X ε, the filter offset H / 4 kept. The
integration range is restricted to this strictly shorter quarter of the edge
and the same mean square bound is asserted with its own constant C and
threshold X0. Every quantifier and hypothesis of the target is kept. -/
theorem edge_lemma31_q1 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε - 3 * H / 16),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  simpa only [div_mul_eq_mul_div, one_mul, zero_mul, sub_zero] using
    edge_lemma31_subinterval A hA (1 / 4) (3 / 16) (by norm_num) (by norm_num) (by norm_num)

/-- LEAF: the second quarter [Y - 3 * H / 16, Y - H / 8] of the edge window
[Y - H / 4, Y] with Y = windowY X ε, the filter offset H / 4 kept. The
integration range is restricted to this strictly shorter quarter of the edge
and the same mean square bound is asserted with its own constant C and
threshold X0. Every quantifier and hypothesis of the target is kept. -/
theorem edge_lemma31_q2 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - 3 * H / 16)..(windowY X ε - H / 8),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  simpa only [div_mul_eq_mul_div, one_mul, zero_mul, sub_zero] using
    edge_lemma31_subinterval A hA (3 / 16) (1 / 8) (by norm_num) (by norm_num) (by norm_num)

/-- LEAF: the third quarter [Y - H / 8, Y - H / 16] of the edge window
[Y - H / 4, Y] with Y = windowY X ε, the filter offset H / 4 kept. The
integration range is restricted to this strictly shorter quarter of the edge
and the same mean square bound is asserted with its own constant C and
threshold X0. Every quantifier and hypothesis of the target is kept. -/
theorem edge_lemma31_q3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 8)..(windowY X ε - H / 16),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  simpa only [div_mul_eq_mul_div, one_mul, zero_mul, sub_zero] using
    edge_lemma31_subinterval A hA (1 / 8) (1 / 16) (by norm_num) (by norm_num) (by norm_num)

/-- LEAF: the fourth quarter [Y - H / 16, Y] of the edge window
[Y - H / 4, Y] with Y = windowY X ε, the filter offset H / 4 kept. The
integration range is restricted to this strictly shorter quarter of the edge
and the same mean square bound is asserted with its own constant C and
threshold X0. Every quantifier and hypothesis of the target is kept. -/
theorem edge_lemma31_q4 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 16)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  simpa only [div_mul_eq_mul_div, one_mul, zero_mul, sub_zero] using
    edge_lemma31_subinterval A hA (1 / 16) (0) (by norm_num) (by norm_num) (by norm_num)

/-- Assembly of the full edge estimate from the four quarter leaves: the
integral over [Y - H / 4, Y] is the sum of the integrals over the four
consecutive quarters [Y - H / 4, Y - 3 * H / 16], [Y - 3 * H / 16, Y - H / 8],
[Y - H / 8, Y - H / 16] and [Y - H / 16, Y] by additivity of the interval
integral, and the four bounds combine by adding their constants. -/
theorem edge_lemma31_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := edge_lemma31_q1 A hA
  obtain ⟨B2, hB2, h2⟩ := edge_lemma31_q2 A hA
  obtain ⟨B3, hB3, h3⟩ := edge_lemma31_q3 A hA
  obtain ⟨B4, hB4, h4⟩ := edge_lemma31_q4 A hA
  refine ⟨max B1 (max B2 (max B3 B4)), lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hε
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB3' : B3 ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hB4' : B4 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B hB1' ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hB2' ε hε
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B hB3' ε hε
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B hB4' ε hε
  refine ⟨C1 + C2 + C3 + C4, max X1 (max X2 (max X3 X4)), by linarith,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hhigh hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3' : X3 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX4' : X4 ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX2 : 2 ≤ X := hX1.trans hX1'
  have hXpos : 0 < X := by linarith
  set Y := windowY X ε with hYdef
  let c : ℕ → ℂ := fun n =>
    (∑ m ∈ n.divisors, am m) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let S := squareWindow Y
  let f : ℝ → ℝ := fun t =>
    ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H / 4), c n‖ ^ 2
  have e1 : (∫ t in (Y - H / 4)..(Y - 3 * H / 16), f t) ≤ C1 * H ^ 2 / Real.log X ^ A :=
    k1 X H hX1' hlow hhigh hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have e2 : (∫ t in (Y - 3 * H / 16)..(Y - H / 8), f t) ≤ C2 * H ^ 2 / Real.log X ^ A :=
    k2 X H hX2' hlow hhigh hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have e3 : (∫ t in (Y - H / 8)..(Y - H / 16), f t) ≤ C3 * H ^ 2 / Real.log X ^ A :=
    k3 X H hX3' hlow hhigh hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have e4 : (∫ t in (Y - H / 16)..Y, f t) ≤ C4 * H ^ 2 / Real.log X ^ A :=
    k4 X H hX4' hlow hhigh hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have i1 : IntervalIntegrable f volume (Y - H / 4) (Y - 3 * H / 16) :=
    short_sum_sq_intervalIntegrable S c (H / 4) (Y - H / 4) (Y - 3 * H / 16)
  have i2 : IntervalIntegrable f volume (Y - 3 * H / 16) (Y - H / 8) :=
    short_sum_sq_intervalIntegrable S c (H / 4) (Y - 3 * H / 16) (Y - H / 8)
  have i3 : IntervalIntegrable f volume (Y - H / 8) (Y - H / 16) :=
    short_sum_sq_intervalIntegrable S c (H / 4) (Y - H / 8) (Y - H / 16)
  have i4 : IntervalIntegrable f volume (Y - H / 16) Y :=
    short_sum_sq_intervalIntegrable S c (H / 4) (Y - H / 16) Y
  have h12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h123 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have h1234 := intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4
  have hsum : (∫ t in (Y - H / 4)..(Y - 3 * H / 16), f t) +
      (∫ t in (Y - 3 * H / 16)..(Y - H / 8), f t) +
      (∫ t in (Y - H / 8)..(Y - H / 16), f t) +
      (∫ t in (Y - H / 16)..Y, f t) = ∫ t in (Y - H / 4)..Y, f t := by
    rw [← h1234, ← h123, ← h12]
  change (∫ t in (Y - H / 4)..Y, f t) ≤ (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [← hsum]
  have htot : (∫ t in (Y - H / 4)..(Y - 3 * H / 16), f t) +
      (∫ t in (Y - 3 * H / 16)..(Y - H / 8), f t) +
      (∫ t in (Y - H / 8)..(Y - H / 16), f t) +
      (∫ t in (Y - H / 16)..Y, f t) ≤
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by linarith
  refine htot.trans_eq ?_
  ring

#print axioms edge_lemma31_subinterval

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_lemma31_split
