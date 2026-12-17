/-
Split of the window mean square leaf `leaf_lemma32_window` into four
quarter-interval leaves. With Y = windowY X ε, the integration range
[Y / 4, Y] is cut at 7Y / 16, 5Y / 8 and 13Y / 16. Each leaf asserts the same
estimate on one strictly shorter quarter and keeps every quantifier and
hypothesis of the target. The assembly adds the four quarter integrals by
additivity of the interval integral and adds the four constants.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_middle_D
import LeanLab.KumchevLiu2007.TypeTwoCaseWindows788

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 and page 11 display 42.
The full-window bilinear energy estimate bounds every ordered subinterval. -/
theorem type_two_window_subinterval (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        ∀ l r : ℝ, windowY X ε / 4 ≤ l → l ≤ r → r ≤ windowY X ε →
        (∫ t in l..r,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := BlockSplit628.type_two_case_window_middle_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb l r hl hlr hr
  let Y := windowY X ε
  let F (t : ℝ) :=
    ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ d ∈ m.divisors, c d * b (m / d)) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hfi : IntervalIntegrable F volume (Y / 4) Y :=
    short_sum_sq_intervalIntegrable _ _ _ _ _
  have hmono : (∫ t in l..r, F t) ≤ ∫ t in Y / 4..Y, F t :=
    intervalIntegral.integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hfi
  exact hmono.trans (k X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb)

/-- LEAF: the first quarter [Y / 4, 7Y / 16] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_split_q1 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in windowY X ε / 4..7 * windowY X ε / 16,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_window_subinterval A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the second quarter [7Y / 16, 5Y / 8] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_split_q2 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in 7 * windowY X ε / 16..5 * windowY X ε / 8,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_window_subinterval A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the third quarter [5Y / 8, 13Y / 16] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_split_q3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in 5 * windowY X ε / 8..13 * windowY X ε / 16,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_window_subinterval A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the fourth quarter [13Y / 16, Y] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_split_q4 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in 13 * windowY X ε / 16..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_window_subinterval A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose j hj hj' c b hc hsupp hb _ _
    (by linarith) (by linarith) (by linarith)

/-- Assembly of the full window mean square estimate from the four quarter
leaves: the integral over [Y / 4, Y] is the sum of the integrals over the four
consecutive quarters [Y / 4, 7Y / 16], [7Y / 16, 5Y / 8], [5Y / 8, 13Y / 16]
and [13Y / 16, Y], and the four bounds combine by adding their constants. -/
theorem leaf_lemma32_window_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_lemma32_window_split_q1 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_lemma32_window_split_q2 A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_lemma32_window_split_q3 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_lemma32_window_split_q4 A hA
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
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' c b hc hcsupp hb
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3' : X3 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX4' : X4 ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX2pos : 2 ≤ X := hX1.trans hX1'
  have hXpos : 0 < X := by linarith
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  set Y := windowY X ε with hYdef
  let g : ℕ → ℂ := fun m =>
    (∑ d ∈ m.divisors, c d * b (m / d)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let S := squareWindow Y
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), g m‖ ^ 2
  have e1 : (∫ t in (Y / 4)..(7 * Y / 16), f t) ≤ C1 * H ^ 2 / Real.log X ^ A :=
    k1 X H hX1' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' c b hc hcsupp hb
  have e2 : (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) ≤ C2 * H ^ 2 / Real.log X ^ A :=
    k2 X H hX2' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' c b hc hcsupp hb
  have e3 : (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) ≤ C3 * H ^ 2 / Real.log X ^ A :=
    k3 X H hX3' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' c b hc hcsupp hb
  have e4 : (∫ t in (13 * Y / 16)..Y, f t) ≤ C4 * H ^ 2 / Real.log X ^ A :=
    k4 X H hX4' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' c b hc hcsupp hb
  have i1 : IntervalIntegrable f volume (Y / 4) (7 * Y / 16) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S g H (Y / 4) (7 * Y / 16)
  have i2 : IntervalIntegrable f volume (7 * Y / 16) (5 * Y / 8) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S g H (7 * Y / 16) (5 * Y / 8)
  have i3 : IntervalIntegrable f volume (5 * Y / 8) (13 * Y / 16) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S g H (5 * Y / 8) (13 * Y / 16)
  have i4 : IntervalIntegrable f volume (13 * Y / 16) Y :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S g H (13 * Y / 16) Y
  have h12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h123 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have h1234 := intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4
  have hsum : (∫ t in (Y / 4)..(7 * Y / 16), f t) +
      (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) +
      (∫ t in (13 * Y / 16)..Y, f t) = ∫ t in (Y / 4)..Y, f t := by
    rw [← h1234, ← h123, ← h12]
  change (∫ t in (Y / 4)..Y, f t) ≤ (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [← hsum]
  have htot : (∫ t in (Y / 4)..(7 * Y / 16), f t) +
      (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) +
      (∫ t in (13 * Y / 16)..Y, f t) ≤
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by linarith
  refine htot.trans_eq ?_
  ring

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SplitB.leaf_lemma32_window_split
