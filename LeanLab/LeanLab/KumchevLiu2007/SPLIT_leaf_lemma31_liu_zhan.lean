/-
Split of `leaf_lemma31_liu_zhan` into four consecutive quarter-window estimates.
The assembly joins the four estimates by interval additivity and adds their
constants. Every leaf keeps the analytic hypotheses of the parent statement.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lemma34_large_right

namespace LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1. The right-half Type I energy bound restricts
to any ordered subinterval of that half. -/
theorem type_one_right_subinterval (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        ∀ l r : ℝ, windowY X ε / 2 ≤ l → l ≤ r → r ≤ windowY X ε →
        (∫ t in l..r,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma31_liu_zhan c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap l r hl hlr hr
  let Y := windowY X ε
  let F (t : ℝ) :=
    ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hfi : IntervalIntegrable F volume (Y / 2) Y :=
    short_sum_sq_intervalIntegrable _ _ _ _ _
  have hmono : (∫ t in l..r, F t) ≤ ∫ t in Y / 2..Y, F t :=
    intervalIntegral.integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hfi
  exact hmono.trans (k X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap)

/-- LEAF: the type-one mean square estimate on the first proper quarter, from one half to five eighths of the window length. This is one proper integration piece of the parent estimate; the other three pieces are separate leaves. -/
theorem leaf_lemma31_liu_zhan_q1 (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (windowY X ε / 2)..(5 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_one_right_subinterval c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the type-one mean square estimate on the second proper quarter, from five eighths to three quarters of the window length. This is one proper integration piece of the parent estimate; the other three pieces are separate leaves. -/
theorem leaf_lemma31_liu_zhan_q2 (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (5 * windowY X ε / 8)..(3 * windowY X ε / 4),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_one_right_subinterval c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the type-one mean square estimate on the third proper quarter, from three quarters to seven eighths of the window length. This is one proper integration piece of the parent estimate; the other three pieces are separate leaves. -/
theorem leaf_lemma31_liu_zhan_q3 (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (3 * windowY X ε / 4)..(7 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_one_right_subinterval c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap _ _
    (by linarith) (by linarith) (by linarith)

/-- LEAF: the type-one mean square estimate on the fourth proper quarter, from seven eighths to the right endpoint. This is one proper integration piece of the parent estimate; the other three pieces are separate leaves. -/
theorem leaf_lemma31_liu_zhan_q4 (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (7 * windowY X ε / 8)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_one_right_subinterval c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  exact k X H hX hlo hhi α q a hcop hqlo hqhi hclose w hw D hD hcap _ _
    (by linarith) (by linarith) (by linarith)

/-- Assembly of the full estimate from the four consecutive quarter-window
bounds. Interval additivity gives the full integral, and the four right-hand
bounds add to one bound with the sum of the four constants. -/
theorem leaf_lemma31_liu_zhan_split (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, 1 ≤ D → D * Real.log X ^ B ≤ windowY X ε ^ (1 / 4 : ℝ) →
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_lemma31_liu_zhan_q1 c A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_lemma31_liu_zhan_q2 c A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_lemma31_liu_zhan_q3 c A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_lemma31_liu_zhan_q4 c A hA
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
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose w hw D hD1 hD
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3' : X3 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX4' : X4 ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  set Y := windowY X ε with hYdef
  let coeff : ℕ → ℂ := fun m =>
    (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), w d) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let S := squareWindow Y
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), coeff m‖ ^ 2
  have e1 : (∫ t in (Y / 2)..(5 * Y / 8), f t) ≤ C1 * H ^ 2 / Real.log X ^ A :=
    k1 X H hX1' hlow hhigh α q a hcop hqP hqQ hclose w hw D hD1 hD
  have e2 : (∫ t in (5 * Y / 8)..(3 * Y / 4), f t) ≤ C2 * H ^ 2 / Real.log X ^ A :=
    k2 X H hX2' hlow hhigh α q a hcop hqP hqQ hclose w hw D hD1 hD
  have e3 : (∫ t in (3 * Y / 4)..(7 * Y / 8), f t) ≤ C3 * H ^ 2 / Real.log X ^ A :=
    k3 X H hX3' hlow hhigh α q a hcop hqP hqQ hclose w hw D hD1 hD
  have e4 : (∫ t in (7 * Y / 8)..Y, f t) ≤ C4 * H ^ 2 / Real.log X ^ A :=
    k4 X H hX4' hlow hhigh α q a hcop hqP hqQ hclose w hw D hD1 hD
  have i1 : IntervalIntegrable f volume (Y / 2) (5 * Y / 8) :=
    short_sum_sq_intervalIntegrable S coeff H (Y / 2) (5 * Y / 8)
  have i2 : IntervalIntegrable f volume (5 * Y / 8) (3 * Y / 4) :=
    short_sum_sq_intervalIntegrable S coeff H (5 * Y / 8) (3 * Y / 4)
  have i3 : IntervalIntegrable f volume (3 * Y / 4) (7 * Y / 8) :=
    short_sum_sq_intervalIntegrable S coeff H (3 * Y / 4) (7 * Y / 8)
  have i4 : IntervalIntegrable f volume (7 * Y / 8) Y :=
    short_sum_sq_intervalIntegrable S coeff H (7 * Y / 8) Y
  have h12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h123 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have h1234 := intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4
  have hsum : (∫ t in (Y / 2)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(3 * Y / 4), f t) +
      (∫ t in (3 * Y / 4)..(7 * Y / 8), f t) +
      (∫ t in (7 * Y / 8)..Y, f t) = ∫ t in (Y / 2)..Y, f t := by
    rw [← h1234, ← h123, ← h12]
  change (∫ t in (Y / 2)..Y, f t) ≤ (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [← hsum]
  have htot : (∫ t in (Y / 2)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(3 * Y / 4), f t) +
      (∫ t in (3 * Y / 4)..(7 * Y / 8), f t) +
      (∫ t in (7 * Y / 8)..Y, f t) ≤
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by linarith
  refine htot.trans_eq ?_
  ring

end LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122
