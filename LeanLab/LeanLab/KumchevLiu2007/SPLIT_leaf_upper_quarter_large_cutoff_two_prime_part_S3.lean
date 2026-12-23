/-
Split of `leaf_upper_quarter_large_cutoff_two_prime_part_S3` in
SPLIT_S3_leaf_large_cutoff_quarters.lean: the composite part of the large cut-off
estimate on the upper quarter [3Y / 8, Y / 2] of the left half.

The quarter is cut into four consecutive closed pieces of equal length:
[3Y / 8, 13Y / 32], [13Y / 32, 7Y / 16], [7Y / 16, 15Y / 32] and
[15Y / 32, Y / 2]. Each leaf states the bound on one proper subinterval, under the
same hypotheses and with the same summand. The assembly glues the four integrals
with interval additivity and combines the four constants by addition. No new
definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_large_cutoff_quarters

namespace LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- HELPER (task11999): the composite part of the rough weight is the rough weight
minus its prime part, so on any interval taken left to right its mean square is at
most twice the rough mean square plus twice the prime part mean square. -/
theorem two_prime_sq_le_parts_t11999 (S : Finset ℕ) (f : ℕ → ℂ) (α : AddCircle (1 : ℝ))
    (H a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (if m.Prime then 0 else f m) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) ≤
      2 * (∫ t in a..b,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          f m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) +
      2 * (∫ t in a..b,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (if m.Prime then f m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) := by
  have i0 : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        f m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) volume a b :=
    short_sum_sq_intervalIntegrable S f H a b
  have i1 : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (if m.Prime then f m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) volume a b :=
    short_sum_sq_intervalIntegrable S (fun m : ℕ => if m.Prime then f m else 0) H a b
  have i2 : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (if m.Prime then 0 else f m) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) volume a b :=
    short_sum_sq_intervalIntegrable S (fun m : ℕ => if m.Prime then 0 else f m) H a b
  have hsplit : 2 * (∫ t in a..b,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          f m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) +
      2 * (∫ t in a..b,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (if m.Prime then f m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) =
      ∫ t in a..b,
        (2 * ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            f m * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2 +
          2 * ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then f m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) α‖ ^ 2) := by
    rw [intervalIntegral.integral_add (i0.const_mul 2) (i1.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit]
  refine intervalIntegral.integral_mono_on hab i2 ((i0.const_mul 2).add (i1.const_mul 2)) ?_
  intro t _
  set R : ℂ := ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
    f m * fourier ((m ^ 2 : ℕ) : ℤ) α with hR
  set Pv : ℂ := ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
    (if m.Prime then f m else 0) * fourier ((m ^ 2 : ℕ) : ℤ) α with hP
  set Cv : ℂ := ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
    (if m.Prime then 0 else f m) * fourier ((m ^ 2 : ℕ) : ℤ) α with hC
  have hdec : R = Pv + Cv := by
    rw [hR, hP, hC, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      by_cases h : m.Prime <;> simp [h]
  have hCv : Cv = R - Pv := by rw [hdec]; ring
  calc ‖Cv‖ ^ 2 ≤ (‖R‖ + ‖Pv‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [hCv]; exact norm_sub_le _ _) 2
    _ ≤ 2 * ‖R‖ ^ 2 + 2 * ‖Pv‖ ^ 2 := by nlinarith [sq_nonneg (‖R‖ - ‖Pv‖)]

/-- LEAF: the composite part estimate on the first subinterval [3Y / 8, 13Y / 32] of
the upper quarter, obtained from the full quarter estimate by restricting the
integration interval. -/
theorem leaf_upper_quarter_two_prime_part_first_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_upper_quarter_large_cutoff_prime_part_S3 A hA
  obtain ⟨B2, hB2, h2⟩ :=
    Eq33RouteD.SixthQuartersByH1122.upper_quarter_large_cutoff_real A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB ε hε => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε
  refine ⟨2 * C1 + 2 * C2, max X1 X2, by linarith, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _).trans hX
  have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let Fc : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fr : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fp : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  change (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fc t) ≤
    (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A
  have hdec : (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fc t) ≤
      2 * (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fr t) +
      2 * (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fp t) :=
    two_prime_sq_le_parts_t11999 (squareWindow (windowY X ε)) (roughWeight z)
      (α : AddCircle (1 : ℝ)) H (3 * windowY X ε / 8) (13 * windowY X ε / 32)
      (by linarith)
  have rFr : (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fr t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) := by
    have hint : IntervalIntegrable Fr volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  have rFp : (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fp t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by
    have hint : IntervalIntegrable Fp volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  calc (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fc t) ≤
      2 * (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fr t) +
      2 * (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), Fp t) := hdec
    _ ≤ 2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) +
        2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by linarith
    _ ≤ 2 * (C2 * H ^ 2 / Real.log X ^ A) +
        2 * (C1 * H ^ 2 / Real.log X ^ A) := by linarith
    _ = (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A := by ring

/-- LEAF: the composite part estimate on the second subinterval
[13Y / 32, 7Y / 16] of the upper quarter, obtained from the full quarter estimate by
restricting the integration interval. -/
theorem leaf_upper_quarter_two_prime_part_second_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_upper_quarter_large_cutoff_prime_part_S3 A hA
  obtain ⟨B2, hB2, h2⟩ :=
    Eq33RouteD.SixthQuartersByH1122.upper_quarter_large_cutoff_real A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB ε hε => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε
  refine ⟨2 * C1 + 2 * C2, max X1 X2, by linarith, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _).trans hX
  have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let Fc : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fr : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fp : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  change (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fc t) ≤
    (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A
  have hdec : (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fc t) ≤
      2 * (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fr t) +
      2 * (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fp t) :=
    two_prime_sq_le_parts_t11999 (squareWindow (windowY X ε)) (roughWeight z)
      (α : AddCircle (1 : ℝ)) H (13 * windowY X ε / 32) (7 * windowY X ε / 16)
      (by linarith)
  have rFr : (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fr t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) := by
    have hint : IntervalIntegrable Fr volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  have rFp : (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fp t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by
    have hint : IntervalIntegrable Fp volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  calc (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fc t) ≤
      2 * (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fr t) +
      2 * (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), Fp t) := hdec
    _ ≤ 2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) +
        2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by linarith
    _ ≤ 2 * (C2 * H ^ 2 / Real.log X ^ A) +
        2 * (C1 * H ^ 2 / Real.log X ^ A) := by linarith
    _ = (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A := by ring

/-- LEAF: the composite part estimate on the third subinterval
[7Y / 16, 15Y / 32] of the upper quarter, obtained from the full quarter estimate by
restricting the integration interval. -/
theorem leaf_upper_quarter_two_prime_part_third_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_upper_quarter_large_cutoff_prime_part_S3 A hA
  obtain ⟨B2, hB2, h2⟩ :=
    Eq33RouteD.SixthQuartersByH1122.upper_quarter_large_cutoff_real A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB ε hε => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε
  refine ⟨2 * C1 + 2 * C2, max X1 X2, by linarith, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _).trans hX
  have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let Fc : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fr : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fp : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  change (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fc t) ≤
    (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A
  have hdec : (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fc t) ≤
      2 * (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fr t) +
      2 * (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fp t) :=
    two_prime_sq_le_parts_t11999 (squareWindow (windowY X ε)) (roughWeight z)
      (α : AddCircle (1 : ℝ)) H (7 * windowY X ε / 16) (15 * windowY X ε / 32)
      (by linarith)
  have rFr : (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fr t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) := by
    have hint : IntervalIntegrable Fr volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  have rFp : (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fp t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by
    have hint : IntervalIntegrable Fp volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  calc (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fc t) ≤
      2 * (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fr t) +
      2 * (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), Fp t) := hdec
    _ ≤ 2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) +
        2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by linarith
    _ ≤ 2 * (C2 * H ^ 2 / Real.log X ^ A) +
        2 * (C1 * H ^ 2 / Real.log X ^ A) := by linarith
    _ = (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A := by ring

/-- LEAF: the composite part estimate on the fourth subinterval
[15Y / 32, Y / 2] of the upper quarter, obtained from the full quarter estimate by
restricting the integration interval. -/
theorem leaf_upper_quarter_two_prime_part_fourth_S3 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_upper_quarter_large_cutoff_prime_part_S3 A hA
  obtain ⟨B2, hB2, h2⟩ :=
    Eq33RouteD.SixthQuartersByH1122.upper_quarter_large_cutoff_real A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB ε hε => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε
  refine ⟨2 * C1 + 2 * C2, max X1 X2, by linarith, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _).trans hX
  have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let Fc : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fr : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  let Fp : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then roughWeight z m else 0) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  change (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fc t) ≤
    (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A
  have hdec : (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fc t) ≤
      2 * (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fr t) +
      2 * (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fp t) :=
    two_prime_sq_le_parts_t11999 (squareWindow (windowY X ε)) (roughWeight z)
      (α : AddCircle (1 : ℝ)) H (15 * windowY X ε / 32) (windowY X ε / 2)
      (by linarith)
  have rFr : (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fr t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) := by
    have hint : IntervalIntegrable Fr volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  have rFp : (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fp t) ≤
      (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by
    have hint : IntervalIntegrable Fp volume (3 * windowY X ε / 8) (windowY X ε / 2) :=
      short_sum_sq_intervalIntegrable _ _ H _ _
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t : ℝ => by positivity)) hint
  calc (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fc t) ≤
      2 * (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fr t) +
      2 * (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), Fp t) := hdec
    _ ≤ 2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fr t) +
        2 * (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), Fp t) := by linarith
    _ ≤ 2 * (C2 * H ^ 2 / Real.log X ^ A) +
        2 * (C1 * H ^ 2 / Real.log X ^ A) := by linarith
    _ = (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A := by ring

theorem leaf_upper_quarter_large_cutoff_two_prime_part_S3_split
    (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_upper_quarter_two_prime_part_first_S3 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_upper_quarter_two_prime_part_second_S3 A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_upper_quarter_two_prime_part_third_S3 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_upper_quarter_two_prime_part_fourth_S3 A hA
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
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg (by linarith) _
  let F : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have i1 : IntervalIntegrable F volume (3 * windowY X ε / 8) (13 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i2 : IntervalIntegrable F volume (13 * windowY X ε / 32) (7 * windowY X ε / 16) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i3 : IntervalIntegrable F volume (7 * windowY X ε / 16) (15 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i4 : IntervalIntegrable F volume (15 * windowY X ε / 32) (windowY X ε / 2) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i12 : IntervalIntegrable F volume (3 * windowY X ε / 8) (7 * windowY X ε / 16) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have i123 : IntervalIntegrable F volume (3 * windowY X ε / 8) (15 * windowY X ε / 32) :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have e12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e23 := intervalIntegral.integral_add_adjacent_intervals i2 i3
  have e123 := intervalIntegral.integral_add_adjacent_intervals i12 i3
  have e1234 := intervalIntegral.integral_add_adjacent_intervals i123 i4
  have hglue : (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), F t) =
      (∫ t in (3 * windowY X ε / 8)..(13 * windowY X ε / 32), F t) +
      (∫ t in (13 * windowY X ε / 32)..(7 * windowY X ε / 16), F t) +
      (∫ t in (7 * windowY X ε / 16)..(15 * windowY X ε / 32), F t) +
      (∫ t in (15 * windowY X ε / 32)..(windowY X ε / 2), F t) := by
    rw [eq_comm, e12, e123, e1234]
  change (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2), F t) ≤
    (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [hglue]
  have hk : (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A =
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by ring
  rw [hk]
  linarith

end LeanLab.KumchevLiu2007.Eq33RouteD.S3Quarters
