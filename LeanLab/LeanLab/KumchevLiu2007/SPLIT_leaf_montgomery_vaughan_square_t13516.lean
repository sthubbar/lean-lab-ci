import LeanLab.KumchevLiu2007.DecompF13516

/-!
SPLIT decomposition for `leaf_montgomery_vaughan_square_t13516` in
`KumchevLiu2007.DecompF13516.lean`.
Splits the Montgomery-Vaughan square moment bound into the band-to-interval
integral comparison, the general logarithmic polynomial mean-square estimate,
the character coefficient norm-sum bound, the support cardinality and support
range bounds, and the final elementary arithmetic domination estimate.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the Montgomery-Vaughan square estimate.
The frequency band is contained in the symmetric interval, so the square
moment integral over the band is at most the square moment integral over the
interval `Icc (-(2 * T)) (2 * T)` for any coefficient function. -/
theorem leaf_mv_band_subset_integral_t13516 (a T : ℝ) (hT : 0 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S c t‖ ^ 2) ≤
    (∫ t in Set.Icc (-(2 * T)) (2 * T), ‖logPolynomial S c t‖ ^ 2) := by
  sorry

/-- LEAF. Step 2 of the Montgomery-Vaughan square estimate.
General mean-square bound for a logarithmic polynomial whose support lies in
`{1, ..., N}`: the integral over `Icc (-R) R` of the squared norm is at most
`2 * (R + N)` times the coefficient squared-norm sum. -/
theorem leaf_mv_mean_square_t13516 (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + (N : ℝ)) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  sorry

/-- LEAF. Step 3 of the Montgomery-Vaughan square estimate.
The squared norms of a Dirichlet character summed over any finite set of
natural numbers are at most the cardinality of the set. -/
theorem leaf_mv_coeff_sum_le_card_t13516 (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    (∑ p ∈ S, ‖χ p‖ ^ 2) ≤ (S.card : ℝ) := by
  sorry

/-- LEAF. Step 4 of the Montgomery-Vaughan square estimate.
Eventually the prime support `factorSupport (Real.sqrt Y) z0` has cardinality
at most `Y ^ (1 / 4) * P ^ 2`, where `P = Real.log X ^ B` and
`z0 = Task506b.z0 X B ε`. -/
theorem leaf_mv_support_card_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (S.card : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  sorry

/-- LEAF. Step 5 of the Montgomery-Vaughan square estimate.
Eventually the natural number `N = floor (Real.sqrt Y)` is positive. -/
theorem leaf_mv_support_N_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      0 < ⌊Real.sqrt Y⌋₊ := by
  sorry

/-- LEAF. Step 6 of the Montgomery-Vaughan square estimate.
Eventually every prime in the support lies between `1` and
`N = floor (Real.sqrt Y)`. -/
theorem leaf_mv_support_subset_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Real.sqrt Y⌋₊
      ∀ p ∈ S, 1 ≤ p ∧ p ≤ N := by
  sorry

/-- LEAF. Step 7 of the Montgomery-Vaughan square estimate.
The elementary eventual arithmetic domination: with `Y`, `P`, `T` and `N` as
in the statement, eventually
`2 * (2 * T + N) * (Y ^ (1 / 4) * P ^ 2) ≤ Y * P ^ (-6)`. -/
theorem leaf_mv_arithmetic_budget_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let N := ⌊Real.sqrt Y⌋₊
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤
        Y * P ^ (-6 : ℤ) := by
  sorry

/-- Assembly theorem: Montgomery-Vaughan square moment bound proved from the
seven LEAF lemmas above with no `sorry`. -/
theorem leaf_montgomery_vaughan_square_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  filter_upwards [leaf_mv_support_N_pos_t13516 B ε hB hB' hε,
    leaf_mv_support_subset_t13516 B ε hB hB' hε,
    leaf_mv_support_card_t13516 B ε hB hB' hε,
    leaf_mv_arithmetic_budget_t13516 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ)] with X hN hsub hcard hbudget hX
  dsimp only at hN hsub hcard hbudget ⊢
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let N := ⌊Real.sqrt Y⌋₊
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP0 : 0 ≤ P := Real.rpow_nonneg (Real.log_nonneg hX) B
  have hT0 : 0 ≤ T := by
    dsimp [T, highCutoff]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg Y) (sq_nonneg P))
        (Real.rpow_pos_of_pos hYpos _).le) (sq_nonneg P)
  have hband := leaf_mv_band_subset_integral_t13516 (P ^ (64 : ℕ) / 2) T hT0 S
    (fun p => χ p)
  have hmvt := leaf_mv_mean_square_t13516 S (fun p => χ p) N hN
    (fun p hp => hsub p hp) (2 * T) (by linarith)
  have hcoeff := leaf_mv_coeff_sum_le_card_t13516 q hq χ S
  have hfactor_nonneg : 0 ≤ 2 * (2 * T + (N : ℝ)) := by positivity
  have hsum_nonneg : 0 ≤ ∑ p ∈ S, ‖χ p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmvt2 :
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    calc
      (∫ t in Set.Icc (-(2 * T)) (2 * T),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
          ≤ 2 * (2 * T + (N : ℝ)) * (∑ p ∈ S, ‖χ p‖ ^ 2) := hmvt
      _ ≤ 2 * (2 * T + (N : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcoeff hfactor_nonneg
      _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
            mul_le_mul_of_nonneg_left hcard hfactor_nonneg
  calc
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 2)
        ≤ (∫ t in Set.Icc (-(2 * T)) (2 * T),
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) := hband
    _ ≤ 2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hmvt2
    _ ≤ Y * P ^ (-6 : ℤ) := hbudget

end

end LeanLab.KumchevLiu2007.BlockSplit628
