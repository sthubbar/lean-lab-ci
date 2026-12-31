import LeanLab.KumchevLiu2007.DecompF13516

/-!
SPLIT decomposition for `leaf_combine_L4_bound_t13516` in
`KumchevLiu2007.DecompF13516.lean`.
The fourth moment integral over the frequency band is compared with the
integral over the symmetric interval, bounded by the mean value estimate for
the square of the prime factor polynomial, then by the prime support count
and the elementary length comparison, and finally by the arithmetic budget
when `0 < B < 1 / 10`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the small-exponent fourth moment combine step.
The frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` is contained in the symmetric
interval `Icc (-(2 * T')) (2 * T')`, so the fourth moment integral over the
band is at most the integral over the symmetric interval for the prime
factor support and any coefficient function. -/
theorem leaf_combine_band_subset_integral_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (c : ℕ → ℂ),
        (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
          ‖logPolynomial S c t‖ ^ 4) ≤
        (∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S c t‖ ^ 4) := by
  sorry

/-- LEAF. Step 2 of the small-exponent fourth moment combine step.
The mean value bound for the square of the prime factor polynomial on the
symmetric interval `Icc (-(2 * T')) (2 * T')`: for any coefficient function
`c` bounded in norm by one on the support `S`, the fourth moment integral is
at most `4 * (2 * T' + N ^ 2) * S.card ^ 2`, where `N = floor M` and
`M = Y ^ (1 / 4) * P ^ 2`. -/
theorem leaf_combine_mvt_fourth_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let N := ⌊Y ^ (1 / 4 : ℝ) * P ^ 2⌋₊
      ∀ (c : ℕ → ℂ), (∀ p ∈ S, ‖c p‖ ≤ 1) →
        (∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S c t‖ ^ 4) ≤
          4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  sorry

/-- LEAF. Step 3 of the small-exponent fourth moment combine step.
The prime counting bound for the prime factor support when `0 < B < 1 / 10`:
eventually the number of primes in `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)`
is at most `40 * M / Real.log X`, where `M = Y ^ (1 / 4) * P ^ 2`. -/
theorem leaf_combine_chebyshev_count_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ) ≤
        40 * M / Real.log X := by
  sorry

/-- LEAF. Step 4 of the small-exponent fourth moment combine step.
The elementary length comparison: eventually `2 * T' + N ^ 2 ≤ 2 * M ^ 2`,
where `M = Y ^ (1 / 4) * P ^ 2`, `N = floor M` and
`T' = highCutoff Y P * P ^ 2`. Uses only `N ≤ M` and the comparison between
the cutoff and `M ^ 2`. -/
theorem leaf_combine_length_comparison_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊M⌋₊
      2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
  sorry

/-- LEAF. Step 5 of the small-exponent fourth moment combine step.
The final arithmetic budget when `0 < B < 1 / 10`: eventually
`4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ)`,
which reduces to `12800 * P ^ 20 ≤ (Real.log X) ^ 2`. -/
theorem leaf_combine_arithmetic_budget_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- Assembly theorem: the small-exponent fourth moment combine step proved from
the five LEAF lemmas above with no `sorry`. -/
theorem leaf_combine_L4_bound_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [leaf_combine_band_subset_integral_t13516 B ε hB hB' hε,
    leaf_combine_mvt_fourth_t13516 B ε hB hB' hε,
    leaf_combine_chebyshev_count_t13516 B ε hB hB' hε,
    leaf_combine_length_comparison_t13516 B ε hB hB' hε,
    leaf_combine_arithmetic_budget_t13516 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hband hmv hcard hlen hbudget hX1 hlog1
  dsimp only at hband hmv hcard hlen hbudget
  intro Y P T' S q hq hqP χ hχ
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  let N := ⌊M⌋₊
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hT'nn : 0 ≤ T' := by
    show 0 ≤ highCutoff Y P * P ^ 2
    unfold highCutoff
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hPpos.le 2))
        (Real.rpow_pos_of_pos hYpos _).le)
      (pow_nonneg hPpos.le 2)
  have hfac : 0 ≤ 4 * (2 * T' + (N : ℝ) ^ 2) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith [hT'nn]
  have hcard' : (S.card : ℝ) ≤ 40 * M / Real.log X := hcard
  have hlen' : 2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := hlen
  have hbudget' : 4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤
      Y * P ^ (-12 : ℤ) := hbudget
  have hbandχ := hband (fun p => χ p)
  have hmvχ := hmv (fun p => χ p) (fun p _ => χ.norm_le_one _)
  have hSq : (S.card : ℝ) ^ 2 ≤ (40 * M / Real.log X) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 2
  have h40 : 0 ≤ (40 * M / Real.log X) ^ 2 := sq_nonneg _
  calc (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        ‖logPolynomial S (fun p => χ p) t‖ ^ 4)
      ≤ (∫ t in Set.Icc (-(2 * T')) (2 * T'),
          ‖logPolynomial S (fun p => χ p) t‖ ^ 4) := hbandχ
    _ ≤ 4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := hmvχ
    _ ≤ 4 * (2 * T' + (N : ℝ) ^ 2) * (40 * M / Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_left hSq hfac
    _ ≤ 4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlen' (by norm_num)) h40
    _ ≤ Y * P ^ (-12 : ℤ) := hbudget'

end

end LeanLab.KumchevLiu2007.BlockSplit628
