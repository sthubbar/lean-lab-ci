import LeanLab.KumchevLiu2007.P09NonprincipalFactorFourthLeaves_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_factor_fourth_small_B_t372` of
KumchevLiu2007. The small-exponent fourth moment bound on the enlarged middle
band is cut into the Chebyshev count of the prime factor support, the
Montgomery-Vaughan fourth moment estimate on a symmetric frequency interval,
the inclusion of the band in that interval, the elementary comparison of the
band length with the squared support cutoff, and the final arithmetic budget.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. First step of `leaf_P09_factor_fourth_small_B_t372`: the Chebyshev
prime count bound for the prime factor support when `0 < B < 1 / 10`. With
`M = Y ^ (1 / 4) * P ^ 2`, eventually the number of primes in `factorSupport`
is at most `40 * M / Real.log X`. This uses Chebyshev's bound for the prime
counting function and the containment of the support below the cutoff `M`. -/
theorem leaf_P09_small_B_prime_count_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      ((factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)).card : ℝ) ≤
        40 * M / Real.log X := by
  sorry

/-- LEAF. Second step of `leaf_P09_factor_fourth_small_B_t372`: the
Montgomery-Vaughan mean value bound applied to the square of the prime
factor polynomial on the symmetric interval `[-2 * T', 2 * T']`. For every
coefficient function `c` bounded in norm by one on the support `S`, the
fourth moment integral over `Icc (-(2 * T')) (2 * T')` is at most
`4 * (2 * T' + N ^ 2) * S.card ^ 2`, where `N = floor M`. -/
theorem leaf_P09_small_B_mean_value_t372_x7k4 (B ε : ℝ)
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

/-- LEAF. Third step of `leaf_P09_factor_fourth_small_B_t372`: the frequency
band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` is contained in the symmetric interval
`Icc (-(2 * T')) (2 * T')`, so the fourth moment integral over the band is at
most the integral over the symmetric interval for the prime factor support
and any coefficient function. -/
theorem leaf_P09_small_B_band_inclusion_t372_x7k4 (B ε : ℝ)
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

/-- LEAF. Fourth step of `leaf_P09_factor_fourth_small_B_t372`: the elementary
length comparison for the enlarged cutoff. Eventually `2 * T' + N ^ 2` is at
most `2 * M ^ 2`, where `M = Y ^ (1 / 4) * P ^ 2`, `N = floor M` and
`T' = highCutoff Y P * P ^ 2`. This uses only `N ≤ M` and the comparison
between the cutoff and `M ^ 2`. -/
theorem leaf_P09_small_B_length_bound_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊M⌋₊
      2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
  sorry

/-- LEAF. Fifth step of `leaf_P09_factor_fourth_small_B_t372`: the final
arithmetic budget when `0 < B < 1 / 10`. Eventually the mean value bound with
the Chebyshev support count and `2 * T' + N ^ 2 ≤ 2 * M ^ 2` fits inside
`Y * P ^ (-12 : ℤ)`, which reduces to `12800 * P ^ 20 ≤ (Real.log X) ^ 2`. -/
theorem leaf_P09_small_B_budget_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- Assembly of `leaf_P09_factor_fourth_small_B_t372` from the five leaves.
The band integral is compared with the symmetric interval integral, bounded by
the mean value estimate, then by the Chebyshev support count and the length
comparison, and finally by the arithmetic budget. -/
theorem leaf_P09_factor_fourth_small_B_t372_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [leaf_P09_small_B_prime_count_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_mean_value_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_band_inclusion_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_length_bound_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_budget_t372_x7k4 B ε hB hB' hε,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hcard hmv hband hlen hbudget hX1 hlog1
  dsimp only at hcard hmv hband hlen hbudget
  intro Y P T' q hq hqP χ hχ
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  let N := ⌊M⌋₊
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hT'pos : 0 < T' := by
    dsimp only [T', highCutoff]
    exact mul_pos
      (div_pos (mul_pos (Real.sqrt_pos.mpr hYpos) (pow_pos hPpos 2))
        (Real.rpow_pos_of_pos hYpos _))
      (pow_pos hPpos 2)
  have hfac : 0 ≤ 4 * (2 * T' + (N : ℝ) ^ 2) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith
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
