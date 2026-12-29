/-
Split of the prime rough root correlation sealed in
LeanLab.KumchevLiu2007.Recut932_SPLIT_low_H_residue_below_theta_leaves.

The signed correlation of distinct prime rough roots is the prime half of the
off diagonal of the translated minor coefficients. The proof keeps the same
quantifier shape as that statement and divides the root pairs into two
regimes by the gap between the two roots:

  * `split_prime_pair_reorder_k9v4`: the definition of the off diagonal regrouped
    as an ordered sum over distinct root pairs, then recollected under the
    real part. A pure reindexing.
  * `split_prime_close_pair_correlation_k9v4`: the close regime, pairs whose
    members differ by at most the window raised to the one sixth power.
  * `split_prime_spread_pair_correlation_k9v4`: the spread regime, pairs whose
    members differ by more than that threshold.

The assembly `prime_root_correlation_split` regroups by pairs, splits each
pair by the threshold, applies the two correlation leaves and takes the sum
of the two constants and the smaller saving exponent.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Recut932_SPLIT_low_H_residue_below_theta_leaves

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF: the off diagonal written as an ordered sum over distinct prime
rough roots. Interchange the finite sum over the translate integers with the
finite sum over the roots and over the squared-root shifts, then recollect
under the real part. This is the regrouping step that turns the sealed
statement into a per-pair correlation bound. -/
theorem split_prime_pair_reorder_k9v4 (X H B ε : ℝ) :
    offDiagonal (intervalNumbers X H)
        ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime)
        (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  classical
  unfold offDiagonal
  simp only [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- LEAF: the signed correlation over the close prime root pairs, the regime
where the two members of a pair differ by at most the window raised to the one
sixth power and the quadratic phase oscillates slowly between them. One
estimate for this regime: the partial sum does not cancel between neighbouring
roots, and the saving comes from the minor arc coefficients of the prime sum. -/
theorem split_prime_close_pair_correlation_k9v4 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: the signed correlation over the spread prime root pairs, the regime
where the two members of a pair differ by more than the window raised to the
one sixth power and the quadratic phase oscillates between them. One estimate
for this regime: the separated frequencies give cancellation of the squared
root exponential sum against the minor arc coefficients of the prime sum. -/
theorem split_prime_spread_pair_correlation_k9v4 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- The sealed statement for the prime rough root correlation, proved from
the three leaves above with no sorry: regroup the off diagonal by root pairs,
split the pairs into the close and the spread regime at the window raised to
the one sixth power, apply the two correlation leaves, and take the sum of the
two constants with the smaller of the two saving exponents. -/
theorem prime_root_correlation_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime)
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, close₁⟩ := split_prime_close_pair_correlation_k9v4 A hA
  obtain ⟨B₂, hB₂, spread₁⟩ := split_prime_spread_pair_correlation_k9v4 A hA
  refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, close₂⟩ :=
    close₁ B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, spread₂⟩ :=
    spread₁ B ((le_max_right _ _).trans hB) ε hεlo hεhi
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, C₁ + C₂, max X₁ X₂, add_pos hC₁ hC₂,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ ((le_max_left X₁ X₂).trans hX)
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
  have hx₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ η₂]))
  have h1 := close₂ X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h2 := spread₂ X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  rw [split_prime_pair_reorder_k9v4 X H B ε]
  rw [show
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re) =
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          ((if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
            else 0) +
           (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
            else 0))) from
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by
        by_cases hcond : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ)
        · rw [ite_eq_left hcond, ite_eq_right (not_lt.mpr hcond), add_zero]
        · have hfar : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge hcond
          rw [ite_eq_right hcond, ite_eq_left hfar, zero_add]]
  simp only [Finset.sum_add_distrib]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) := add_le_add h1 h2
    _ = (C₁ + C₂) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end
end LeanLab.KumchevLiu2007.Recut932
