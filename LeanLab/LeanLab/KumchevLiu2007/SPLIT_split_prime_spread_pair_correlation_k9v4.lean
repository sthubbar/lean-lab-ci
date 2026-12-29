/-
Split of the spread prime root pair correlation statement into three leaves.
The spread root pair sum is partitioned by the size of the root gap at the
one quarter power and the one third power of the window, and each regime
satisfies the same bound with its own constant. The assembly adds the three
constants and takes the minimum of the three saving exponents.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF: the spread pair sum restricted to the near regime, where the root gap is above the one sixth power threshold and at most the one quarter power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_near (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: the spread pair sum restricted to the middle regime, where the root gap is above the one quarter power and at most the one third power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_mid (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: the spread pair sum restricted to the far regime, where the root gap is above the one third power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_far (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry


/-- The spread prime root pair correlation statement assembled from the three
regime leaves. -/
theorem split_prime_spread_pair_correlation_k9v4_split (A : ℝ) (hA : 2 ≤ A) :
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
  classical
  obtain ⟨B₁, hB₁, hnear⟩ := split_spread_pair_correlation_k9v4_near A hA
  obtain ⟨B₂, hB₂, hmid⟩ := split_spread_pair_correlation_k9v4_mid A hA
  obtain ⟨B₃, hB₃, hfar⟩ := split_spread_pair_correlation_k9v4_far A hA
  refine ⟨max B₁ (max B₂ B₃), lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB2 : B₂ ≤ B :=
    (le_trans (le_max_left B₂ B₃) (le_max_right B₁ (max B₂ B₃))).trans hB
  have hB3 : B₃ ≤ B :=
    (le_trans (le_max_right B₂ B₃) (le_max_right B₁ (max B₂ B₃))).trans hB
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, hnear'⟩ := hnear B hB1 ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, hmid'⟩ := hmid B hB2 ε hεlo hεhi
  obtain ⟨η₃, hη₃, C₃, X₃, hC₃, hX₃, hfar'⟩ := hfar B hB3 ε hεlo hεhi
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃),
    C₁ + C₂ + C₃, max X₁ (max X₂ X₃),
    add_pos (add_pos hC₁ hC₂) hC₃,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hXone : (1 : ℝ) ≤ X := by
    have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ (le_trans (le_max_left _ _) hX)
    linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hx₂ : X₂ ≤ X :=
    (le_trans (le_max_left X₂ X₃) (le_max_right X₁ (max X₂ X₃))).trans hX
  have hx₃ : X₃ ≤ X :=
    (le_trans (le_max_right X₂ X₃) (le_max_right X₁ (max X₂ X₃))).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ (min η₂ η₃)]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ (min η₂ η₃), min_le_left η₂ η₃]))
  have hθ₃ : H < windowY X ε ^ (2 / 3 + η₃) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ (min η₂ η₃), min_le_right η₂ η₃]))
  have h₁ := hnear' X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h₂ := hmid' X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  have h₃ := hfar' X H hx₃ hlow hHX hHY hH718 hshort hθ₃
  have hpq : windowY X ε ^ (1 / 6 : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYone (by norm_num)
  have hqp : windowY X ε ^ (1 / 4 : ℝ) ≤ windowY X ε ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYone (by norm_num)
  have hsplit : ∀ m r : ℕ,
      (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0) =
      (((if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0) +
      (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0)) +
      (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0)) := by
    intro m r
    by_cases h1 : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)|
    · by_cases h2 : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)
      · have h3 : ¬ windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr h2
        have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
            |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => h3 hh.1
        have h4 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h2 hqp)
        rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right hm, ite_eq_right h4]
        ring
      · have h2' : windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge h2
        by_cases h3 : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)
        · have h4 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr h3
          have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h2 hh.2
          rw [ite_eq_left h1, ite_eq_right hn, ite_eq_left ⟨h2', h3⟩, ite_eq_right h4]
          ring
        · have h3' : windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge h3
          have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h2 hh.2
          have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => h3 hh.2
          rw [ite_eq_left h1, ite_eq_right hn, ite_eq_right hm, ite_eq_left h3']
          ring
    · have h1' : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) := le_of_not_gt h1
      have hq : ¬ windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h1' hpq)
      have hp : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h1' (le_trans hpq hqp))
      have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h1 hh.1
      have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => hq hh.1
      rw [ite_eq_right h1, ite_eq_right hn, ite_eq_right hm, ite_eq_right hp]
      ring
  have hsum :
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) =
      ((      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) +
       (      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0))) +
       (      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) := by
    rw [show
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) =
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (((if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0) +
          (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) +
          (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0))) from
      Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun r _ => hsplit m r]
    simp only [Finset.sum_add_distrib]
  rw [hsum]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₃ * H * windowY X ε / Real.log X ^ (3 * A) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = (C₁ + C₂ + C₃) * H * windowY X ε / Real.log X ^ (3 * A) := by ring


end
end LeanLab.KumchevLiu2007.Recut932
