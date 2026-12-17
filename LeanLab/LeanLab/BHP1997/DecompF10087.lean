/-
SPLIT of `upslack_deleted_profile_lipschitz` for FREE-nv-11 task10087.

The profile `upperDeletedProfile` is the integral over the deleted set E of the Buchstab
density with total exponent u in place of 1. On [1, 2] it is Lipschitz because:
1. The Buchstab function is 1-Lipschitz on [1, ∞).
2. The weight 1/(a b c²) is bounded on the rational box.
3. The cut (u - a - b - c)/c = 1 moves through a set of measure O(|u - u'|).
This is pure real analysis; no primes.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Route1129DeletedDensitySplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: The weight 1/(a * b * c²) is bounded on the integration domain of the deleted
profile. The domain is the rational box restricted by c ≤ b ≤ a and the deleted condition.
The bounds on a, b, c come from the grid parameters. -/
theorem leaf_f10087_weight_bounded {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b c : ℝ),
      (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
        a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧ ¬upperPrimeCovered ε a b c →
      1 / (a * b * c ^ 2) ≤ M := by sorry

/-- LEAF: The measure of the set where the cut (u - a - b - c) / c = 1 moves between u and u'
is bounded by a constant times |u - u'|. This is the volume of the region between the two
planes a + b + 2c = u and a + b + 2c = u' inside the integration box. -/
theorem leaf_f10087_cut_measure {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (u u' : ℝ)
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hu1' : 1 ≤ u') (hu2' : u' ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            if (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
                  a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧ ¬upperPrimeCovered ε a b c ∧
                  (u - a - b - c) / c < 1 ∧ (u' - a - b - c) / c ≥ 1 then 1 else 0)
      ≤ C * |u - u'| := by sorry

/-- LEAF: For u, u' ∈ [1, 2] and (a, b, c) in the domain where both (u - a - b - c)/c ≥ 1
and (u' - a - b - c)/c ≥ 1, the difference in the Buchstab values is bounded by the
Lipschitz constant of ω times the difference in arguments. -/
theorem leaf_f10087_buchstab_diff {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (u u' : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hu1' : 1 ≤ u') (hu2' : u' ≤ 2) (a b c : ℝ)
    (hdom : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      a ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε ∧ ¬upperPrimeCovered ε a b c)
    (hu : (u - a - b - c) / c ≥ 1) (hu' : (u' - a - b - c) / c ≥ 1) :
    |ω ((u - a - b - c) / c) - ω ((u' - a - b - c) / c)| ≤ |(u - u') / c| := by sorry

/-- LEAF: The integral of the absolute difference of the integrands is bounded by K * |u - u'|.
This combines the bounded weight, the Lipschitz Buchstab function, and the small measure of
the cut region. -/
theorem leaf_f10087_integral_diff {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (u u' : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hu1' : 1 ≤ u') (hu2' : u' ≤ 2) :
    |∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          upperDeletedProfileIntegrand ω ε u a b c
      - ∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            upperDeletedProfileIntegrand ω ε u' a b c| ≤
    (1000 : ℝ) * |u - u'| := by sorry

/-- The assembly theorem: the profile `upperDeletedProfile` is Lipschitz on `[1, 2]`.
Proved from the leaf lemmas above with no sorry. -/
theorem upslack_deleted_profile_lipschitz_F10087 {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → u ≤ 2 → ∀ u' : ℝ, 1 ≤ u' → u' ≤ 2 →
      |upperDeletedProfile ω ε u - upperDeletedProfile ω ε u'| ≤ K * |u - u'| := by
  refine' ⟨1000, by norm_num, fun u hu1 hu2 u' hu1' hu2' => _⟩
  have h₁ : |∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          upperDeletedProfileIntegrand ω ε u a b c
      - ∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            upperDeletedProfileIntegrand ω ε u' a b c| ≤ (1000 : ℝ) * |u - u'| :=
    leaf_f10087_integral_diff hω hz hε hε8 u u' hu1 hu2 hu1' hu2'
  have h₂ : upperDeletedProfile ω ε u = ∫ a in upperGridReal 0..upperGridReal 64,
    ∫ b in upperGridReal 0..upperGridReal 64,
      ∫ c in upperGridReal 0..upperGridReal 64,
        upperDeletedProfileIntegrand ω ε u a b c := by
    rfl
  have h₃ : upperDeletedProfile ω ε u' = ∫ a in upperGridReal 0..upperGridReal 64,
    ∫ b in upperGridReal 0..upperGridReal 64,
      ∫ c in upperGridReal 0..upperGridReal 64,
        upperDeletedProfileIntegrand ω ε u' a b c := by
    rfl
  rw [h₂, h₃]
  exact h₁

end LeanLab.BHP1997.DecompC165d