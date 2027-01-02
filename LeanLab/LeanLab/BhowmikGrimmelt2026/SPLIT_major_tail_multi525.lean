/-
RETIRED SPLIT of major_tail_multi525 of Decomp525a, 2027-01-01.

The parent major_tail_multi525 is unchanged and stays one open statement in Decomp525a.
This file used to derive it from a pointwise leaf, multi_tail_pointwise525, which bounded
the selected central transform minus the full transform by a constant times eta squared on
every major arc, under the scale condition ten R squared at most eta X alone. That leaf is
FALSE. Witness: theta one quarter, X = R^4, eta = 10 / R^2, alpha = 1 / R, and a smooth
plateau weight G equal to 4/9 on the interval from minus 9/8 to 9/8 up to a narrow
smoothing. The difference tends to minus the sum of 2 G^(10) and G^(10 j) over j at least
two, about -0.0246, while eta squared tends to zero. The direct sums at R = 10, 20 and 40
give -0.02460 each time. The leaf and the assembly that called it are removed.

What P0029 page 26 display 7.5 prints on the major arcs carries a second error term, R^2
times (eta X / R^2) to the power minus A. With that term the pointwise comparison is true
and is proved below as multi_tail_pointwise_remainder525.

Kept from the old split: the smoothed family mean square for an arbitrary measurable bounded
multiplier, with the fifth power of the logarithm, proved from smoothed_family_bound261.

QUESTION on the parent. Page 27 drops the second error term, which is harmless at the eta of
display 7.9, a small negative power of X, and not at the smallest eta allowed. Display 7.8
also allows R^(-1) + X^(-2/5) next to eta^4; the parent does not.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp525a
import LeanLab.BhowmikGrimmelt2026.Lemma72Proof
import LeanLab.BhowmikGrimmelt2026.TailObstruction261

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

attribute [local instance] Classical.propDecidable

/-! ## The two estimates -/

/-- The comparison of the two transforms on a major arc, with the error that P0029 page 26
display 7.5 prints. For a major weight G, a positive theta and a positive A, one nonnegative
constant bounds the distance between the selected central transform and the full transform by
the constant times eta squared plus R squared times eta X over R squared to the power minus
A, at every point of the unit interval on a major arc of scale R equal to X to the theta. It
replaces the false leaf multi_tail_pointwise525, which had no second term. -/
theorem multi_tail_pointwise_remainder525 {G : ℝ → ℝ} (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → 10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, MajorArc X ((X : ℝ) ^ ϑ) α →
      ‖nearTransform525 G X ((X : ℝ) ^ ϑ) η α -
        bRhat G ((X : ℝ) ^ ϑ) (fun q => η * X * q / (X : ℝ) ^ ϑ) α‖ ≤
        D * (η ^ 2 + ((X : ℝ) ^ ϑ) ^ 2 * (η * X / ((X : ℝ) ^ ϑ) ^ 2) ^ (-A)) := by
  obtain ⟨D₀, hD₀, hnear⟩ := nearTransform_bound525 hG hϑ
  obtain ⟨C₀, hlem⟩ := lemma72 G hG A hA
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCge : C₀ ≤ C := le_max_left _ _
  refine ⟨D₀ + C, by positivity, ?_⟩
  intro X hX hR η hη hη1 hscale α hα hmaj
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hR1 : (1 : ℝ) ≤ (X : ℝ) ^ ϑ := le_trans (by norm_num : (1 : ℝ) ≤ 2) hR
  have hn := hnear X hX η hη hη1 hscale α hα hmaj
  have hb := (hlem X ((X : ℝ) ^ ϑ) η hR1 hη hη1 hscale α).1 hmaj
  set near := nearTransform525 G X ((X : ℝ) ^ ϑ) η α
  set full := bRhat G ((X : ℝ) ^ ϑ) (fun q => η * X * q / (X : ℝ) ^ ϑ) α
  set E : ℝ := ((X : ℝ) ^ ϑ) ^ 2 * (η * X / ((X : ℝ) ^ ϑ) ^ 2) ^ (-A)
  have hE : 0 ≤ E := by positivity
  have hdiff : near - full = (near - 1) - (full - 1) := by ring
  have hn' : ‖near - 1‖ ≤ D₀ * η ^ 2 := by simpa [near, norm_sub_rev] using hn
  have hb' : ‖full - 1‖ ≤ C * (η ^ 2 + E) := by
    simpa [full, E] using
      hb.trans (mul_le_mul_of_nonneg_right hCge (by positivity))
  calc
    ‖near - full‖ = ‖(near - 1) - (full - 1)‖ := by rw [hdiff]
    _ ≤ ‖near - 1‖ + ‖full - 1‖ := norm_sub_le _ _
    _ ≤ D₀ * η ^ 2 + C * (η ^ 2 + E) := add_le_add hn' hb'
    _ ≤ (D₀ + C) * (η ^ 2 + E) := by nlinarith [mul_nonneg hD₀ hE]

/-- PROVED from smoothed_family_bound261 and log_le_sixteen_log5_525.
The smoothed family mean square with the fifth power of the logarithm.

For an admissible phi, one nonnegative constant bounds the sum over N up to X of
the squared coefficient of the smoothed square times an arbitrary measurable
multiplier by the constant times the square of the multiplier bound, X cubed and
the fifth power of log X, for every X at least two. The multiplier is not
assumed to be continuous and no scale condition enters, so the estimate is the
power five form of the family bound used for every coefficient family of this
page. -/
theorem multi_tail_family525 {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ B : ℝ, 0 ≤ B →
      ∀ W : ℝ → ℂ, Measurable W → (∀ α, ‖W α‖ ≤ B) →
      ∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * W α * ee (-(N * α))‖ ^ 2 ≤
        C * B ^ 2 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨C, hC, hfamily⟩ := smoothed_family_bound261 hϕ
  refine ⟨16 * C, by positivity, ?_⟩
  intro X hX B hB W hW hWB
  calc
    _ ≤ C * B ^ 2 * (X : ℝ) ^ 3 * Real.log X := hfamily X hX W hW B hB hWB
    _ ≤ C * B ^ 2 * (X : ℝ) ^ 3 * (16 * Real.log X ^ 5) :=
      mul_le_mul_of_nonneg_left (log_le_sixteen_log5_525 hX) (by positivity)
    _ = _ := by ring

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.multi_tail_pointwise_remainder525
#print axioms LeanLab.BhowmikGrimmelt2026.multi_tail_family525
