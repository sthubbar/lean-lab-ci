import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic
import LeanLab.LanguascoPintzZaccagnini2007.HuxleyEnvelope901

/-!
Huxley 1972 displays 1.9 and 1.10. Bounded heights and the final comparison.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Filter Real

/-- Huxley 1972 page 165, display 1.10, on a bounded height range.
Mathlib gives finiteness in a compact disk. The disk bounds the full multiplicity sum. -/
theorem huxley_display110_bounded_height901 (T₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T → T ≤ T₀ →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * log T ^ 44 := by
  classical
  let Z := ((isCompact_closedBall (0 : ℂ) (1 + T₀)).inter_riemannZetaZeros_finite).toFinset
  let M : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨M / log 2 ^ 44, by positivity, ?_⟩
  intro α T hα hα' hT hTT G hG
  have hsub : G ⊆ Z := by
    intro ρ hρ
    obtain ⟨hζ, hβ, hβ', hγ⟩ := hG ρ hρ
    simp only [Z, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]
    refine ⟨?_, hζ⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hρ0 : 0 ≤ ρ.re := by linarith
    calc
      ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + T₀ := add_le_add (by simpa [abs_of_nonneg hρ0] using hβ') (hγ.trans hTT)
  have hsum : (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro ρ _ _
      positivity)
  have hTexp : 1 ≤ T ^ (2 * (1 - α)) := by
    apply Real.one_le_rpow (by linarith)
    linarith
  have hlogs : log 2 ^ 44 ≤ log T ^ 44 :=
    pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) hT) _
  calc
    (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ M := hsum
    _ = M / log 2 ^ 44 * 1 * log 2 ^ 44 := by
      rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero _ hlog2.ne')]
    _ ≤ M / log 2 ^ 44 * T ^ (2 * (1 - α)) * log T ^ 44 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTexp (by positivity)) hlogs (by positivity)
        (by positivity)

#print axioms huxley_display110_bounded_height901

/-- Huxley 1972 pages 164 and 165. Display 1.9 implies display 1.10.
CONDITIONAL ON the uniform multiplicity bound of display 1.9 above a fixed height. -/
theorem huxley_display110_of_display19_901
    (h19 : ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧
      ∀ α T : ℝ, 3 / 4 ≤ α → α ≤ 1 → T₀ ≤ T →
        ∀ G : Finset ℂ,
          (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
          (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
            C * T ^ (3 * (1 - α) / (3 * α - 1)) * log T ^ 44) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * log T ^ 44 := by
  obtain ⟨C, T₀, hC, hT₀, hbound⟩ := h19
  obtain ⟨B, hB, hsmall⟩ := huxley_display110_bounded_height901 T₀
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
  intro α T hα hα' hT G hG
  rcases le_total T T₀ with hTT | hTT
  · exact (hsmall α T hα hα' hT hTT G hG).trans (by gcongr; exact le_max_right _ _)
  have hβ : 0 ≤ 1 - α := sub_nonneg.mpr hα'
  have he : 3 * (1 - α) / (3 * α - 1) ≤ 2 * (1 - α) := by
    apply (div_le_iff₀ (show 0 < 3 * α - 1 by linarith)).2
    nlinarith [mul_nonneg hβ (show 0 ≤ 6 * α - 5 by linarith)]
  refine (hbound α T (by linarith) hα' hTT G hG).trans ?_
  have hpow := rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith) he
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left _ _) hpow (by positivity) (hC.trans (le_max_left _ _)))
    (by positivity)

#print axioms huxley_display110_of_display19_901

/-- Huxley 1972 page 169. The class bound of display 5.8 and zero exclusion in
the strip of display 6.10 imply the full rectangle bound of display 1.10.
CONDITIONAL ON the class count at the scale of display 6.6 and eventual zero exclusion. -/
theorem huxley_display110_of_class_bound901
    (hclass : ∃ A T₀ : ℝ, 0 ≤ A ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 →
      exp 1 ≤ T → T₀ ≤ T → 32400 * log (log T) ≤ (1 - α) * log T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ A *
          ((T ^ (3 / (12 * α - 4))) ^ (4 * (1 - α)) * log T ^ 22
            + T ^ (3 * (1 - α) / (3 * α - 1)) * log T ^ 44
            + T ^ (4 * (1 - α) / (5 * α - 2)) * log T ^ 75))
    (hzero : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≤ T →
      32400 * log (log T) < (1 - ρ.re) * log T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * log T ^ 44 := by
  obtain ⟨A, T₀, hA, hcount⟩ := hclass
  obtain ⟨T₁, hno⟩ := eventually_atTop.mp hzero
  let B₀ := max T₀ (max T₁ (exp 1))
  obtain ⟨B, hB, hbounded⟩ := huxley_display110_bounded_height901 B₀
  let C := max B (3 * A)
  have hBC : B ≤ C := le_max_left _ _
  have hAC : 3 * A ≤ C := le_max_right _ _
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro α T hα hα' hT G hG
  rcases le_total T B₀ with hTB | hBT
  · exact (hbounded α T hα hα' hT hTB G hG).trans (by gcongr)
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hBT
  have hET : exp 1 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hBT)
  by_cases hgap : 32400 * log (log T) ≤ (1 - α) * log T
  · refine (hcount α T hα hα' hET hT₀ hgap G hG).trans ?_
    calc
      _ ≤ A * (3 * (T ^ (2 * (1 - α)) * log T ^ 44)) :=
        mul_le_mul_of_nonneg_left (huxley_display58_envelope901 hα hα' hET hgap) hA
      _ = (3 * A) * T ^ (2 * (1 - α)) * log T ^ 44 := by ring
      _ ≤ _ := by gcongr
  · have hT₁ : T₁ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hBT)
    have hg : G = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun ρ hρ => ?_
      obtain ⟨hζ, hlo, _, him⟩ := hG ρ hρ
      exact hgap ((hno T hT₁ ρ hζ him).le.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hlo _) (log_nonneg (by linarith))))
    rw [hg, sum_empty]
    positivity

#print axioms huxley_display110_of_class_bound901

end LeanLab.LPZ2007
