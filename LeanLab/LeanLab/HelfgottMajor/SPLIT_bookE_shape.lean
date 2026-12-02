import LeanLab.HelfgottMajor.SPLIT_bookE_hasDerivAt

/-!
Monotonicity and curvature of the book rate on the closed half line.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real Set

private theorem book_ups_pos (r : ℝ) : 0 < BookE.ups r := by
  unfold BookE.ups
  positivity

private theorem book_ups_identity (r : ℝ) :
    r ^ 2 = 4 * BookE.ups r ^ 2 * (BookE.ups r ^ 2 - 1) := by
  have hu : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  rw [hu]
  nlinarith only [sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)]

private theorem saddle_rate_ratio (r : ℝ) :
    (BookE.ups r - 1) / r = r / (4 * BookE.ups r ^ 2 * (BookE.ups r + 1)) := by
  by_cases h : r = 0
  · simp [h]
  have hu := book_ups_pos r
  field_simp
  nlinarith only [book_ups_identity r]

private theorem saddle_rate_continuous : Continuous BookE.E := by
  have hu : Continuous BookE.ups := by unfold BookE.ups; fun_prop
  have hv : Continuous (fun r => 1 / BookE.ups r) :=
    continuous_const.div hu (fun r => (book_ups_pos r).ne')
  have hdiv : Continuous (fun r => r / (4 * BookE.ups r ^ 2 * (BookE.ups r + 1))) :=
    continuous_id.div ((continuous_const.mul (hu.pow 2)).mul (hu.add continuous_const)) (by
      intro r
      have := book_ups_pos r
      positivity)
  have h : BookE.E = fun r => arccos (1 / BookE.ups r) / 2 -
      r / (4 * BookE.ups r ^ 2 * (BookE.ups r + 1)) := by
    funext r
    unfold BookE.E
    rw [saddle_rate_ratio]
  rw [h]
  exact ((continuous_arccos.comp hv).div_const 2).sub hdiv

private theorem mul_rate_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u => u * BookE.E u) (arccos (1 / BookE.ups r) / 2) r := by
  have hd := (hasDerivAt_id' r).mul (bookE_hasDerivAt hr)
  have h : 1 * BookE.E r + r * (1 / (4 * BookE.ups r ^ 2 * (BookE.ups r + 1))) =
      arccos (1 / BookE.ups r) / 2 := by
    rw [one_mul, ← div_eq_mul_one_div, ← saddle_rate_ratio]
    unfold BookE.E
    ring
  rw [h] at hd
  exact hd

/-- LEAF. Class MEDIUM. Helfgott Part IV page 417, Lemma 15.23.
The saddle rate is increasing and concave and its product with the
ratio is convex on the closed nonnegative half line. -/
theorem bookE_shape :
    MonotoneOn BookE.E (Ici (0 : ℝ)) ∧
    ConcaveOn ℝ (Ici (0 : ℝ)) BookE.E ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (fun r => r * BookE.E r) := by
  have hd : DifferentiableOn ℝ BookE.E (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx
    exact (bookE_hasDerivAt (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
  have hc := saddle_rate_continuous.continuousOn (s := Ici (0 : ℝ))
  have hm : MonotoneOn BookE.E (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc hd
    rw [interior_Ici]
    intro x hx
    rw [(bookE_hasDerivAt (mem_Ioi.mp hx)).deriv]
    have := book_ups_pos x
    positivity
  refine ⟨hm, ?_, ?_⟩
  · apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) hc hd
    rw [interior_Ici]
    intro a ha b hb hab
    have ha0 := mem_Ioi.mp ha
    have hb0 := mem_Ioi.mp hb
    have hua := book_ups_pos a
    have hub := book_ups_pos b
    have hu := S16EnvProof.ups_mono ha0.le hab
    rw [(bookE_hasDerivAt ha0).deriv, (bookE_hasDerivAt hb0).deriv]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
    · exact (continuous_id.mul saddle_rate_continuous).continuousOn
    · rw [interior_Ici]
      intro x hx
      exact (mul_rate_hasDerivAt (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha0 := mem_Ioi.mp ha
      have hb0 := mem_Ioi.mp hb
      have hu := S16EnvProof.ups_mono ha0.le hab
      rw [(mul_rate_hasDerivAt ha0).deriv, (mul_rate_hasDerivAt hb0).deriv]
      exact div_le_div_of_nonneg_right
        (arccos_le_arccos (one_div_le_one_div_of_le (book_ups_pos a) hu)) (by norm_num)

end LeanLab.HelfgottMajor
