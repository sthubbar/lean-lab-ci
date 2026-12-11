/-
Proof of the MEDIUM LEAF `leaf118TwoPS_integral_eval`, Split118SieveTwoPrimeSum.lean, P0044,
Cai 2002 page 604, display 4.13: the double integral over 1/11 <= alpha <= 1/3.29,
1/3.29 <= beta <= (1 - alpha)/2 of 1/(alpha beta (1 - alpha - beta)) equals the integral of
log(2.29 - 3.29/(s + 1))/s from 2.29 to 10. ROUTE BURST burst-20261210, session S3, KEEP GOING
on target Cai2002, part p2 of claude/Cai2002-S3-b1210-ps.

* PROVED `cai413_inner`: the inner integral is log(3.29 (1 - alpha) - 1)/(alpha (1 - alpha)), by
  the antiderivative (log beta - log(1 - alpha - beta))/(alpha (1 - alpha)).
* PROVED `cai413_outer`: the substitution alpha = 1/(s + 1).
* PROVED `leaf118TwoPS_integral_eval_proved`: the exact type of `leaf118TwoPS_integral_eval`.

The two identities were written by workflow subagents and checked by the Lean kernel here.
No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoPrimeSum

open Real intervalIntegral MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

/-- Cai 2002 display 4.13, the inner integral by partial fractions in beta. -/
theorem cai413_inner (α : ℝ) (h1 : 1 / 11 ≤ α) (h2 : α ≤ 1 / 3.29) :
    (∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2), 1 / (α * β * (1 - α - β))) =
      Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)) := by
  have hα : 0 < α := by linarith
  have hc : 0 < 1 - α := by norm_num at h2 ⊢; linarith
  have hab : (1 / 3.29 : ℝ) ≤ (1 - α) / 2 := by norm_num at h2 ⊢; linarith
  have key : ∀ x ∈ Set.uIcc (1 / 3.29 : ℝ) ((1 - α) / 2),
      0 < x ∧ 0 < 1 - α - x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    obtain ⟨hx1, hx2⟩ := hx
    constructor
    · have : (0:ℝ) < 1 / 3.29 := by norm_num
      linarith
    · linarith
  have hderiv : ∀ x ∈ Set.uIcc (1 / 3.29 : ℝ) ((1 - α) / 2),
      HasDerivAt (fun β => (Real.log β - Real.log (1 - α - β)) / (α * (1 - α)))
        (1 / (α * x * (1 - α - x))) x := by
    intro x hx
    obtain ⟨hx0, hy0⟩ := key x hx
    have h1' := Real.hasDerivAt_log hx0.ne'
    have h2' : HasDerivAt (fun β => 1 - α - β) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 - α)
    have h3 := h2'.log hy0.ne'
    have h4 := (h1'.sub h3).div_const (α * (1 - α))
    convert h4 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun x => 1 / (α * x * (1 - α - x)))
      (Set.uIcc (1 / 3.29 : ℝ) ((1 - α) / 2)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    obtain ⟨hx0, hy0⟩ := key x hx
    positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have e1 : 1 - α - (1 - α) / 2 = (1 - α) / 2 := by ring
  have hpos : 0 < 1 - α - 1 / 3.29 := by norm_num at h2 ⊢; linarith
  have e2 : Real.log (3.29 * (1 - α) - 1) =
      Real.log (1 - α - 1 / 3.29) - Real.log (1 / 3.29) := by
    rw [← Real.log_div hpos.ne' (by norm_num)]
    congr 1
    field_simp
  simp only [e1, sub_self, zero_div]
  rw [e2]
  ring

/-- Continuity of the Cai 4.13 outer integrand on (0, 1/3). -/
lemma cai413_cont :
    ContinuousOn (fun α : ℝ => Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)))
      (Set.Ioo 0 (1 / 3)) := by
  apply ContinuousOn.div
  · apply ContinuousOn.log (by fun_prop)
    intro x hx; obtain ⟨h1, h2⟩ := hx; nlinarith
  · fun_prop
  · intro x hx; obtain ⟨h1, h2⟩ := hx
    exact mul_ne_zero (ne_of_gt h1) (by linarith)

/-- Cai 2002 display 4.13, the outer substitution s = (1 - α)/α. -/
theorem cai413_outer :
    (∫ α in (1 / 11 : ℝ)..(1 / 3.29), Real.log (3.29 * (1 - α) - 1) / (α * (1 - α))) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  set g : ℝ → ℝ := fun α => Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)) with hg
  have hu : Set.uIcc (2.29 : ℝ) 10 = Set.Icc 2.29 10 := Set.uIcc_of_le (by norm_num)
  have key := integral_comp_mul_deriv' (a := (2.29 : ℝ)) (b := 10) (g := g)
    (f := fun s => 1 / (s + 1)) (f' := fun s => -1 / (s + 1) ^ 2)
    (by
      intro x hx; rw [hu] at hx; obtain ⟨h1, h2⟩ := hx
      have hx0 : x + 1 ≠ 0 := by linarith
      have := ((hasDerivAt_id x).add_const 1).inv hx0
      convert this using 1
      · ext y; simp [one_div]
      · simp)
    (by
      rw [hu]; apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; obtain ⟨h1, h2⟩ := hx; positivity)
    (by
      apply cai413_cont.mono
      rintro _ ⟨x, hx, rfl⟩; rw [hu] at hx; obtain ⟨h1, h2⟩ := hx
      constructor
      · positivity
      · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have e1 : (1 : ℝ) / (2.29 + 1) = 1 / 3.29 := by norm_num
  have e2 : (1 : ℝ) / (10 + 1) = 1 / 11 := by norm_num
  simp only [e1, e2] at key
  rw [integral_symm, ← key, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs; rw [hu] at hs; obtain ⟨h1, h2⟩ := hs
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  simp only [Function.comp, hg]
  have harg : 3.29 * (1 - 1 / (s + 1)) - 1 = 2.29 - 3.29 / (s + 1) := by
    field_simp; ring
  rw [harg]
  generalize Real.log (2.29 - 3.29 / (s + 1)) = L
  field_simp
  rw [add_sub_cancel_right, mul_div_assoc, div_self hs0, mul_one]

/-- The exact type of `leaf118TwoPS_integral_eval`, Cai 2002 display 4.13: the inner integral
`cai413_inner` at each alpha of the range, then the substitution `cai413_outer`. -/
theorem leaf118TwoPS_integral_eval_proved : type_of% @leaf118TwoPS_integral_eval := by
  rw [← cai413_outer]
  apply intervalIntegral.integral_congr
  intro α hα
  rw [Set.uIcc_of_le (by norm_num)] at hα
  exact cai413_inner α hα.1 hα.2

/-- The exact type of `leaf118TwoH_prime_sum` from the HARD cited PNT LEAF
`leaf118TwoPS_pnt_double_sum` and the PROVED evaluation. CONDITIONAL ON the PNT LEAF only. -/
theorem leaf118TwoH_prime_sum_of_pnt : type_of% @leaf118TwoH_prime_sum := by
  intro δ hδ
  obtain ⟨N0, h⟩ := leaf118TwoPS_pnt_double_sum δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have := h N hN
  rwa [leaf118TwoPS_integral_eval_proved] at this

#print axioms cai413_inner
#print axioms cai413_outer
#print axioms leaf118TwoPS_integral_eval_proved
#print axioms leaf118TwoH_prime_sum_of_pnt

end LeanLab.Cai2002
