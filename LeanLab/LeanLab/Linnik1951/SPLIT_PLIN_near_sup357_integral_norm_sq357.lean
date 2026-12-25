import Mathlib

open MeasureTheory intervalIntegral Set

/-- The target `near_sup357_integral_norm_sq357` of
`SPLIT_near_sup357_local_variation357` is false as stated: it has no integrability hypothesis, and
the Bochner integral of a non integrable function is zero. The witness `g t = t ^ (-2/3)` is
interval integrable on `[0,1]` but `‖g‖ ^ 2 = t ^ (-4/3)` is not. -/
theorem not_near_sup357_integral_norm_sq357_plin :
    ¬ (∀ (g : ℝ → ℂ) {α : ℝ}, 0 ≤ α →
      ‖∫ β in (0 : ℝ)..α, g β‖ ^ 2 ≤ α * ∫ β in (0 : ℝ)..α, ‖g β‖ ^ 2) := by
  intro h
  set f : ℝ → ℝ := fun t => t ^ (-(2 / 3 : ℝ)) with hf
  have hint : IntervalIntegrable f volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : 0 < ∫ t in (0:ℝ)..1, f t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun t ht => Real.rpow_pos_of_pos ht.1 _) zero_lt_one
  have hsq : ∀ t ∈ Ioo (0:ℝ) 1, ‖((f t : ℝ) : ℂ)‖ ^ 2 = t ^ (-(4 / 3 : ℝ)) := by
    intro t ht
    have h0 : 0 ≤ f t := (Real.rpow_pos_of_pos ht.1 _).le
    rw [Complex.norm_real, Real.norm_of_nonneg h0, hf]
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  have hnint : ¬ IntervalIntegrable (fun t : ℝ => ‖((f t : ℝ) : ℂ)‖ ^ 2) volume 0 1 := by
    intro hh
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-(4 / 3 : ℝ))) (Ioo 0 1) :=
      hh.congr_fun (fun t ht => hsq t ht) measurableSet_Ioo
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(4/3:ℝ)) (t := 1)
      zero_lt_one).1 h2
    norm_num at this
  have h1 := h (fun t => ((f t : ℝ) : ℂ)) (α := 1) zero_le_one
  rw [intervalIntegral.integral_undef hnint, intervalIntegral.integral_ofReal,
    Complex.norm_real, mul_zero, Real.norm_of_nonneg hpos.le] at h1
  nlinarith

#print axioms not_near_sup357_integral_norm_sq357_plin
