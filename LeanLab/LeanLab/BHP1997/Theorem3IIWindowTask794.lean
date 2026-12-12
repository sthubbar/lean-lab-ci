/-
P0069 page 5. The measure bound for exceptional real windows in the
proof of Theorem 3 II follows from the centered mean square estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp132

namespace LeanLab.BHP1997.Theorem3IIWindow
open Classical MeasureTheory Set

/-- P0069 pages 4 and 5. On windows of length yQ over Y, a prime
minorant with the stated centered mean square leaves few real windows
below the threshold. CONDITIONAL on the centered mean square estimate. -/
theorem prime_window_exceptional_measure (S : Finset ℕ) (b : ℕ → ℝ)
    (hdom : ∀ m ∈ S, b m ≤ Decomp132.primeWeight m)
    {Y Q v u A C η : ℝ} (hY : 1 < Y) (hQ : 0 < Q) (hu : 0 ≤ u) (hv : u < v)
    (hms : ∫ y in Set.Icc Y ((1 + η) * Y),
      ((∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)), b m) -
        v * (y * (Q / Y)) / Real.log Y) ^ 2 ≤ C * Q ^ 2 * Y * Real.log Y ^ (-(A + 2))) :
    volume.real (Set.Icc Y ((1 + η) * Y) ∩ {y : ℝ |
      (∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
        Decomp132.primeWeight m) ≤ u * Q / Real.log Y}) ≤
      (C / (v - u) ^ 2) * Y * Real.log Y ^ (-A) := by
  let I := Set.Icc Y ((1 + η) * Y)
  let W := fun y : ℝ => S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y))
  let f := fun y : ℝ => ((∑ m ∈ W y, b m) - v * (y * (Q / Y)) / Real.log Y) ^ 2
  let L := Real.log Y
  have hL : 0 < L := Real.log_pos hY
  have hY₀ : 0 < Y := by linarith
  have hv₀ : 0 < v := hu.trans_lt hv
  have hf : Measurable f := by
    have hsum : Measurable (fun y : ℝ => ∑ m ∈ W y, b m) := by
      simp only [W, Finset.sum_filter]
      apply Finset.measurable_sum
      intro m _
      exact Measurable.ite ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const (Q / Y)))))
        measurable_const measurable_const
    exact (hsum.sub ((measurable_const.mul (measurable_id.mul_const (Q / Y))).div_const L)).pow_const 2
  have hI : volume I < ⊤ := isCompact_Icc.measure_lt_top
  have hfint : IntegrableOn f I := by
    refine IntegrableOn.of_bound hI hf.aestronglyMeasurable
      (((∑ m ∈ S, |b m|) + v * (((1 + η) * Y) * (Q / Y)) / L) ^ 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with y hy
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs ((∑ m ∈ W y, b m) - v * (y * (Q / Y)) / L)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hy₀ : 0 ≤ y := hY₀.le.trans hy.1
    have hcenter : 0 ≤ v * (y * (Q / Y)) / L := by positivity
    calc
      |(∑ m ∈ W y, b m) - v * (y * (Q / Y)) / L| ≤
        |∑ m ∈ W y, b m| + v * (y * (Q / Y)) / L := by
          simpa [abs_of_nonneg hcenter] using
            abs_sub_le (∑ m ∈ W y, b m) 0 (v * (y * (Q / Y)) / L)
      _ ≤ (∑ m ∈ S, |b m|) + v * (((1 + η) * Y) * (Q / Y)) / L := by
        apply add_le_add
        · exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun m _ _ => abs_nonneg _))
        · gcongr
          exact hy.2
  let d := (v - u) * Q / L
  have hd : 0 < d := by dsimp [d]; positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict I) (Filter.Eventually.of_forall (fun y => sq_nonneg _)) hfint (d ^ 2)
  change d ^ 2 * (volume.restrict I).real {y | d ^ 2 ≤ f y} ≤ _ at hmark
  rw [measureReal_def, Measure.restrict_apply (measurableSet_le measurable_const hf)] at hmark
  let D := {y : ℝ | d ^ 2 ≤ f y} ∩ I
  have hD : volume D ≠ ⊤ := ne_top_of_le_ne_top hI.ne (measure_mono Set.inter_subset_right)
  change d ^ 2 * volume.real D ≤ _ at hmark
  let B := I ∩ {y : ℝ | (∑ m ∈ W y, Decomp132.primeWeight m) ≤ u * Q / L}
  have hsub : B ⊆ D := by
    intro y hy
    have hby : (∑ m ∈ W y, b m) ≤ u * Q / L :=
      (Finset.sum_le_sum (fun m hm => hdom m (Finset.mem_filter.mp hm).1)).trans hy.2
    have hQy : Q ≤ y * (Q / Y) := calc
      Q = Y * (Q / Y) := by rw [mul_div_cancel₀ _ hY₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hy.1.1 (by positivity)
    have hcenter : v * Q / L ≤ v * (y * (Q / Y)) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQy hv₀.le) hL.le
    have habs : d ≤ |(∑ m ∈ W y, b m) - v * (y * (Q / Y)) / L| := calc
      d = v * Q / L - u * Q / L := by dsimp [d]; ring
      _ ≤ -((∑ m ∈ W y, b m) - v * (y * (Q / Y)) / L) := by linarith
      _ ≤ _ := neg_le_abs _
    refine ⟨?_, hy.1⟩
    change d ^ 2 ≤ f y
    dsimp [f]
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le habs 2
  have hprod : d ^ 2 * volume.real B ≤ C * Q ^ 2 * Y * L ^ (-(A + 2)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub hD) (sq_nonneg d)).trans (hmark.trans hms)
  change volume.real B ≤ _
  have hpow : L ^ (-(A + 2)) = L ^ (-A) / L ^ (2 : ℕ) := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub hL]
    exact congrArg (fun t : ℝ => L ^ (-A) / t) (Real.rpow_natCast L 2)
  rw [hpow] at hprod
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  calc
    _ ≤ C * Q ^ 2 * Y * (L ^ (-A) / L ^ (2 : ℕ)) := hprod
    _ = _ := by
      dsimp [d]
      field_simp [hL.ne', (sub_pos.mpr hv).ne']
      rfl

end LeanLab.BHP1997.Theorem3IIWindow
