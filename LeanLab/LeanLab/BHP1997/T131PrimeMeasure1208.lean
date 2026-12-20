import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-
P0069 page 42. Measure estimates for the six prime density.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131PrimeMeasure1208
open MeasureTheory Set
open scoped ENNReal

/-- P0069 page 42. Auxiliary bound for replacing one prime measure under an integral. -/
theorem integral_sub_le_of_level_sets
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) {M e : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ M)
    (he : ∀ t ∈ Ioc 0 M, |μ.real {y | t ≤ f y} - ν.real {y | t ≤ f y}| ≤ e) :
    |(∫ y, f y ∂μ) - ∫ y, f y ∂ν| ≤ e * M := by
  have hfi (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb y).1] using (hb y).2)
  have hdist (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      IntegrableOn (fun t => ρ.real {y | t ≤ f y}) (Ioc 0 M) volume := by
    have hm : Antitone (fun t => ρ.real {y | t ≤ f y}) :=
      fun _ _ h => measureReal_mono fun _ hy => h.trans hy
    refine (integrableOn_const (C := ρ.real univ) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hm.measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  rw [(hfi μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ fun y => (hb y).1)
      (ae_of_all _ fun y => (hb y).2),
    (hfi ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ fun y => (hb y).1)
      (ae_of_all _ fun y => (hb y).2),
    ← integral_sub (hdist μ) (hdist ν), ← Real.norm_eq_abs]
  simpa [Real.volume_real_Ioc, max_eq_left hM, Real.norm_eq_abs] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun t =>
      μ.real {y | t ≤ f y} - ν.real {y | t ≤ f y}) (s := Ioc 0 M)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun t ht => by simpa [Real.norm_eq_abs] using he t ht)

/-- P0069 page 42. Interval discrepancy bounds the error on a bounded order-connected set. -/
theorem measureReal_sub_le_of_ordConnected
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set ℝ} (hs : s.OrdConnected) {a b e : ℝ} (he : 0 ≤ e)
    (hsab : s ⊆ Icc a b)
    (hopen : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      ν.real (Icc u v) - e ≤ μ.real (Ioo u v))
    (hclosed : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      μ.real (Icc u v) ≤ ν.real (Ioo u v) + e) :
    |μ.real s - ν.real s| ≤ e := by
  by_cases h : s.Nonempty
  · have hl : BddBelow s := ⟨a, fun x hx => (hsab hx).1⟩
    have hu : BddAbove s := ⟨b, fun x hx => (hsab hx).2⟩
    have ha : a ≤ sInf s := le_csInf h fun x hx => (hsab hx).1
    have hb : sSup s ≤ b := csSup_le h fun x hx => (hsab hx).2
    have hab : sInf s ≤ sSup s := csInf_le_csSup h hl hu
    have hsub : Ioo (sInf s) (sSup s) ⊆ s := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt h hx.1
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup h hx.2
      exact hs.out hu hv ⟨hux.le, hxv.le⟩
    have hsup : s ⊆ Icc (sInf s) (sSup s) := subset_Icc_csInf_csSup hl hu
    rw [abs_le]
    constructor
    · linarith only [hopen _ _ ha hab hb, measureReal_mono (μ := μ) hsub,
        measureReal_mono (μ := ν) hsup]
    · linarith only [hclosed _ _ ha hab hb, measureReal_mono (μ := μ) hsup,
        measureReal_mono (μ := ν) hsub]
  · simpa [Set.not_nonempty_iff_eq_empty.mp h] using he

/-- P0069 page 42. Replacing the coordinate measures one at a time bounds the error
in a product integral by the sum of the errors of the corresponding sections. -/
theorem integral_pi_sub_le_of_sections
    {n : ℕ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≤ 1) (hν : ν univ ≤ 1)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Measurable f) {M e : ℝ} (he : 0 ≤ e)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ M)
    (hsect : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      |(∫ t, f (i.insertNth t y) ∂μ) - ∫ t, f (i.insertNth t y) ∂ν| ≤ e) :
    |(∫ y, f y ∂Measure.pi (fun _ => μ)) - ∫ y, f y ∂Measure.pi (fun _ => ν)| ≤
      (n + 1 : ℕ) * e := by
  let τ (k : ℕ) (j : Fin (n + 1)) : Measure ℝ := if j.val < k then μ else ν
  let (k : ℕ) (j : Fin (n + 1)) : IsFiniteMeasure (τ k j) := by
    dsimp [τ]
    split <;> infer_instance
  let I (k : ℕ) : ℝ := ∫ y, f y ∂Measure.pi (τ k)
  have h0 : τ 0 = fun _ => ν := by funext j; simp [τ]
  have hn : τ (n + 1) = fun _ => μ := by funext j; simp [τ, j.isLt]
  have hstep (k : ℕ) (hk : k < n + 1) : dist (I k) (I (k + 1)) ≤ e := by
    let i : Fin (n + 1) := ⟨k, hk⟩
    let ρ : Measure (Fin n → ℝ) := Measure.pi fun j => τ k (i.succAbove j)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hρ : ρ univ ≤ 1 := by
      dsimp [ρ]
      rw [Measure.pi_univ]
      exact Finset.prod_le_one fun j _ => by
        dsimp [τ]
        split
        · exact hμ
        · exact hν
    have hi0 : τ k i = ν := by simp [τ, i]
    have hi1 : τ (k + 1) i = μ := by simp [τ, i]
    have hothers (j : Fin n) : τ (k + 1) (i.succAbove j) = τ k (i.succAbove j) := by
      have hne : (i.succAbove j).val ≠ k :=
        fun h => i.succAbove_ne j (Fin.ext h)
      have hh : ((i.succAbove j).val < k + 1) ↔ ((i.succAbove j).val < k) := by omega
      simp only [τ, hh]
    have hchange (m : ℕ) : I m =
        ∫ p, f (E.symm p) ∂(τ m i).prod (Measure.pi fun j => τ m (i.succAbove j)) :=
      ((measurePreserving_piFinSuccAbove (τ m) i).symm.integral_comp' f).symm
    have hI (σ : Measure ℝ) [IsFiniteMeasure σ] :
        Integrable (fun p => f (E.symm p)) (σ.prod ρ) :=
      (integrable_const M).mono' (hf.comp E.symm.measurable).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
          exact (hb _).2)
    rw [hchange k, hchange (k + 1), hi0, hi1, show (fun j => τ (k + 1) (i.succAbove j)) =
      (fun j => τ k (i.succAbove j)) from funext hothers]
    change dist (∫ p, f (E.symm p) ∂ν.prod ρ) (∫ p, f (E.symm p) ∂μ.prod ρ) ≤ e
    rw [dist_comm, Real.dist_eq, integral_prod_symm _ (hI μ), integral_prod_symm _ (hI ν),
      ← integral_sub (hI μ).integral_prod_right (hI ν).integral_prod_right, ← Real.norm_eq_abs]
    have hh (y : Fin n → ℝ) :
        ‖(∫ t, f (E.symm (t, y)) ∂μ) - ∫ t, f (E.symm (t, y)) ∂ν‖ ≤ e := by
      simpa only [E, Real.norm_eq_abs, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk] using hsect i y
    have hmass : ρ.real univ ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by simp) hρ
    calc
      _ ≤ e * ρ.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ hh)
      _ ≤ e := by simpa using mul_le_mul_of_nonneg_left hmass he
  have hsum := dist_le_range_sum_of_dist_le (f := I) (n + 1) (fun {_} hk => hstep _ hk)
  simpa [I, h0, hn, dist_comm, Real.dist_eq, Finset.sum_const, nsmul_eq_mul] using hsum

/-- P0069 page 42. The product of a finite measure supported on atoms expands into
one weighted atom for each tuple of indices. -/
theorem integral_pi_finset_atoms {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset κ) (a : κ → ℝ) (w : κ → ℝ) (hw : ∀ k ∈ p, 0 ≤ w k)
    (f : (ι → ℝ) → ℝ) :
    (∫ y, f y ∂Measure.pi (fun _ => ∑ k ∈ p, ENNReal.ofReal (w k) • Measure.dirac (a k))) =
      ∑ t ∈ Fintype.piFinset (fun _ : ι => p), (∏ i, w (t i)) * f (fun i => a (t i)) := by
  classical
  let μ := ∑ k ∈ p, ENNReal.ofReal (w k) • Measure.dirac (a k)
  let F := Fintype.piFinset (fun _ : ι => p)
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hpi : Measure.pi (fun _ : ι => μ) =
      ∑ t ∈ F, (∏ i, ENNReal.ofReal (w (t i))) • Measure.dirac (fun i => a (t i)) := by
    apply Measure.pi_eq
    intro s _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, μ]
    rw [← Finset.sum_prod_piFinset p]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : ∀ i, a (t i) ∈ s i
    · simp [ht]
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      have hr : (∏ j, ENNReal.ofReal (w (t j)) * (s j).indicator 1 (a (t j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simpa [ht, Measure.dirac_apply] using hr.symm
  change (∫ y, f y ∂Measure.pi (fun _ : ι => μ)) = _
  rw [hpi, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Fintype.mem_piFinset.mp ht
    simp [integral_smul_measure, ENNReal.toReal_prod, ENNReal.toReal_ofReal (hw _ (ht' _)),
      smul_eq_mul, integral_dirac]
  · intro t ht
    exact (integrable_dirac (by finiteness)).smul_measure (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

end LeanLab.BHP1997.T131PrimeMeasure1208
