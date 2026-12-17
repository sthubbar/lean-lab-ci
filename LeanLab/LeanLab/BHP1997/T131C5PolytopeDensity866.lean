/-
P0069 page 42. Quantitative approximation of the five-prime sum by the
discarded C5 polytope integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131C5Grid866
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace LeanLab.BHP1997.T131C5Grid866

open MeasureTheory Set
open scoped ENNReal

/-- P0069 page 42. A local bound on the variation of the integrand
controls the error from replacing it by one value in each cell. -/
theorem c5_partition_integral_error {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Finset ι) (cell : ι → Set X) (f : X → ℝ) (q err : ι → ℝ)
    (hcell : ∀ j ∈ S, MeasurableSet (cell j))
    (hdis : Set.Pairwise (↑S) (fun j k => Disjoint (cell j) (cell k)))
    (hfin : ∀ j ∈ S, μ (cell j) < ∞)
    (hf : IntegrableOn f (⋃ j ∈ S, cell j) μ)
    (herr : ∀ j ∈ S, ∀ x ∈ cell j, |f x - q j| ≤ err j) :
    |(∫ x in ⋃ j ∈ S, cell j, f x ∂μ) - ∑ j ∈ S, q j * μ.real (cell j)| ≤
      ∑ j ∈ S, err j * μ.real (cell j) := by
  have hfi (j : ι) (hj : j ∈ S) : IntegrableOn f (cell j) μ :=
    hf.mono_set (fun x hx => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hx⟩⟩)
  rw [integral_biUnion_finset S hcell hdis hfi, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hi : IntegrableOn (fun _ : X => q j) (cell j) μ := integrableOn_const (hfin j hj).ne
  have hc : (∫ _ in cell j, q j ∂μ) = q j * μ.real (cell j) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hc, ← integral_sub (hfi j hj) hi]
  have hbound := norm_setIntegral_le_of_norm_le_const (f := fun x => f x - q j)
    (C := err j) (hfin j hj) (fun x hx => by simpa only [Real.norm_eq_abs] using herr j hj x hx)
  simpa only [Real.norm_eq_abs] using hbound

/-- P0069 page 42. Two measures whose cell masses are close give
close integrals when a bounded weight varies slowly away from a small
collection of boundary cells. -/
theorem c5_partition_compare_integrals {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (μ ν : Measure X)
    (S T : Finset ι) (hT : T ⊆ S) (cell : ι → Set X) (f : X → ℝ) (q : ι → ℝ)
    {B H D M V : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hcell : ∀ j ∈ S, MeasurableSet (cell j))
    (hdis : Set.Pairwise (↑S) (fun j k => Disjoint (cell j) (cell k)))
    (hfinite : ∀ j ∈ S, μ (cell j) < ∞ ∧ ν (cell j) < ∞)
    (hfμ : IntegrableOn f (⋃ j ∈ S, cell j) μ)
    (hfν : IntegrableOn f (⋃ j ∈ S, cell j) ν)
    (hq : ∀ j ∈ S, |q j| ≤ B)
    (herr : ∀ j ∈ S, ∀ x ∈ cell j, |f x - q j| ≤ H + if j ∈ T then B else 0)
    (hdisc : ∀ U ⊆ S, ∀ g : ι → ℝ, ∀ K : ℝ, 0 ≤ K → (∀ j ∈ U, |g j| ≤ K) →
      |(∑ j ∈ U, g j * μ.real (cell j)) - (∑ j ∈ U, g j * ν.real (cell j))| ≤ K * D)
    (hM : ∑ j ∈ S, ν.real (cell j) ≤ M) (hV : ∑ j ∈ T, ν.real (cell j) ≤ V) :
    |(∫ x in ⋃ j ∈ S, cell j, f x ∂μ) - ∫ x in ⋃ j ∈ S, cell j, f x ∂ν| ≤
      (2 * B + H) * D + 2 * H * M + 2 * B * V := by
  classical
  let err (j : ι) := H + if j ∈ T then B else 0
  let A (ρ : Measure X) := ∫ x in ⋃ j ∈ S, cell j, f x ∂ρ
  let Q (ρ : Measure X) := ∑ j ∈ S, q j * ρ.real (cell j)
  have hsplit (ρ : Measure X) : (∑ j ∈ S, err j * ρ.real (cell j)) =
      H * (∑ j ∈ S, ρ.real (cell j)) + B * (∑ j ∈ T, ρ.real (cell j)) := by
    simp only [err, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    have hfilter : S.filter (fun j => j ∈ T) = T := by
      ext j
      exact Finset.mem_filter.trans ⟨And.right, fun hj => ⟨hT hj, hj⟩⟩
    calc
      _ = ∑ j ∈ S.filter (fun j => j ∈ T), B * ρ.real (cell j) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j ∈ T <;> simp [h]
      _ = _ := by rw [hfilter]
  have hmass (U : Finset ι) (hU : U ⊆ S) :
      (∑ j ∈ U, μ.real (cell j)) ≤ (∑ j ∈ U, ν.real (cell j)) + D := by
    have h := hdisc U hU (fun _ => 1) 1 (by norm_num) (fun _ _ => by simp)
    simp only [one_mul] at h
    linarith [le_abs_self ((∑ j ∈ U, μ.real (cell j)) - ∑ j ∈ U, ν.real (cell j))]
  have hμ := c5_partition_integral_error μ S cell f q err hcell hdis (fun j hj => (hfinite j hj).1)
    hfμ herr
  have hν := c5_partition_integral_error ν S cell f q err hcell hdis (fun j hj => (hfinite j hj).2)
    hfν herr
  rw [hsplit] at hμ hν
  have hμ' : |A μ - Q μ| ≤ H * (M + D) + B * (V + D) := hμ.trans
    (add_le_add (mul_le_mul_of_nonneg_left ((hmass S (fun _ hj => hj)).trans
      (add_le_add hM le_rfl)) hH) (mul_le_mul_of_nonneg_left ((hmass T hT).trans
      (add_le_add hV le_rfl)) hB))
  have hν' : |Q ν - A ν| ≤ H * M + B * V := by
    rw [abs_sub_comm]
    exact hν.trans (add_le_add (mul_le_mul_of_nonneg_left hM hH) (mul_le_mul_of_nonneg_left hV hB))
  have hQ : |Q μ - Q ν| ≤ B * D := hdisc S (fun _ hj => hj) q B hB hq
  change |A μ - A ν| ≤ _
  rw [show A μ - A ν = (A μ - Q μ) + (Q μ - Q ν) + (Q ν - A ν) by ring]
  have hbound := (abs_add_le ((A μ - Q μ) + (Q μ - Q ν)) (Q ν - A ν)).trans
    (add_le_add (abs_add_le (A μ - Q μ) (Q μ - Q ν)) le_rfl)
  linarith

/-- The product of the same finite family of weighted point masses
in five exponent coordinates. -/
noncomputable def c5AtomicTupleMeasure {ι : Type*} (P : Finset ι) (z w : ι → ℝ) :
    Measure (Fin 5 → ℝ) :=
  ∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => P),
    ENNReal.ofReal (∏ i, w (p i)) • Measure.dirac (fun i => z (p i))

theorem c5_atomic_tuple_measure_lt_top {ι : Type*} (P : Finset ι) (z w : ι → ℝ)
    (s : Set (Fin 5 → ℝ)) : c5AtomicTupleMeasure P z w s < ∞ := by
  rw [c5AtomicTupleMeasure, Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top (Measure.dirac (fun i : Fin 5 => z (p i))) s)

open scoped Classical in
/-- The atomic measure of an exponent box factors as the product
of the one-dimensional reciprocal masses. -/
theorem c5_atomic_tuple_box_real {ι : Type*} (P : Finset ι) (z w : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (s : Fin 5 → Set ℝ) :
    (c5AtomicTupleMeasure P z w).real (Set.pi Set.univ s) =
      ∏ i, ∑ p ∈ P.filter (fun p => z p ∈ s i), w p := by
  classical
  let T := Fintype.piFinset (fun _ : Fin 5 => P)
  let R := Set.pi Set.univ s
  have hpoint : ∀ p : Fin 5 → ι, (fun i => z (p i)) ∈ R ↔ ∀ i, z (p i) ∈ s i := by
    intro p
    simp [R, Set.mem_pi]
  have hfilter : T.filter (fun p => (fun i => z (p i)) ∈ R) =
      Fintype.piFinset (fun i : Fin 5 => P.filter (fun p => z p ∈ s i)) := by
    ext p
    simp only [T, Finset.mem_filter, hpoint, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hμ : c5AtomicTupleMeasure P z w R =
      ∑ p ∈ T, if (fun i => z (p i)) ∈ R then ENNReal.ofReal (∏ i, w (p i)) else 0 := by
    rw [c5AtomicTupleMeasure, Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Measure.smul_apply, smul_eq_mul]
    by_cases h : (fun i => z (p i)) ∈ R
    · rw [ite_eq_left h, Measure.dirac_apply_of_mem h, mul_one]
    · rw [ite_eq_right h, Measure.dirac_apply, Set.indicator_of_notMem h, mul_zero]
  rw [Measure.real, hμ, ← Finset.sum_filter, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  calc
    _ = ∑ p ∈ T.filter (fun p => (fun i => z (p i)) ∈ R), ∏ i, w (p i) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
        hw (p i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i))
    _ = _ := by rw [hfilter, ← Finset.prod_univ_sum]

open scoped Classical in
/-- An integral against the atomic measure on a measurable region
is the corresponding finite weighted sum. -/
theorem c5_atomic_tuple_setIntegral {ι : Type*} (P : Finset ι) (z w : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) {D : Set (Fin 5 → ℝ)} (hD : MeasurableSet D)
    (f : (Fin 5 → ℝ) → ℝ) :
    (∫ α in D, f α ∂(c5AtomicTupleMeasure P z w)) =
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin 5 => P)).filter (fun p => (fun i => z (p i)) ∈ D),
        f (fun i => z (p i)) * ∏ i, w (p i) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin 5 => P)
  let pt (p : Fin 5 → ι) := fun i => z (p i)
  let c (p : Fin 5 → ι) := ENNReal.ofReal (∏ i, w (p i))
  rw [← integral_indicator hD, c5AtomicTupleMeasure]
  have hfi (p : Fin 5 → ι) : Integrable (D.indicator f) (c p • Measure.dirac (pt p)) :=
    (integrable_dirac (f := D.indicator f) (by simp : ‖D.indicator f (pt p)‖ₑ < ∞)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun p _ => hfi p), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hw (p i) (Fintype.mem_piFinset.mp hp i))]
  by_cases h : pt p ∈ D <;> simp [pt, h, mul_comm]

/-- The continuous measure with the five reciprocal coordinates
as its density. It is finite on boxes bounded away from zero. -/
noncomputable def c5ReciprocalMeasure : Measure (Fin 5 → ℝ) :=
  volume.withDensity fun α => ENNReal.ofReal (∏ i, (α i)⁻¹)

/-- The reciprocal-coordinate measure on a positive box is at most
Lebesgue measure times the inverse fifth power of its lower bound. -/
theorem c5_reciprocal_measure_le {a : ℝ} (ha : 0 < a) {s : Set (Fin 5 → ℝ)}
    (hs : MeasurableSet s) (hpos : ∀ α ∈ s, ∀ i, a ≤ α i) :
    c5ReciprocalMeasure s ≤ ENNReal.ofReal ((a⁻¹) ^ (5 : ℕ)) * volume s := by
  rw [c5ReciprocalMeasure, withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal ((a⁻¹) ^ (5 : ℕ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with α hα
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∏ _i : Fin 5, a⁻¹ := Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (ha.trans_le (hpos α hα i)).le)
          (fun i _ => inv_anti₀ ha (hpos α hα i))
        _ = _ := by simp
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Integrating with respect to the reciprocal-coordinate measure
multiplies the integrand by the product of inverse coordinates. -/
theorem c5_reciprocal_setIntegral {s : Set (Fin 5 → ℝ)} (hs : MeasurableSet s)
    (hpos : ∀ α ∈ s, ∀ i, 0 < α i) (f : (Fin 5 → ℝ) → ℝ) :
    (∫ α in s, f α ∂c5ReciprocalMeasure) = ∫ α in s, (∏ i, (α i)⁻¹) * f α := by
  let g (α : Fin 5 → ℝ) := ∏ i, (α i)⁻¹
  have hg : Measurable g := Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).inv
  rw [c5ReciprocalMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hg.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  apply setIntegral_congr_fun hs
  intro α hα
  change (ENNReal.ofReal (∏ i, (α i)⁻¹)).toReal * f α = _
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hpos α hα i).le)]

/-- The reciprocal-coordinate measure of a half-open exponent box
is the product of its logarithmic increments. -/
theorem c5_reciprocal_box_real (a b : Fin 5 → ℝ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) :
    c5ReciprocalMeasure.real (Set.pi Set.univ (fun i => Ioc (a i) (b i))) =
      ∏ i, (Real.log (b i) - Real.log (a i)) := by
  let S := Set.pi Set.univ (fun i => Ioc (a i) (b i))
  have hS : MeasurableSet S := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hpos : ∀ α ∈ S, ∀ i, 0 < α i :=
    fun α hα i => (ha i).trans (hα i (Set.mem_univ _)).1
  rw [← setIntegral_one_eq_measureReal, c5_reciprocal_setIntegral hS hpos]
  simp only [mul_one]
  exact c5_box_reciprocal_integral a b ha hab

/-- A weighted exponent integral over an affine polytope is stable
under changing the measure on small exponent cells. -/
theorem c5_polytope_weighted_approximation {m : ℕ} (a : Fin m → Fin 5 → ℝ)
    (b : Fin m → ℝ) {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u < 1 / 5)
    {N : ℕ} (hN : 0 < N) (μ : Measure (Fin 5 → ℝ)) {D : ℝ}
    (hμ : μ Set.univ < ∞) :
    let P : Set (Fin 5 → ℝ) := {α | ∀ r, (∑ i, a r i * α i) ≤ b r}
    let U := Set.pi Set.univ (fun _ : Fin 5 => Ioc l u)
    let δ := (u - l) / N
    let edge (j : ℕ) := l + (j : ℝ) * δ
    let cell (j : Fin 5 → ℕ) := Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))
    let S := Fintype.piFinset (fun _ : Fin 5 => Finset.range N)
    let W (α : Fin 5 → ℝ) := (1 - ∑ i, α i)⁻¹
    let K := l⁻¹ ^ (5 : ℕ)
    let η := 1 - 5 * u
    let B := η⁻¹
    let H := 5 * δ / η ^ 2
    P ⊆ U →
    (∀ T ⊆ S, ∀ g : (Fin 5 → ℕ) → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ j ∈ T, |g j| ≤ C) →
      |(∑ j ∈ T, g j * μ.real (cell j)) -
        (∑ j ∈ T, g j * c5ReciprocalMeasure.real (cell j))| ≤ C * D) →
    |(∫ α in P, W α ∂μ) - ∫ α in P, (∏ i, (α i)⁻¹) * W α| ≤
      (2 * B + H) * D + 2 * H * K + 2 * B * (K * (10 * m * δ)) := by
  classical
  intro P U δ edge cell S W K η B H hPU hdisc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlu) hN0
  have hη : 0 < η := by dsimp [η]; linarith
  have hB : 0 ≤ B := inv_nonneg.mpr hη.le
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlen : 0 ≤ u - l := sub_nonneg.mpr hlu.le
  have hlen1 : u - l ≤ 1 := by linarith
  have ⟨hcover₀, hdis, hclose⟩ := c5_uniform_grid_boxes hlu hN
  have hcover : (⋃ j ∈ S, cell j) = U := hcover₀
  have hc (j : Fin 5 → ℕ) : MeasurableSet (cell j) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hUm : MeasurableSet U := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hxcell (j : Fin 5 → ℕ) (hj : j ∈ S) : cell j ⊆ U := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hx⟩⟩
  have hP : MeasurableSet P := by
    have he : P = ⋂ r, {α | (∑ i, a r i * α i) ≤ b r} := by ext α; simp [P]
    rw [he]
    exact MeasurableSet.iInter fun r => measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
      measurable_const
  have hW : Measurable W := (measurable_const.sub
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).inv
  have hres (α : Fin 5 → ℝ) (hα : α ∈ U) : η ≤ 1 - ∑ i, α i := by
    have hsum : ∑ i, α i ≤ 5 * u := by
      calc
        _ ≤ ∑ _i : Fin 5, u := Finset.sum_le_sum fun i _ => (hα i (Set.mem_univ _)).2
        _ = _ := by simp [nsmul_eq_mul]
    dsimp [η]
    linarith
  have hWbounds (α : Fin 5 → ℝ) (hα : α ∈ U) : 0 ≤ W α ∧ W α ≤ B :=
    ⟨inv_nonneg.mpr (hη.trans_le (hres α hα)).le, inv_anti₀ hη (hres α hα)⟩
  have hWabs (α : Fin 5 → ℝ) (hα : α ∈ U) : |W α| ≤ B :=
    (abs_of_nonneg (hWbounds α hα).1).trans_le (hWbounds α hα).2
  let f := P.indicator W
  have hfm : Measurable f := hW.indicator hP
  have hf_bounds (α : Fin 5 → ℝ) (hα : α ∈ U) : 0 ≤ f α ∧ f α ≤ B := by
    by_cases h : α ∈ P
    · simpa [f, h] using hWbounds α hα
    · simpa [f, h] using hB
  let ν := c5ReciprocalMeasure
  have hvolU : volume U = ENNReal.ofReal (u - l) ^ (5 : ℕ) := by
    simp [U, volume_pi, Measure.pi_pi, Real.volume_Ioc]
  have hvolU1 : volume U ≤ 1 := by
    rw [hvolU]
    exact pow_le_one₀ zero_le ((ENNReal.ofReal_le_ofReal hlen1).trans (by simp))
  have hνU : ν U ≤ ENNReal.ofReal K :=
    (c5_reciprocal_measure_le hl hUm (fun α hα i => (hα i (Set.mem_univ _)).1.le)).trans
      (by calc
      _ ≤ ENNReal.ofReal K * 1 := by gcongr
      _ = _ := mul_one _)
  have hνfin : ν U < ∞ := hνU.trans_lt ENNReal.ofReal_lt_top
  have hfI (ρ : Measure (Fin 5 → ℝ)) (hρ : ρ U < ∞) : IntegrableOn f U ρ := by
    apply Measure.integrableOn_of_bounded (M := B) hρ.ne hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hUm] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds α hα).1]
    exact (hf_bounds α hα).2
  let mid (j : Fin 5 → ℕ) : Fin 5 → ℝ := fun i => edge (j i + 1)
  have hmid (j : Fin 5 → ℕ) : mid j ∈ cell j := by
    intro i _
    have he : edge (j i + 1) = edge (j i) + δ := by
      dsimp [edge]
      push_cast
      ring
    exact ⟨by dsimp [mid]; rw [he]; linarith, le_rfl⟩
  let T := S.filter fun j => (cell j ∩ P).Nonempty ∧ (cell j \ P).Nonempty
  have hT : T ⊆ S := Finset.filter_subset _ _
  let q (j : Fin 5 → ℕ) := if (cell j ∩ P).Nonempty then W (mid j) else 0
  have hq (j : Fin 5 → ℕ) (hj : j ∈ S) : |q j| ≤ B := by
    by_cases h : (cell j ∩ P).Nonempty
    · simpa only [q, ite_eq_left h] using hWabs (mid j) (hxcell j hj (hmid j))
    · simpa only [q, ite_eq_right h, abs_zero] using hB
  have herr : ∀ j ∈ S, ∀ α ∈ cell j, |f α - q j| ≤ H + if j ∈ T then B else 0 := by
    intro j hj α hα
    have hαU := hxcell j hj hα
    have hmU := hxcell j hj (hmid j)
    by_cases hn : (cell j ∩ P).Nonempty
    · rw [show q j = W (mid j) by exact ite_eq_left hn]
      by_cases hin : α ∈ P
      · rw [show f α = W α by exact Set.indicator_of_mem hin _]
        exact (c5_residual_weight_variation α (mid j) hη (hres α hαU) (hres (mid j) hmU) hδ.le
          (hclose j α hα (mid j) (hmid j))).trans
          (le_add_of_nonneg_right (by split <;> positivity))
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hn, ⟨α, hα, hin⟩⟩
        rw [show f α = 0 by exact Set.indicator_of_notMem hin _, ite_eq_left hjT, zero_sub, abs_neg]
        exact (hWabs (mid j) hmU).trans (le_add_of_nonneg_left hH)
    · have hin : α ∉ P := fun h => hn ⟨α, hα, h⟩
      rw [show q j = 0 by exact ite_eq_right hn, show f α = 0 by exact Set.indicator_of_notMem hin _,
        sub_zero, abs_zero]
      exact add_nonneg hH (by split <;> positivity)
  have hmSum (J : Finset (Fin 5 → ℕ)) (hJ : J ⊆ S) :
      (∑ j ∈ J, ν.real (cell j)) = ν.real (⋃ j ∈ J, cell j) :=
    (measureReal_biUnion_finset (fun j hj k hk hne => hdis (hJ hj) (hJ hk) hne)
      (fun j _ => hc j) (fun j hj => ((measure_mono (hxcell j (hJ hj))).trans_lt hνfin).ne)).symm
  have hM : ∑ j ∈ S, ν.real (cell j) ≤ K := by
    rw [hmSum S (fun _ hj => hj), hcover, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hνU).trans_eq (ENNReal.toReal_ofReal hK)
  let F := ⋃ j ∈ T, cell j
  have hFm : MeasurableSet F := Finset.measurableSet_biUnion T fun j _ => hc j
  have hFU : F ⊆ U := fun α hα => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hα
    obtain ⟨hj, hα⟩ := mem_iUnion.mp hj
    exact hxcell j (hT hj) hα
  have hvolF : volume F ≤ ENNReal.ofReal (10 * m * δ) := by
    have hsub : F ⊆ {γ : Fin 5 → ℝ | (∀ i, γ i ∈ Icc l u) ∧
        ∃ α β : Fin 5 → ℝ, (∀ r, (∑ i, a r i * α i) ≤ b r) ∧
          (¬ ∀ r, (∑ i, a r i * β i) ≤ b r) ∧
          (∀ i, |γ i - α i| ≤ δ) ∧ (∀ i, |γ i - β i| ≤ δ)} := by
      intro γ hγ
      obtain ⟨j, hj⟩ := mem_iUnion.mp hγ
      obtain ⟨hjT, hγj⟩ := mem_iUnion.mp hj
      obtain ⟨_, ⟨α, hαj, hα⟩, ⟨β, hβj, hβ⟩⟩ := Finset.mem_filter.mp hjT
      exact ⟨fun i => ⟨((hFU hγ) i (Set.mem_univ _)).1.le, ((hFU hγ) i (Set.mem_univ _)).2⟩,
        α, β, hα, hβ, hclose j γ hγj α hαj, hclose j γ hγj β hβj⟩
    have hbvol := (measure_mono hsub).trans (c5_polytope_ambiguous_box_volume_le a b l u δ hδ.le)
    refine hbvol.trans ?_
    have hpow : ENNReal.ofReal (u - l) ^ (4 : ℕ) ≤ 1 :=
      pow_le_one₀ zero_le ((ENNReal.ofReal_le_ofReal hlen1).trans (by simp))
    calc
      _ ≤ (m : ENNReal) * (ENNReal.ofReal (10 * δ) * 1) := by gcongr
      _ = _ := by
        rw [mul_one, mul_comm, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * δ)]
        congr 1
        ring
  have hV : ∑ j ∈ T, ν.real (cell j) ≤ K * (10 * m * δ) := by
    rw [hmSum T hT, Measure.real]
    have h := c5_reciprocal_measure_le hl hFm (fun α hα i => ((hFU hα) i (Set.mem_univ _)).1.le)
    have hE : ν F ≤ ENNReal.ofReal (K * (10 * m * δ)) :=
      h.trans (by rw [ENNReal.ofReal_mul hK]; gcongr)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hcomp := c5_partition_compare_integrals μ ν S T hT cell f q hB hH (fun j _ => hc j) hdis
    (fun j hj => ⟨(measure_mono ((hxcell j hj).trans (subset_univ U))).trans_lt hμ,
      (measure_mono (hxcell j hj)).trans_lt hνfin⟩)
    (by rw [hcover]; exact hfI μ ((measure_mono (subset_univ U)).trans_lt hμ))
    (by rw [hcover]; exact hfI ν hνfin) hq herr hdisc hM hV
  have hchange (ρ : Measure (Fin 5 → ℝ)) : (∫ α in U, f α ∂ρ) = ∫ α in P, W α ∂ρ := by
    rw [← integral_indicator hP, ← integral_indicator hUm]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro α
    by_cases hα : α ∈ U
    · simp [hα, f]
    · have hαP : α ∉ P := fun h => hα (hPU h)
      simp [hα, hαP, f]
  rw [hcover, hchange μ, hchange ν, c5_reciprocal_setIntegral hP
    (fun α hα i => hl.trans ((hPU hα) i (Set.mem_univ _)).1)] at hcomp
  exact hcomp

open scoped Classical in
/-- P0069 page 42. The five-prime reciprocal sum with its residual
logarithm weight approximates the polytope integral to every fixed
negative power of the logarithm. -/
theorem c5_prime_polytope_density (D : Set (Fin 5 → ℝ))
    (hD : D ⊆ Set.pi Set.univ (fun _ : Fin 5 => Ioc (9 / 100 : ℝ) (19 / 100)))
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, α ∈ D ↔ ∀ r, ∑ i, a r i * α i ≤ b r)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      let z (p : ℕ) := Real.log (p : ℝ) / Real.log x
      let T := (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 ⌊x⌋₊)).filter
        (fun p => (fun i => z (p i)) ∈ D ∧ ∀ i, (p i).Prime)
      |(∑ p ∈ T, (1 - ∑ i, z (p i))⁻¹ * ∏ i, (p i : ℝ)⁻¹) -
        ∫ α in D, 1 / ((∏ i, α i) * (1 - ∑ i, α i))| ≤ C * Real.log x ^ (-A) := by
  classical
  obtain ⟨m, a, b, hpoly⟩ := hpoly
  let P : Set (Fin 5 → ℝ) := {α | ∀ r, (∑ i, a r i * α i) ≤ b r}
  have hDP : D = P := Set.ext hpoly
  subst D
  let l : ℝ := 9 / 100
  let u : ℝ := 19 / 100
  have hl : 0 < l := by norm_num [l]
  have hlu : l < u := by norm_num [l, u]
  have hu : u < 1 / 5 := by norm_num [u]
  obtain ⟨C₀, X₀, hC₀, hX₀⟩ := c5_uniform_prime_grid_error (b := u) hl hlu.le
  obtain ⟨X₁, hX₁⟩ := c5_mesh_error_saves_log_power (a := l) (b := u) hlu.le
    (by norm_num [l, u]) hC₀ hA
  let K := l⁻¹ ^ (5 : ℕ)
  let η := 1 - 5 * u
  let B := η⁻¹
  let H₀ := 5 / η ^ 2
  let Q := 10 * (Real.log u - Real.log l + 3 * C₀) ^ 4 * (3 * C₀)
  have hη : 0 < η := by norm_num [η, u]
  have hB : 0 ≤ B := inv_nonneg.mpr hη.le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let C := (2 * B + H₀) * Q + 2 * H₀ * K + 2 * B * (K * (10 * m))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, max (max X₀ X₁) 3, hC, fun x hx => ?_⟩
  intro z T
  let L := Real.log x
  let R := L ^ (-A)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le hx3
  have hL1 : 1 ≤ L := by
    rw [show L = Real.log x by rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hx3)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hA)
  have hx₀ := (le_max_left X₀ X₁).trans ((le_max_left _ _).trans hx)
  have hx₁ := (le_max_right X₀ X₁).trans ((le_max_left _ _).trans hx)
  obtain ⟨N, hN, hmesh, hδR, hNE⟩ := hX₁ x hx₁
  let δ := (u - l) / (N : ℝ)
  let edge (j : ℕ) := l + (j : ℝ) * δ
  let E := C₀ * (Real.exp (-3 * L ^ (1 / 3 : ℝ)) + δ ^ 2 * L)
  let cell (j : Fin 5 → ℕ) := Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))
  let S := Fintype.piFinset (fun _ : Fin 5 => Finset.range N)
  let F := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let w (p : ℕ) := (p : ℝ)⁻¹
  let μ := c5AtomicTupleMeasure F z w
  let ν := c5ReciprocalMeasure
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlu) hN0
  have hedge : Monotone edge := by
    intro i j hij
    dsimp [edge]
    gcongr
  have hleft : edge 0 = l := by simp [edge]
  have hright : edge N = u := by dsimp [edge, δ]; field_simp; ring
  have hlEdge (j : ℕ) : 0 < edge j := hl.trans_le (by rw [← hleft]; exact hedge (Nat.zero_le _))
  have hcellSet (j : ℕ) (hj : j < N) :
      F.filter (fun p => z p ∈ Ioc (edge j) (edge (j + 1))) =
        (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime := by
    ext p
    rw [prime_exponent_cell_mem hx1]
    constructor
    · intro hp
      obtain ⟨ht, hl, hu⟩ := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_filter.mp ht).2, hl, hu⟩
    · rintro ⟨hpp, hlp, hup⟩
      have hb : edge (j + 1) ≤ 1 := (show edge (j + 1) ≤ u by
        rw [← hright]
        exact hedge (by omega)).trans (by linarith)
      have hp : p ∈ (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime :=
        (prime_exponent_cell_mem hx1 p).mpr ⟨hpp, hlp, hup⟩
      have hpUpper := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hpow : x ^ edge (j + 1) ≤ x := by
        nth_rw 2 [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le hb
      have huNat : p ≤ ⌊x⌋₊ := hpUpper.trans (Nat.floor_mono hpow)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, huNat⟩, hpp⟩, hlp, hup⟩
  let up (j : ℕ) := ∑ p ∈ (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime,
    (1 : ℝ) / p
  let vp (j : ℕ) := Real.log (edge (j + 1)) - Real.log (edge j)
  have hμbox (j : Fin 5 → ℕ) (hj : j ∈ S) : μ.real (cell j) = ∏ i, up (j i) := by
    rw [c5_atomic_tuple_box_real F z w (fun _ _ => by positivity)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [up, w, one_div]
    apply Finset.sum_congr
    · ext p
      have he := Finset.ext_iff.mp (hcellSet _ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i))) p
      simpa only [Finset.mem_filter] using he
    · intro p _
      rfl
  have hνbox (j : Fin 5 → ℕ) : ν.real (cell j) = ∏ i, vp (j i) :=
    c5_reciprocal_box_real _ _ (fun i => hlEdge (j i)) (fun i => hedge (Nat.le_succ (j i)))
  have hNE₁ : (N : ℝ) * E ≤ 3 * C₀ :=
    hNE.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ 3 * C₀))
  have hlog : 0 ≤ Real.log u - Real.log l := sub_nonneg.mpr (Real.log_le_log hl hlu.le)
  have hNE0 : 0 ≤ (N : ℝ) * E := by dsimp [E]; positivity
  have hdisc (U : Finset (Fin 5 → ℕ)) (hU : U ⊆ S) (g : (Fin 5 → ℕ) → ℝ)
      (G : ℝ) (hG : 0 ≤ G) (hg : ∀ j ∈ U, |g j| ≤ G) :
      |(∑ j ∈ U, g j * μ.real (cell j)) - (∑ j ∈ U, g j * ν.real (cell j))| ≤ G * (Q * R) := by
    have hm := hX₀ x hx₀ N hN hmesh U hU g G hG hg
    have he₁ : (∑ j ∈ U, g j * μ.real (cell j)) = ∑ j ∈ U, g j * ∏ i, up (j i) :=
      Finset.sum_congr rfl fun j hj => by rw [hμbox j (hU hj)]
    have he₂ : (∑ j ∈ U, g j * ν.real (cell j)) = ∑ j ∈ U, g j * ∏ i, vp (j i) :=
      Finset.sum_congr rfl fun j _ => by rw [hνbox j]
    rw [he₁, he₂]
    refine hm.trans ?_
    calc
      _ ≤ 10 * G * (Real.log u - Real.log l + 3 * C₀) ^ 4 * (3 * C₀ * R) := by gcongr
      _ = _ := by dsimp [Q]; ring
  let W (α : Fin 5 → ℝ) := (1 - ∑ i, α i)⁻¹
  have happrox := c5_polytope_weighted_approximation a b hl hlu hu hN μ
    (c5_atomic_tuple_measure_lt_top F z w Set.univ) hD hdisc
  change |(∫ α in P, W α ∂μ) - ∫ α in P, (∏ i, (α i)⁻¹) * W α| ≤
    (2 * B + 5 * δ / η ^ 2) * (Q * R) + 2 * (5 * δ / η ^ 2) * K +
      2 * B * (K * (10 * m * δ)) at happrox
  rw [show 5 * δ / η ^ 2 = H₀ * δ by dsimp [H₀]; ring] at happrox
  have hPm : MeasurableSet P := by
    have he : P = ⋂ r, {α | (∑ i, a r i * α i) ≤ b r} := by ext α; simp [P]
    rw [he]
    exact MeasurableSet.iInter fun r => measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
      measurable_const
  have hsumset : (Fintype.piFinset (fun _ : Fin 5 => F)).filter
      (fun p => (fun i => z (p i)) ∈ P) = T := by
    ext p
    simp only [F, T, Finset.mem_filter, Fintype.mem_piFinset, forall_and]
    tauto
  have hs : (∫ α in P, W α ∂μ) = ∑ p ∈ T, W (fun i => z (p i)) * ∏ i, w (p i) := by
    rw [c5_atomic_tuple_setIntegral F z w (fun _ _ => by positivity) hPm W]
    apply Finset.sum_congr
    · ext p
      simpa only [Finset.mem_filter] using Finset.ext_iff.mp hsumset p
    · intro p _
      rfl
  rw [hs] at happrox
  have hI : (∫ α in P, (∏ i, (α i)⁻¹) * W α) =
      ∫ α in P, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
    congr 1
    funext α
    simp only [W, ← Finset.prod_inv_distrib, one_div, mul_inv]
  rw [hI] at happrox
  refine happrox.trans ?_
  have hδ1 : δ ≤ 1 := hδR.trans hR1
  have hHδ : H₀ * δ ≤ H₀ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 hH₀
  calc
    _ ≤ (2 * B + H₀) * (Q * R) + 2 * (H₀ * R) * K + 2 * B * (K * (10 * m * R)) := by
      gcongr
    _ = _ := by dsimp [C, R]; ring

end LeanLab.BHP1997.T131C5Grid866
