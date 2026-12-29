/-
General-dimension exponent grid and Riemann approximation for prime tuples.
Private helper module for the principal multi-prime cell density leaf.
No new definitions are introduced; all auxiliary objects are local lets.
-/
import LeanLab.BHP1997.T131C5Grid866
import LeanLab.BHP1997.T131C5PolytopeDensity866
import LeanLab.BHP1997.T131PrimeMeasure1208
import LeanLab.BHP1997.Decomp312c
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.BHP1997.PrimeCellGrid_m4x8

open MeasureTheory Set Decomp312c Classical Filter
open scoped ENNReal BigOperators

set_option maxHeartbeats 1000000

/-- Integrating reciprocal coordinates over a half-open box gives the product
of logarithmic increments, in any finite dimension. -/
theorem box_reciprocal_integral_m4x8 {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    (∫ α in Set.pi Set.univ (fun i => Ioc (a i) (b i)), ∏ i, (α i)⁻¹) =
      ∏ i, (Real.log (b i) - Real.log (a i)) := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← intervalIntegral.integral_of_le (hab i), integral_inv_of_pos (ha i) ((ha i).trans_le (hab i)),
    Real.log_div ((ha i).trans_le (hab i)).ne' (ha i).ne']

/-- The reciprocal residual weight varies at a controlled rate on the simplex,
in any finite dimension. -/
theorem residual_weight_variation_m4x8 {d : ℕ} (α β : Fin d → ℝ) {η δ : ℝ}
    (hη : 0 < η) (hα : η ≤ 1 - ∑ i, α i) (hβ : η ≤ 1 - ∑ i, β i)
    (hδ : 0 ≤ δ) (hclose : ∀ i, |α i - β i| ≤ δ) :
    |(1 - ∑ i, α i)⁻¹ - (1 - ∑ i, β i)⁻¹| ≤ (d : ℝ) * δ / η ^ 2 := by
  let r := 1 - ∑ i, α i
  let s := 1 - ∑ i, β i
  have hr : 0 < r := hη.trans_le hα
  have hs : 0 < s := hη.trans_le hβ
  have hsum : |(∑ i, α i) - ∑ i, β i| ≤ (d : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |α i - β i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ => hclose i
      _ = (d : ℝ) * δ := by simp [nsmul_eq_mul]
  have hgap : s - r = (∑ i, α i) - ∑ i, β i := by dsimp [r, s]; ring
  have hprod : η ^ 2 ≤ r * s := by
    rw [pow_two]
    exact mul_le_mul hα hβ hη.le hr.le
  change |r⁻¹ - s⁻¹| ≤ _
  rw [show r⁻¹ - s⁻¹ = (s - r) / (r * s) by field_simp, abs_div,
    abs_of_pos (mul_pos hr hs), hgap]
  exact (div_le_div_of_nonneg_right hsum (mul_nonneg hr.le hs.le)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)

/-- Equal-width half-open boxes partition an exponent box in any finite
dimension, and points in a common cell differ by at most one mesh width. -/
theorem uniform_grid_boxes_m4x8 {d : ℕ} {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    let δ := (b - a) / N
    let edge (j : ℕ) := a + (j : ℝ) * δ
    let box (j : Fin d → ℕ) := Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))
    let S := Fintype.piFinset (fun _ : Fin d => Finset.range N)
    (⋃ j ∈ S, box j) = Set.pi Set.univ (fun _ : Fin d => Ioc a b) ∧
      Set.Pairwise (↑S) (fun j k => Disjoint (box j) (box k)) ∧
      (∀ j, ∀ α ∈ box j, ∀ β ∈ box j, ∀ i, |α i - β i| ≤ δ) := by
  classical
  intro δ edge box S
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hN0
  have he0 : edge 0 = a := by simp [edge]
  have heN : edge N = b := by
    dsimp [edge, δ]
    field_simp
    ring
  have he : Monotone edge := by
    intro i j hij
    dsimp [edge]
    gcongr
  have hcell (j : Fin d → ℕ) (hj : j ∈ S) (α : Fin d → ℝ) (hα : α ∈ box j) (i : Fin d) :
      α i ∈ Ioc a b := by
    have hjN := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i)
    obtain ⟨hlo, hhi⟩ := hα i (Set.mem_univ _)
    have hl : a ≤ edge (j i) := by rw [← he0]; exact he (Nat.zero_le (j i))
    have hu : edge (j i + 1) ≤ b := by rw [← heN]; exact he (by omega)
    exact ⟨hl.trans_lt hlo, hhi.trans hu⟩
  refine ⟨?_, ?_, ?_⟩
  · ext α
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hα⟩ i _
      exact hcell j hj α hα i
    · intro hα
      have hin (i : Fin d) := T131C5Grid866.exponent_cell_index hab hN
        (hα i (Set.mem_univ _)).1 (hα i (Set.mem_univ _)).2
      choose j hj using fun i => ExistsUnique.exists (hin i)
      refine ⟨j, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hj i).1, ?_⟩
      intro i _
      exact (hj i).2
  · intro j hj k hk hne
    rw [Set.disjoint_left]
    intro α hjα hkα
    apply hne
    funext i
    have hin := hcell j hj α hjα i
    have h := T131C5Grid866.exponent_cell_index hab hN hin.1 hin.2
    exact h.unique
      ⟨Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i), hjα i (Set.mem_univ _)⟩
      ⟨Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i), hkα i (Set.mem_univ _)⟩
  · intro j α hα β hβ i
    obtain ⟨hαl, hαr⟩ := hα i (Set.mem_univ _)
    obtain ⟨hβl, hβr⟩ := hβ i (Set.mem_univ _)
    have hedge : edge (j i + 1) = edge (j i) + δ := by
      dsimp [edge]
      push_cast
      ring
    rw [hedge] at hαr hβr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Volume of a thin band of a nonconstant linear inequality inside an
exponent box in any finite positive dimension. -/
theorem polytope_band_volume_le_m4x8 {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (ha : a j ≠ 0) (b l u δ : ℝ) :
    volume {α : Fin (n + 1) → ℝ | (∀ i, α i ∈ Icc l u) ∧ |(∑ i, a i * α i) - b| ≤ δ} ≤
      ENNReal.ofReal (2 * δ / |a j|) * ENNReal.ofReal (u - l) ^ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Icc l u)
  let center (y : Fin n → ℝ) := (b - ∑ i, a (j.succAbove i) * y i) / a j
  let r := δ / |a j|
  let E : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.2 ∈ B ∧ p.1 ∈ Icc (center p.2 - r) (center p.2 + r)}
  have hB : MeasurableSet B :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc
  have hc : Measurable center := by fun_prop
  have hE : MeasurableSet E := by
    have hL : Measurable fun p : ℝ × (Fin n → ℝ) => center p.2 - r :=
      (hc.comp measurable_snd).sub measurable_const
    have hU : Measurable fun p : ℝ × (Fin n → ℝ) => center p.2 + r :=
      (hc.comp measurable_snd).add measurable_const
    exact (hB.preimage measurable_snd).inter
      ((measurableSet_le hL measurable_fst).inter (measurableSet_le measurable_fst hU))
  have hcontain : {α : Fin (n + 1) → ℝ | (∀ i, α i ∈ Icc l u) ∧ |(∑ i, a i * α i) - b| ≤ δ} ⊆
      e ⁻¹' E := by
    intro α hα
    obtain ⟨hbox, hband⟩ := hα
    change (fun i : Fin n => α (j.succAbove i)) ∈ B ∧
      α j ∈ Icc (center (fun i => α (j.succAbove i)) - r)
        (center (fun i => α (j.succAbove i)) + r)
    refine ⟨Set.mem_pi.mpr fun i _ => hbox _, ?_⟩
    let c := center (fun i => α (j.succAbove i))
    have hsum : a j * (α j - c) = (∑ i, a i * α i) - b := by
      rw [j.sum_univ_succAbove (fun i => a i * α i)]
      dsimp [c, center]
      field_simp [ha]
      ring
    have hdist : |α j - c| ≤ r := by
      apply (le_div_iff₀ (abs_pos.mpr ha)).mpr
      rw [mul_comm, ← abs_mul, hsum]
      exact hband
    exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  have hvolB : volume B = ENNReal.ofReal (u - l) ^ n := by
    change volume (Set.pi (Set.univ : Set (Fin n)) fun _ => Icc l u) = _
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfiber (y : Fin n → ℝ) :
      (volume : Measure ℝ) ((fun t => (t, y)) ⁻¹' E) =
        B.indicator (fun _ => ENNReal.ofReal (2 * δ / |a j|)) y := by
    by_cases hy : y ∈ B
    · have heq : (fun t : ℝ => (t, y)) ⁻¹' E = Icc (center y - r) (center y + r) := by
        ext t
        simp [E, hy]
      rw [heq, indicator_of_mem hy, Real.volume_Icc]
      congr 1
      dsimp [r]
      ring
    · have heq : (fun t : ℝ => (t, y)) ⁻¹' E = ∅ := by
        ext t
        simp [E, hy]
      rw [heq, measure_empty, indicator_of_notMem hy]
  calc
    _ ≤ volume (e ⁻¹' E) := measure_mono hcontain
    _ = volume E := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).measure_preimage hE.nullMeasurableSet
    _ = ENNReal.ofReal (2 * δ / |a j|) * ENNReal.ofReal (u - l) ^ n := by
      change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) E = _
      rw [Measure.prod_apply_symm hE]
      simp_rw [hfiber]
      rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, hvolB]

/-- One-dimensional cell mass errors control a weighted product over any finite
collection of cells in any dimension. -/
theorem cell_product_error_m4x8 {n : ℕ} {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (R : Finset (Fin (n + 1) → ι)) (hR : R ⊆ Fintype.piFinset (fun _ : Fin (n + 1) => I))
    (u v : ι → ℝ) (hu : ∀ i ∈ I, 0 ≤ u i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (f : (Fin (n + 1) → ι) → ℝ) {B M E : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ R, |f p| ≤ B)
    (hM : (∑ i ∈ I, max (u i) (v i)) ≤ M)
    (hE : (∑ i ∈ I, |u i - v i|) ≤ E) :
    |(∑ p ∈ R, f p * ∏ i, u (p i)) - (∑ p ∈ R, f p * ∏ i, v (p i))| ≤
      (2 * (n + 1 : ℕ) : ℝ) * B * M ^ n * E := by
  classical
  let P := Fintype.piFinset (fun _ : Fin (n + 1) => I)
  let w : ι → ℝ := fun i => max (u i) (v i)
  let U : ℝ := ∑ i ∈ I, u i
  let V : ℝ := ∑ i ∈ I, v i
  let W : ℝ := ∑ i ∈ I, w i
  have hU : 0 ≤ U := Finset.sum_nonneg hu
  have hV : 0 ≤ V := Finset.sum_nonneg hv
  have hUW : U ≤ W := Finset.sum_le_sum fun i _ => le_max_left _ _
  have hVW : V ≤ W := Finset.sum_le_sum fun i _ => le_max_right _ _
  have hW : 0 ≤ W := hU.trans hUW
  have hE0 : 0 ≤ E := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans hE
  have hdiffU : W - U ≤ E := by
    change (∑ i ∈ I, w i) - (∑ i ∈ I, u i) ≤ E
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hE
    apply (sub_le_iff_le_add).2
    exact max_le (by linarith [abs_nonneg (u i - v i)]) (by linarith [neg_abs_le (u i - v i)])
  have hdiffV : W - V ≤ E := by
    change (∑ i ∈ I, w i) - (∑ i ∈ I, v i) ≤ E
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hE
    apply (sub_le_iff_le_add).2
    exact max_le (by linarith [le_abs_self (u i - v i)]) (by linarith [abs_nonneg (u i - v i)])
  have hpoint (p : Fin (n + 1) → ι) (hp : p ∈ P) :
      |(∏ i, u (p i)) - ∏ i, v (p i)| ≤
        ((∏ i, w (p i)) - ∏ i, u (p i)) + ((∏ i, w (p i)) - ∏ i, v (p i)) := by
    have hpi : ∀ j, p j ∈ I := Fintype.mem_piFinset.mp hp
    have hpu : (∏ i, u (p i)) ≤ ∏ i, w (p i) :=
      Finset.prod_le_prod₀ (fun i _ => hu (p i) (hpi i)) (fun _ _ => le_max_left _ _)
    have hpv : (∏ i, v (p i)) ≤ ∏ i, w (p i) :=
      Finset.prod_le_prod₀ (fun i _ => hv (p i) (hpi i)) (fun _ _ => le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith
  have hbox (k : ι → ℝ) :
      ∑ p ∈ P, ∏ i, k (p i) = (∑ i ∈ I, k i) ^ (n + 1) := by
    change (∑ p ∈ Fintype.piFinset (fun _ : Fin (n + 1) => I), ∏ i, k (p i)) = _
    rw [← Finset.prod_univ_sum (fun _ : Fin (n + 1) => I) (fun _ i => k i)]
    simp
  have hpower (D : ℝ) (hD : 0 ≤ D) (hDW : D ≤ W) (hd : W - D ≤ E) :
      W ^ (n + 1) - D ^ (n + 1) ≤ E * (n + 1 : ℕ) * M ^ n := by
    have hpow := abs_pow_sub_pow_le (a := W) (b := D) (n := n + 1)
    have hmax : max |W| |D| = W := by
      rw [abs_of_nonneg hW, abs_of_nonneg hD]
      exact max_eq_left hDW
    have hleft : |W ^ (n + 1) - D ^ (n + 1)| = W ^ (n + 1) - D ^ (n + 1) :=
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hD hDW (n + 1)))
    have habs : |W - D| = W - D := abs_of_nonneg (sub_nonneg.mpr hDW)
    rw [hleft, hmax, habs, Nat.add_sub_cancel] at hpow
    refine hpow.trans ?_
    · have hMn : W ^ n ≤ M ^ n := by
        apply pow_le_pow_left₀ hW hM n
      calc
        (W - D) * ((n + 1 : ℕ) : ℝ) * W ^ n
            ≤ E * ((n + 1 : ℕ) : ℝ) * W ^ n := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hd (by positivity)) (pow_nonneg hW n)
        _ ≤ E * ((n + 1 : ℕ) : ℝ) * M ^ n := by gcongr
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ R, |f p * (∏ i, u (p i)) - f p * (∏ i, v (p i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ R, B * |(∏ i, u (p i)) - ∏ i, v (p i)| := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf p hp) (abs_nonneg _)
    _ ≤ ∑ p ∈ P, B * |(∏ i, u (p i)) - ∏ i, v (p i)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => mul_nonneg hB (abs_nonneg _)
    _ ≤ ∑ p ∈ P, B * (((∏ i, w (p i)) - ∏ i, u (p i)) +
        ((∏ i, w (p i)) - ∏ i, v (p i))) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) hB
    _ = B * ((W ^ (n + 1) - U ^ (n + 1)) + (W ^ (n + 1) - V ^ (n + 1))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hbox, hbox, hbox]
    _ ≤ B * (E * (n + 1 : ℕ) * M ^ n + E * (n + 1 : ℕ) * M ^ n) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (hpower U hU hUW hdiffU)
        (hpower V hV hVW hdiffV)) hB
    _ = (2 * (n + 1 : ℕ) : ℝ) * B * M ^ n * E := by ring


/-- Bound on the reciprocal-coordinate measure of a positive box. -/
theorem reciprocal_measure_le_m4x8 {d : ℕ} {a : ℝ} (ha : 0 < a) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) (hpos : ∀ α ∈ s, ∀ i, a ≤ α i) :
    (volume.withDensity fun α : Fin d → ℝ => ENNReal.ofReal (∏ i, (α i)⁻¹)) s ≤
      ENNReal.ofReal ((a⁻¹) ^ d) * volume s := by
  rw [withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal ((a⁻¹) ^ d) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with α hα
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∏ _i : Fin d, a⁻¹ := Finset.prod_le_prod₀
          (fun i _ => inv_nonneg.mpr (ha.trans_le (hpos α hα i)).le)
          (fun i _ => inv_anti₀ ha (hpos α hα i))
        _ = (a⁻¹) ^ d := by simp
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Integrating against the reciprocal-coordinate measure multiplies the
integrand by the product of inverse coordinates. -/
theorem reciprocal_setIntegral_m4x8 {d : ℕ} {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    (hpos : ∀ α ∈ s, ∀ i, 0 < α i) (f : (Fin d → ℝ) → ℝ) :
    (∫ α in s, f α ∂(volume.withDensity fun α : Fin d → ℝ =>
        ENNReal.ofReal (∏ i, (α i)⁻¹))) =
      ∫ α in s, (∏ i, (α i)⁻¹) * f α := by
  let g (α : Fin d → ℝ) := ∏ i, (α i)⁻¹
  have hg : Measurable g := Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).inv
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    hg.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  apply setIntegral_congr_fun hs
  intro α hα
  change (ENNReal.ofReal (∏ i, (α i)⁻¹)).toReal * f α = _
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hpos α hα i).le)]

/-- The reciprocal-coordinate measure of a half-open exponent box is the
product of its logarithmic increments. -/
theorem reciprocal_box_real_m4x8 {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    (volume.withDensity fun α : Fin d → ℝ => ENNReal.ofReal (∏ i, (α i)⁻¹)).real
        (Set.pi Set.univ (fun i => Ioc (a i) (b i))) =
      ∏ i, (Real.log (b i) - Real.log (a i)) := by
  let S := Set.pi Set.univ (fun i => Ioc (a i) (b i))
  have hS : MeasurableSet S :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hpos : ∀ α ∈ S, ∀ i, 0 < α i :=
    fun α hα i => (ha i).trans (hα i (Set.mem_univ _)).1
  rw [← setIntegral_one_eq_measureReal, reciprocal_setIntegral_m4x8 hS hpos]
  simp only [mul_one]
  exact box_reciprocal_integral_m4x8 a b ha hab

open scoped Classical in
/-- The product atomic measure of a finite set of prime coordinates. -/
theorem atomic_pi_box_real_m4x8 {d : ℕ} (F : Finset ℕ) (z w : ℕ → ℝ)
    (hw : ∀ p ∈ F, 0 ≤ w p) (s : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (Measure.pi fun _ : Fin d =>
        ∑ p ∈ F, ENNReal.ofReal (w p) • Measure.dirac (z p)).real
        (Set.pi Set.univ s) =
      ∏ i, ∑ p ∈ F.filter (fun p => z p ∈ s i), w p := by
  classical
  let μ := Measure.pi fun _ : Fin d =>
    ∑ p ∈ F, ENNReal.ofReal (w p) • Measure.dirac (z p)
  let T := Fintype.piFinset (fun _ : Fin d => F)
  let R := Set.pi Set.univ s
  have hRm : MeasurableSet R :=
    MeasurableSet.pi (Set.to_countable _) fun i _ => hs i
  have hInt : (∫ y, R.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real R := by
    rw [integral_indicator hRm]
    exact setIntegral_one_eq_measureReal
  have hsum := T131PrimeMeasure1208.integral_pi_finset_atoms (ι := Fin d)
    (p := F) (a := z) (w := w) hw (fun y => R.indicator (fun _ => (1 : ℝ)) y)
  change (∫ y, R.indicator (fun _ => (1 : ℝ)) y ∂μ) =
    ∑ t ∈ T, (∏ i, w (t i)) * R.indicator (fun _ => (1 : ℝ)) (fun i => z (t i)) at hsum
  rw [← hInt, hsum]
  have hite : (∑ t ∈ T, (∏ i, w (t i)) * R.indicator (fun _ => (1 : ℝ)) (fun i => z (t i))) =
      ∑ t ∈ T, if (fun i => z (t i)) ∈ R then ∏ i, w (t i) else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : (fun i => z (t i)) ∈ R
    · simp [Set.indicator_of_mem h, h]
    · simp [Set.indicator_of_notMem h, h]
  rw [hite, ← Finset.sum_filter]
  have hfilter : T.filter (fun t => (fun i => z (t i)) ∈ R) =
      Fintype.piFinset (fun i : Fin d => F.filter (fun p => z p ∈ s i)) := by
    ext t
    simp only [T, R, Finset.mem_filter, Fintype.mem_piFinset, Set.mem_pi,
      Set.mem_univ, forall_const]
    constructor
    · rintro ⟨hT, hR⟩
      exact fun i => ⟨hT i, hR i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [hfilter]
  exact (Finset.prod_univ_sum (t := fun i : Fin d => F.filter (fun p => z p ∈ s i))
    (f := fun (_ : Fin d) (p : ℕ) => w p)).symm

/-- On a uniform exponent mesh in any finite dimension, the reciprocal masses
of primes may be replaced by logarithmic increments in any weighted collection
of boxes, with an explicit error. -/
theorem uniform_prime_grid_error_m4x8 {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ N : ℕ, 0 < N →
      let δ := (b - a) / N
      let edge (j : ℕ) := a + (j : ℝ) * δ
      let u (j : ℕ) := ∑ p ∈ (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime,
        (1 : ℝ) / p
      let v (j : ℕ) := Real.log (edge (j + 1)) - Real.log (edge j)
      let E := C * (Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) + δ ^ 2 * Real.log x)
      δ * Real.log x ≤ 1 →
      ∀ (S : Finset (Fin (n + 1) → ℕ)),
        S ⊆ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range N) →
      ∀ (f : (Fin (n + 1) → ℕ) → ℝ) (B : ℝ), 0 ≤ B → (∀ p ∈ S, |f p| ≤ B) →
        |(∑ p ∈ S, f p * ∏ i, u (p i)) - (∑ p ∈ S, f p * ∏ i, v (p i))| ≤
          (2 * (n + 1 : ℕ) : ℝ) * B * (Real.log b - Real.log a + N * E) ^ n * (N * E) := by
  obtain ⟨C, X, hC, hX⟩ := T131PrimeWindow866.prime_reciprocal_exponent_cell_error ha
  refine ⟨C, X, hC, fun x hx N hN => ?_⟩
  intro δ edge u v E hmesh S hS f B hB hf
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hN0.le
  have haedge (j : ℕ) : a ≤ edge j := le_add_of_nonneg_right (by positivity)
  have hedge (j : ℕ) : edge (j + 1) - edge j = δ := by
    dsimp [edge]
    push_cast
    ring
  have hmono (j : ℕ) : edge j ≤ edge (j + 1) := by linarith [hedge j]
  have hcell (j : ℕ) : |u j - v j| ≤ E := by
    have hscaled : (edge (j + 1) - edge j) * Real.log x ≤ 1 := by
      rwa [hedge]
    have h := hX x hx (edge j) (edge (j + 1)) (haedge j) (hmono j) hscaled
    rw [hedge] at h
    exact h
  have hu (j : ℕ) : 0 ≤ u j := Finset.sum_nonneg fun _ _ => by positivity
  have hv (j : ℕ) : 0 ≤ v j :=
    sub_nonneg.mpr (Real.log_le_log (ha.trans_le (haedge j)) (hmono j))
  have hvsum : ∑ j ∈ Finset.range N, v j = Real.log b - Real.log a := by
    change (∑ j ∈ Finset.range N, ((fun k => Real.log (edge k)) (j + 1) -
      (fun k => Real.log (edge k)) j)) = _
    rw [Finset.sum_range_sub (fun j => Real.log (edge j)) N]
    have hleft : edge 0 = a := by simp [edge]
    have hright : edge N = b := by
      dsimp [edge, δ]
      field_simp
      ring
    rw [hleft, hright]
  have hEsum : (∑ j ∈ Finset.range N, |u j - v j|) ≤ N * E := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, E := Finset.sum_le_sum fun j _ => hcell j
      _ = _ := by simp [nsmul_eq_mul]
  have hMs : (∑ j ∈ Finset.range N, max (u j) (v j)) ≤ Real.log b - Real.log a + N * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (v j + |u j - v j|) := by
        apply Finset.sum_le_sum
        intro j _
        exact max_le (by linarith [le_abs_self (u j - v j)]) (by linarith [abs_nonneg (u j - v j)])
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, hvsum]
        gcongr
  exact cell_product_error_m4x8 (Finset.range N) S hS u v
    (fun j _ => hu j) (fun j _ => hv j) f hB hf hMs hEsum

/-- A finite system of strict or non-strict affine inequalities defines a
measurable subset of any finite-dimensional Euclidean space. -/
theorem polytope_measurable_m4x8 {n m : ℕ} (A : Fin m → Fin (n + 1) → ℝ)
    (b : Fin m → ℝ) (strict : Fin m → Bool) :
    MeasurableSet {α : Fin (n + 1) → ℝ |
      ∀ r : Fin m, if strict r then (∑ i, A r i * α i) < b r
        else (∑ i, A r i * α i) ≤ b r} := by
  have hset : {α : Fin (n + 1) → ℝ |
      ∀ r : Fin m, if strict r then (∑ i, A r i * α i) < b r
        else (∑ i, A r i * α i) ≤ b r} =
      ⋂ r : Fin m, {α : Fin (n + 1) → ℝ |
        if strict r then (∑ i, A r i * α i) < b r
        else (∑ i, A r i * α i) ≤ b r} := by
    ext α
    simp
  rw [hset]
  refine MeasurableSet.iInter (fun r : Fin m => ?_)
  by_cases h : strict r = true
  · simp only [h, ite_true]
    exact measurableSet_lt
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
      measurable_const
  · simp only [Bool.eq_false_iff.mpr h, ite_false]
    exact measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
      measurable_const

open scoped Classical in
/-- General affine prime-cell Riemann approximation in any finite positive
dimension. The region P is given by finitely many strict or non-strict affine
inequalities, lies in the box (l,u]^d and keeps residual exponent at least eta.
-/
theorem prime_polytope_density_m4x8
    {n m : ℕ} (A : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ)
    (strict : Fin m → Bool) (P : Set (Fin (n + 1) → ℝ))
    (hPdef : ∀ α : Fin (n + 1) → ℝ, α ∈ P ↔ ∀ r : Fin m,
      if strict r then (∑ i, A r i * α i) < b r
      else (∑ i, A r i * α i) ≤ b r)
    {l u η Ae : ℝ} (hl : 0 < l) (hlu : l < u)
    (hulen : u - l ≤ 1) (hu1 : u ≤ 1) (hη : 0 < η)
    (hPU : ∀ α : Fin (n + 1) → ℝ, α ∈ P → ∀ i, l < α i ∧ α i ≤ u)
    (hres : ∀ α : Fin (n + 1) → ℝ, α ∈ P → η ≤ 1 - ∑ i, α i)
    (hAe : 0 ≤ Ae) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      let z (p : ℕ) := Real.log (p : ℝ) / Real.log x
      let T := (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊)).filter
        (fun p => (fun i => z (p i)) ∈ P ∧ ∀ i, (p i).Prime)
      |(∑ p ∈ T, (1 - ∑ i, z (p i))⁻¹ * ∏ i, (p i : ℝ)⁻¹) -
        ∫ α in P, 1 / ((∏ i, α i) * (1 - ∑ i, α i))| ≤ C * Real.log x ^ (-Ae) := by
  classical
  obtain ⟨C0, X0, hC0, hX0⟩ :=
    uniform_prime_grid_error_m4x8 (n := n) (a := l) (b := u) hl hlu.le
  obtain ⟨X1, hX1⟩ := T131C5Grid866.c5_mesh_error_saves_log_power (a := l) (b := u)
    hlu.le hulen hC0 hAe
  let K := l⁻¹ ^ (n + 1)
  let B := η⁻¹
  let Q := (2 * (n + 1 : ℕ) : ℝ) * (Real.log u - Real.log l + 3 * C0) ^ n * (3 * C0)
  let C := (2 * B + ((n + 1 : ℕ) : ℝ) / η ^ 2) * Q +
    2 * (((n + 1 : ℕ) : ℝ) / η ^ 2) * K +
    2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ)))
  have hB : 0 ≤ B := inv_nonneg.mpr hη.le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlog' : 0 ≤ Real.log u - Real.log l :=
    sub_nonneg.mpr (Real.log_le_log hl hlu.le)
  have hbaseQ : 0 ≤ Real.log u - Real.log l + 3 * C0 := by linarith
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hbaseQ n)) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, max (max X0 X1) 3, hC, fun x hx => ?_⟩
  intro z T
  let L := Real.log x
  let R := L ^ (-Ae)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le hx3
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL1 : 1 ≤ L := by
    rw [show L = Real.log x by rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hx3)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hAe)
  have hx₀ : X0 ≤ x := (le_max_left X0 X1).trans ((le_max_left _ _).trans hx)
  have hx₁ : X1 ≤ x := (le_max_right X0 X1).trans ((le_max_left _ _).trans hx)
  obtain ⟨N, hN, hmesh, hδR, hNE⟩ := hX1 x hx₁
  let δ := (u - l) / (N : ℝ)
  let edge (j : ℕ) := l + (j : ℝ) * δ
  let E := C0 * (Real.exp (-3 * L ^ (1 / 3 : ℝ)) + δ ^ 2 * L)
  let cell (j : Fin (n + 1) → ℕ) :=
    Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))
  let S := Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range N)
  let Fp := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let w (p : ℕ) := (p : ℝ)⁻¹
  let μ := Measure.pi fun _ : Fin (n + 1) =>
    ∑ p ∈ Fp, ENNReal.ofReal (w p) • Measure.dirac (z p)
  let ν := volume.withDensity fun α : Fin (n + 1) → ℝ =>
    ENNReal.ofReal (∏ i, (α i)⁻¹)
  let U : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (n + 1) => Ioc l u)
  let W (α : Fin (n + 1) → ℝ) := (1 - ∑ i, α i)⁻¹
  let up (j : ℕ) :=
    ∑ p ∈ (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime,
      (1 : ℝ) / p
  let vp (j : ℕ) := Real.log (edge (j + 1)) - Real.log (edge j)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlu) hN0
  have hedge (j : ℕ) : edge (j + 1) - edge j = δ := by
    dsimp [edge]
    push_cast
    ring
  have hedge0 : edge 0 = l := by simp [edge]
  have hedgeN : edge N = u := by
    dsimp [edge, δ]
    field_simp
    ring
  have hmono : Monotone edge := by
    intro i j hij
    dsimp [edge]
    gcongr
  have hlEdge (j : ℕ) : 0 < edge j := hl.trans_le (by rw [← hedge0]; exact hmono (Nat.zero_le _))
  have hboxes := uniform_grid_boxes_m4x8 (d := n + 1) hlu hN
  have hcover : (⋃ j ∈ S, cell j) = U := hboxes.1
  have hdis : Set.Pairwise (↑S) (fun j k => Disjoint (cell j) (cell k)) := hboxes.2.1
  have hclose : ∀ j, ∀ α ∈ cell j, ∀ β ∈ cell j, ∀ i, |α i - β i| ≤ δ := hboxes.2.2
  have hPm : MeasurableSet P := by
    have he : P = {α : Fin (n + 1) → ℝ | ∀ r : Fin m,
        if strict r then (∑ i, A r i * α i) < b r
        else (∑ i, A r i * α i) ≤ b r} := Set.ext fun α => hPdef α
    rw [he]
    exact polytope_measurable_m4x8 A b strict
  have hUm : MeasurableSet U :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hc (j : Fin (n + 1) → ℕ) : MeasurableSet (cell j) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  have hxcell (j : Fin (n + 1) → ℕ) (hj : j ∈ S) : cell j ⊆ U := by
    intro α hα
    rw [← hcover]
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hα⟩⟩
  have hUbox : ∀ α, α ∈ P → α ∈ U := by
    intro α hα
    intro i _
    exact hPU α hα i
  have hWm : Measurable W :=
    (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).inv
  have hWbounds (α : Fin (n + 1) → ℝ) (hα : α ∈ P) :
      0 ≤ W α ∧ W α ≤ B := by
    have hpos : 0 < 1 - ∑ i, α i := lt_of_lt_of_le hη (hres α hα)
    exact ⟨inv_nonneg.mpr hpos.le, inv_anti₀ hη (hres α hα)⟩
  let f := P.indicator W
  have hfm : Measurable f := hWm.indicator hPm
  have hf_bounds (α : Fin (n + 1) → ℝ) (hα : α ∈ U) : 0 ≤ f α ∧ f α ≤ B := by
    by_cases h : α ∈ P
    · have hb := hWbounds α h
      simpa [f, h] using hb
    · simpa [f, h] using hB
  have hvolU : volume U = ENNReal.ofReal (u - l) ^ (n + 1) := by
    simp [U, volume_pi, Measure.pi_pi, Real.volume_Ioc]
  have hvolU1 : volume U ≤ 1 := by
    rw [hvolU]
    exact pow_le_one₀ zero_le ((ENNReal.ofReal_le_ofReal hulen).trans (by simp))
  have hνU : ν U ≤ ENNReal.ofReal K := by
    refine (reciprocal_measure_le_m4x8 hl hUm
      (fun α hα i => (hα i (Set.mem_univ _)).1.le)).trans ?_
    calc
      _ ≤ ENNReal.ofReal K * 1 := by gcongr
      _ = ENNReal.ofReal K := mul_one _
  have hνfin : ν U < ∞ := hνU.trans_lt ENNReal.ofReal_lt_top
  have hfI (ρ : Measure (Fin (n + 1) → ℝ)) (hρ : ρ U < ∞) : IntegrableOn f U ρ := by
    apply Measure.integrableOn_of_bounded (M := B) hρ.ne hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hUm] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds α hα).1]
    exact (hf_bounds α hα).2
  have hμfin : μ Set.univ < ∞ := by
    change (Measure.pi fun _ : Fin (n + 1) =>
      ∑ p ∈ Fp, ENNReal.ofReal (w p) • Measure.dirac (z p)) Set.univ < ∞
    have hμ1 : ∀ _i : Fin (n + 1),
        IsFiniteMeasure (∑ p ∈ Fp, ENNReal.ofReal (w p) • Measure.dirac (z p)) := by
      intro _i
      constructor
      rw [Measure.finsetSum_apply]
      refine ENNReal.sum_lt_top.mpr fun p hp => ?_
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ (z p))]
      simp
    rw [Measure.pi_univ]
    exact ENNReal.prod_lt_top fun i _ => by
      haveI := hμ1 i
      exact IsFiniteMeasure.measure_univ_lt_top
  have hcellSet (k : ℕ) (hk : k < N) :
      Fp.filter (fun p => z p ∈ Ioc (edge k) (edge (k + 1))) =
        (Finset.Ioc ⌊x ^ edge k⌋₊ ⌊x ^ edge (k + 1)⌋₊).filter Nat.Prime := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, T131C5Grid866.prime_exponent_cell_mem hx1 p]
    constructor
    · rintro ⟨⟨hpIcc, hpp⟩, hzI⟩
      exact ⟨hpp, hzI.1, hzI.2⟩
    · rintro ⟨hpp, hlo, hhi⟩
      have hb : edge (k + 1) ≤ 1 := by
        calc edge (k + 1) ≤ edge N := hmono (by omega)
          _ = u := hedgeN
          _ ≤ 1 := hu1
      have hpUpper : p ≤ ⌊x ^ edge (k + 1)⌋₊ := Nat.le_floor (by
        have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hlogn : Real.log (p : ℝ) ≤ Real.log (x ^ edge (k + 1)) := by
          rw [Real.log_rpow hx0]
          have h1 : Real.log (p : ℝ) / Real.log x ≤ edge (k + 1) := hhi
          calc Real.log (p : ℝ) = (Real.log (p : ℝ) / Real.log x) * Real.log x := by
                field_simp [show Real.log x ≠ 0 from (Real.log_pos hx1).ne']
            _ ≤ edge (k + 1) * Real.log x := mul_le_mul_of_nonneg_right h1 hL.le
        exact (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hx0 _)).mp hlogn)
      have hopen : p ≤ ⌊x⌋₊ := by
        have hpU : (p : ℝ) ≤ x ^ edge (k + 1) :=
          (Nat.cast_le.mpr hpUpper).trans (Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le)
        have hxpow : x ^ edge (k + 1) ≤ x := by
          nth_rw 2 [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1.le hb
        exact Nat.le_floor (hpU.trans hxpow)
      exact ⟨⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hopen⟩, hpp⟩, ⟨hlo, hhi⟩⟩
  have hμbox (j : Fin (n + 1) → ℕ) (hj : j ∈ S) : μ.real (cell j) = ∏ i, up (j i) := by
    change (Measure.pi fun _ : Fin (n + 1) =>
      ∑ p ∈ Fp, ENNReal.ofReal (w p) • Measure.dirac (z p)).real
        (Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))) = _
    rw [atomic_pi_box_real_m4x8 Fp z w (fun p _ => by positivity)
      (fun i => Ioc (edge (j i)) (edge (j i + 1))) (fun _ => measurableSet_Ioc)]
    apply Finset.prod_congr rfl
    intro i _
    have hiN : j i < N := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i)
    dsimp only [up]
    have hbox : (∑ p ∈ Fp.filter (fun p => z p ∈ Ioc (edge (j i)) (edge (j i + 1))), w p) =
        (∑ p ∈ Fp.filter (fun p => z p ∈ Ioc (edge (j i)) (edge (j i + 1))),
          (fun (p : ℕ) => (1 : ℝ) / (p : ℝ)) p) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [w, one_div]
    have hsum : (∑ p ∈ Fp.filter (fun p => z p ∈ Ioc (edge (j i)) (edge (j i + 1))),
          (fun (p : ℕ) => (1 : ℝ) / (p : ℝ)) p) =
        ∑ p ∈ Finset.Ioc ⌊x ^ edge (j i)⌋₊ ⌊x ^ edge (j i + 1)⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_congr (hcellSet (j i) hiN) (fun p hp => rfl)
    convert hbox.trans hsum using 1 <;> simp
  have hνbox (j : Fin (n + 1) → ℕ) : ν.real (cell j) = ∏ i, vp (j i) := by
    change (volume.withDensity fun α : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (∏ i, (α i)⁻¹)).real
        (Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))) = _
    rw [reciprocal_box_real_m4x8 (fun i => edge (j i)) (fun i => edge (j i + 1))
      (fun i => hlEdge (j i)) (fun i => by linarith [hedge (j i)])]
  have hNE₁ : (N : ℝ) * E ≤ 3 * C0 := hNE.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ 3 * C0))
  have hNE0 : 0 ≤ (N : ℝ) * E := by dsimp [E]; positivity
  have hdisc (U1 : Finset (Fin (n + 1) → ℕ)) (hU1 : U1 ⊆ S) (g : (Fin (n + 1) → ℕ) → ℝ)
      (K0 : ℝ) (hK0 : 0 ≤ K0) (hg : ∀ j ∈ U1, |g j| ≤ K0) :
      |(∑ j ∈ U1, g j * μ.real (cell j)) - (∑ j ∈ U1, g j * ν.real (cell j))| ≤
        K0 * (Q * R) := by
    have hm := hX0 x hx₀ N hN hmesh U1 hU1 g K0 hK0 hg
    have he1 : (∑ j ∈ U1, g j * μ.real (cell j)) =
        ∑ j ∈ U1, g j * ∏ i, up (j i) :=
      Finset.sum_congr rfl fun j hj => by rw [hμbox j (hU1 hj)]
    have he2 : (∑ j ∈ U1, g j * ν.real (cell j)) =
        ∑ j ∈ U1, g j * ∏ i, vp (j i) :=
      Finset.sum_congr rfl fun j _ => by rw [hνbox j]
    rw [he1, he2]
    refine hm.trans ?_
    have hbase : Real.log u - Real.log l + (N : ℝ) * E ≤
        Real.log u - Real.log l + 3 * C0 := by linarith [hNE₁]
    have hbase0 : 0 ≤ Real.log u - Real.log l + (N : ℝ) * E := by positivity
    have hpow := pow_le_pow_left₀ hbase0 hbase n
    have hcoef : (0 : ℝ) ≤ (2 * (n + 1 : ℕ) : ℝ) * K0 := by positivity
    have hprod := mul_le_mul hpow hNE (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod hcoef
    calc
      _ ≤ (2 * (n + 1 : ℕ) : ℝ) * K0 *
            (Real.log u - Real.log l + 3 * C0) ^ n * (3 * C0 * R) := by
        calc
          (2 * (n + 1 : ℕ) : ℝ) * K0 *
                (Real.log u - Real.log l + (N : ℝ) * E) ^ n * ((N : ℝ) * E)
              = (2 * (n + 1 : ℕ) : ℝ) * K0 *
                  ((Real.log u - Real.log l + (N : ℝ) * E) ^ n * ((N : ℝ) * E)) := by ring
          _ ≤ (2 * (n + 1 : ℕ) : ℝ) * K0 *
                ((Real.log u - Real.log l + 3 * C0) ^ n * (3 * C0 * R)) := hmul
          _ = _ := by ring
      _ = K0 * (Q * R) := by dsimp [Q]; ring
  let pt (j : Fin (n + 1) → ℕ) : Fin (n + 1) → ℝ :=
    if h : (cell j ∩ P).Nonempty then Classical.choose h else 0
  let q (j : Fin (n + 1) → ℕ) : ℝ :=
    if h : (cell j ∩ P).Nonempty then W (Classical.choose h) else 0
  let Hc : ℝ := ((n + 1 : ℕ) : ℝ) * δ / η ^ 2
  have hHc : 0 ≤ Hc := by dsimp [Hc]; positivity
  let Tbd := S.filter fun j => (cell j ∩ P).Nonempty ∧ (cell j \ P).Nonempty
  have hTbd : Tbd ⊆ S := Finset.filter_subset _ _
  have hq (j : Fin (n + 1) → ℕ) (hj : j ∈ S) : |q j| ≤ B := by
    by_cases h : (cell j ∩ P).Nonempty
    · have hpt := Classical.choose_spec h
      have hb := hWbounds _ hpt.2
      simpa only [q, dif_pos h, abs_of_nonneg hb.1] using hb.2
    · simpa only [q, dif_neg h, abs_zero] using hB
  have herr : ∀ j ∈ S, ∀ α ∈ cell j, |f α - q j| ≤ Hc + if j ∈ Tbd then B else 0 := by
    intro j hj α hα
    by_cases hn : (cell j ∩ P).Nonempty
    · have hpt := Classical.choose_spec hn
      rw [show q j = W (Classical.choose hn) by exact dif_pos hn]
      by_cases hin : α ∈ P
      · rw [show f α = W α by exact Set.indicator_of_mem hin _]
        have hvar := residual_weight_variation_m4x8 α (Classical.choose hn) hη
          (hres α hin) (hres (Classical.choose hn) hpt.2) hδ.le
          (hclose j α hα (Classical.choose hn) hpt.1)
        have hle : |W α - W (Classical.choose hn)| ≤ Hc := by
          simpa only [W, Hc] using hvar
        exact hle.trans (le_add_of_nonneg_right (by split <;> positivity))
      · have hjT : j ∈ Tbd := Finset.mem_filter.mpr ⟨hj, hn, ⟨α, hα, hin⟩⟩
        rw [show f α = 0 by exact Set.indicator_of_notMem hin _, ite_eq_left hjT, zero_sub, abs_neg]
        have hb := hWbounds (Classical.choose hn) hpt.2
        have hle : |W (Classical.choose hn)| ≤ B := by
          rw [abs_of_nonneg hb.1]; exact hb.2
        exact hle.trans (le_add_of_nonneg_left hHc)
    · have hin : α ∉ P := fun h => hn ⟨α, hα, h⟩
      rw [show q j = 0 by exact dif_neg hn, show f α = 0 by exact Set.indicator_of_notMem hin _,
        sub_zero, abs_zero]
      exact add_nonneg hHc (by split <;> positivity)
  have hmSum (J : Finset (Fin (n + 1) → ℕ)) (hJ : J ⊆ S) :
      (∑ j ∈ J, ν.real (cell j)) = ν.real (⋃ j ∈ J, cell j) :=
    (measureReal_biUnion_finset (fun j hj k hk hne => hdis (hJ hj) (hJ hk) hne)
      (fun j _ => hc j) (fun j hj => ((measure_mono (hxcell j (hJ hj))).trans_lt hνfin).ne)).symm
  have hM : ∑ j ∈ S, ν.real (cell j) ≤ K := by
    rw [hmSum S (fun _ hj => hj), hcover, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hνU).trans_eq (ENNReal.toReal_ofReal hK)
  let L1row (r : Fin m) := ∑ i, |A r i|
  let Band (r : Fin m) : Set (Fin (n + 1) → ℝ) :=
    if h : ∃ j : Fin (n + 1), A r j ≠ 0 then
      {γ : Fin (n + 1) → ℝ | (∀ i, γ i ∈ Icc l u) ∧
        |(∑ i, A r i * γ i) - b r| ≤ 4 * δ * L1row r}
    else ∅
  have hFbound : (⋃ j ∈ Tbd, cell j) ⊆ ⋃ r : Fin m, Band r := by
    intro γ hγ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hγ
    obtain ⟨hjT, hγcell⟩ := mem_iUnion.mp hj
    obtain ⟨hjS, hPne, hcomp⟩ := Finset.mem_filter.mp hjT
    obtain ⟨α, hαcell, hαP⟩ := hPne
    obtain ⟨β, hβcell, hβnotP⟩ := hcomp
    have hαcond := (hPdef α).mp hαP
    have hβnot : ¬ ∀ r : Fin m,
        if strict r then (∑ i, A r i * β i) < b r
        else (∑ i, A r i * β i) ≤ b r := fun hcon => hβnotP ((hPdef β).mpr hcon)
    push Not at hβnot
    obtain ⟨r, hr⟩ := hβnot
    have hrow : ∃ k : Fin (n + 1), A r k ≠ 0 := by
      by_contra hz
      push Not at hz
      have h0 : (∑ i, A r i * α i) = 0 := by simp [hz]
      have h1 : (∑ i, A r i * β i) = 0 := by simp [hz]
      have hαr := hαcond r
      by_cases hs : strict r = true
      · simp [hs, h1] at hr
        simp [hs, h0] at hαr
        linarith
      · have hs' : strict r = false := Bool.eq_false_iff.mpr hs
        simp [hs', h1] at hr
        simp [hs', h0] at hαr
        linarith
    have hrel : (∑ i, A r i * α i) ≤ b r ∧ b r ≤ (∑ i, A r i * β i) := by
      have hαr := hαcond r
      by_cases hs : strict r = true
      · simp [hs] at hαr
        simp [hs] at hr
        exact ⟨le_of_lt hαr, hr⟩
      · have hs' : strict r = false := Bool.eq_false_iff.mpr hs
        simp [hs'] at hαr
        simp [hs'] at hr
        exact ⟨hαr, le_of_lt hr⟩
    have hdist (η' : Fin (n + 1) → ℝ) (hη' : ∀ i, |γ i - η' i| ≤ δ) :
        |(∑ i, A r i * γ i) - ∑ i, A r i * η' i| ≤ δ * L1row r := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, |A r i * γ i - A r i * η' i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |A r i| * |γ i - η' i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |A r i| * δ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hη' i) (abs_nonneg _)
        _ = δ * L1row r := by
          rw [← Finset.sum_mul]
          dsimp [L1row]
          ring
    have hγα : |(∑ i, A r i * γ i) - ∑ i, A r i * α i| ≤ δ * L1row r :=
      hdist α (fun i => hclose j γ hγcell α hαcell i)
    have hγβ : |(∑ i, A r i * γ i) - ∑ i, A r i * β i| ≤ δ * L1row r :=
      hdist β (fun i => hclose j γ hγcell β hβcell i)
    have hL1 : 0 ≤ L1row r := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbandineq : |(∑ i, A r i * γ i) - b r| ≤ 4 * δ * L1row r := by
      have hαb : |(∑ i, A r i * α i) - b r| ≤ 2 * δ * L1row r := by
        rw [abs_of_nonpos (by linarith [hrel.1])]
        have h1 : b r - (∑ i, A r i * α i) ≤
            (∑ i, A r i * β i) - (∑ i, A r i * α i) := by linarith [hrel.2]
        have h2 : |(∑ i, A r i * β i) - (∑ i, A r i * α i)| ≤
            2 * δ * L1row r := by
          rw [show (∑ i, A r i * β i) - (∑ i, A r i * α i) =
            ((∑ i, A r i * β i) - ∑ i, A r i * γ i) +
              ((∑ i, A r i * γ i) - ∑ i, A r i * α i) by ring]
          calc
            _ ≤ |(∑ i, A r i * β i) - ∑ i, A r i * γ i| +
                  |(∑ i, A r i * γ i) - ∑ i, A r i * α i| := abs_add_le _ _
            _ ≤ δ * L1row r + δ * L1row r := by
              rw [abs_sub_comm (∑ i, A r i * β i) (∑ i, A r i * γ i)]
              exact add_le_add hγβ hγα
            _ = 2 * δ * L1row r := by ring
        linarith [h1, (le_abs_self ((∑ i, A r i * β i) - (∑ i, A r i * α i))).trans h2]
      calc
        _ ≤ |(∑ i, A r i * γ i) - ∑ i, A r i * α i| +
              |(∑ i, A r i * α i) - b r| := by
            rw [show (∑ i, A r i * γ i) - b r =
              ((∑ i, A r i * γ i) - ∑ i, A r i * α i) +
                ((∑ i, A r i * α i) - b r) by ring]
            exact abs_add_le _ _
        _ ≤ δ * L1row r + 2 * δ * L1row r := add_le_add hγα hαb
        _ ≤ 4 * δ * L1row r := by nlinarith [hL1, hδ]
    apply mem_iUnion.mpr
    refine ⟨r, ?_⟩
    rw [show Band r = {γ : Fin (n + 1) → ℝ | (∀ i, γ i ∈ Icc l u) ∧
        |(∑ i, A r i * γ i) - b r| ≤ 4 * δ * L1row r} by simp only [Band, dif_pos hrow]]
    refine ⟨?_, hbandineq⟩
    intro i
    have hγU := hxcell j hjS hγcell
    exact ⟨le_of_lt (hγU i (Set.mem_univ _)).1, (hγU i (Set.mem_univ _)).2⟩
  have hBandvol (r : Fin m) : volume (Band r) ≤
      ENNReal.ofReal (8 * ((n + 1 : ℕ) : ℝ) * δ) * ENNReal.ofReal (u - l) ^ n := by
    by_cases hrow : ∃ j : Fin (n + 1), A r j ≠ 0
    · dsimp only [Band]
      rw [dif_pos hrow]
      obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
        (fun i => |A r i|) Finset.univ_nonempty
      obtain ⟨k, hk⟩ := hrow
      have hj0 : 0 < |A r j| := (abs_pos.mpr hk).trans_le (hjmax k (Finset.mem_univ _))
      have hsum : L1row r ≤ ((n + 1 : ℕ) : ℝ) * |A r j| := by
        dsimp [L1row]
        calc
          _ ≤ ∑ _i : Fin (n + 1), |A r j| := Finset.sum_le_sum fun i _ => hjmax i (Finset.mem_univ _)
          _ = _ := by simp [nsmul_eq_mul]
      have hL1 : 0 ≤ L1row r := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hthin : 2 * (4 * δ * L1row r) / |A r j| ≤ 8 * ((n + 1 : ℕ) : ℝ) * δ := by
        apply (div_le_iff₀ hj0).2
        have hmul : 4 * δ * L1row r ≤ 4 * δ * (((n + 1 : ℕ) : ℝ) * |A r j|) := by
          apply mul_le_mul_of_nonneg_left hsum (by positivity)
        nlinarith [hmul]
      refine (measure_mono ?_).trans
        ((polytope_band_volume_le_m4x8 (A r) j (abs_pos.mp hj0) (b r) l u
          (4 * δ * L1row r)).trans ?_)
      · intro γ hγ
        exact ⟨hγ.1, hγ.2⟩
      · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hthin) (by positivity)
    · dsimp only [Band]
      rw [dif_neg hrow]
      simp
  have hpowle : ENNReal.ofReal (u - l) ^ n ≤ 1 := by
    have h1 : ENNReal.ofReal (u - l) ≤ 1 :=
      (ENNReal.ofReal_le_ofReal hulen).trans_eq (by simp)
    simpa using pow_le_one₀ (by positivity : (0 : ENNReal) ≤ ENNReal.ofReal (u - l)) h1
  have hvolF : volume (⋃ j ∈ Tbd, cell j) ≤
      ENNReal.ofReal ((m : ℝ) * (8 * ((n + 1 : ℕ) : ℝ) * δ)) := by
    calc
      _ ≤ volume (⋃ r : Fin m, Band r) := measure_mono hFbound
      _ ≤ ∑ r : Fin m, volume (Band r) := measure_iUnion_fintype_le volume Band
      _ ≤ ∑ _r : Fin m, ENNReal.ofReal (8 * ((n + 1 : ℕ) : ℝ) * δ) *
            ENNReal.ofReal (u - l) ^ n := Finset.sum_le_sum fun r _ => hBandvol r
      _ = (m : ENNReal) * (ENNReal.ofReal (8 * ((n + 1 : ℕ) : ℝ) * δ) *
            ENNReal.ofReal (u - l) ^ n) := by simp [nsmul_eq_mul]
      _ ≤ (m : ENNReal) * (ENNReal.ofReal (8 * ((n + 1 : ℕ) : ℝ) * δ) * 1) := by gcongr
      _ = ENNReal.ofReal ((m : ℝ) * (8 * ((n + 1 : ℕ) : ℝ) * δ)) := by
        rw [mul_one, ← ENNReal.ofReal_natCast (m : ℕ)]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  have hFU : (⋃ j ∈ Tbd, cell j) ⊆ U := by
    intro γ hγ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hγ
    obtain ⟨hjT, hγj⟩ := mem_iUnion.mp hj
    exact hxcell j (hTbd hjT) hγj
  have hFmeas : MeasurableSet (⋃ j ∈ Tbd, cell j) :=
    Finset.measurableSet_biUnion Tbd fun j _ => hc j
  have hV : ∑ j ∈ Tbd, ν.real (cell j) ≤
      K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ) := by
    rw [hmSum Tbd hTbd, Measure.real]
    have hνF : ν (⋃ j ∈ Tbd, cell j) ≤
        ENNReal.ofReal (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ)) := by
      have hle := reciprocal_measure_le_m4x8 hl hFmeas
        (fun α hα i => ((hFU hα) i (Set.mem_univ _)).1.le)
      refine hle.trans ?_
      calc
        ENNReal.ofReal K * volume (⋃ j ∈ Tbd, cell j)
            ≤ ENNReal.ofReal K *
                ENNReal.ofReal ((m : ℝ) * (8 * ((n + 1 : ℕ) : ℝ) * δ)) := by gcongr
        _ = ENNReal.ofReal (K * ((m : ℝ) * (8 * ((n + 1 : ℕ) : ℝ) * δ))) := by
            rw [ENNReal.ofReal_mul hK]
        _ = ENNReal.ofReal (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ)) := by
            congr 1
            ring
    have hX0' : 0 ≤ K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ) := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hνF).trans_eq
      (ENNReal.toReal_ofReal hX0')
  have hcomp := T131C5Grid866.c5_partition_compare_integrals μ ν S Tbd hTbd cell f q
    hB hHc (fun j _ => hc j) hdis
    (fun j hj => ⟨(measure_mono ((hxcell j hj).trans (subset_univ U))).trans_lt hμfin,
      (measure_mono (hxcell j hj)).trans_lt hνfin⟩)
    (by rw [hcover]; exact hfI μ ((measure_mono (subset_univ U)).trans_lt hμfin))
    (by rw [hcover]; exact hfI ν hνfin)
    hq herr hdisc hM hV
  have hchange (ρ : Measure (Fin (n + 1) → ℝ)) :
      (∫ α in U, f α ∂ρ) = ∫ α in P, W α ∂ρ := by
    rw [← integral_indicator hPm, ← integral_indicator hUm]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro α
    by_cases hα : α ∈ U
    · simp [hα, f]
    · have hαP : α ∉ P := fun h => hα (hUbox α h)
      simp [hα, hαP, f]
  have hμint : (∫ α in P, W α ∂μ) =
      ∑ p ∈ T, (1 - ∑ i, z (p i))⁻¹ * ∏ i, (p i : ℝ)⁻¹ := by
    rw [← integral_indicator hPm]
    have hpi := T131PrimeMeasure1208.integral_pi_finset_atoms (ι := Fin (n + 1))
      (p := Fp) (a := z) (w := w) (fun p _ => by positivity) (P.indicator W)
    change (∫ α, P.indicator W α ∂
      Measure.pi fun _ : Fin (n + 1) =>
        ∑ p ∈ Fp, ENNReal.ofReal (w p) • Measure.dirac (z p)) = _
    rw [hpi]
    have hpiEq : (Fintype.piFinset (fun _ : Fin (n + 1) => Fp)).filter
        (fun p => (fun i => z (p i)) ∈ P) = T := by
      ext p
      simp only [Fp, T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        forall_and]
      tauto
    rw [← hpiEq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : (fun i => z (p i)) ∈ P
    · simp only [h, true_and, Finset.mem_filter, Set.indicator_of_mem, ite_true]
      change (∏ i, w (p i)) * W (fun i => z (p i)) =
        (1 - ∑ i, z (p i))⁻¹ * ∏ i, (p i : ℝ)⁻¹
      have hW : W (fun i => z (p i)) = (1 - ∑ i, z (p i))⁻¹ := rfl
      rw [hW]
      exact mul_comm _ _
    · simp [h]
  have hνint : (∫ α in P, W α ∂ν) =
      ∫ α in P, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
    rw [reciprocal_setIntegral_m4x8 hPm
      (fun α hα i => hl.trans (hPU α hα i).1)]
    apply setIntegral_congr_fun hPm
    intro α hα
    simp only [W, ← Finset.prod_inv_distrib, one_div, mul_inv]
  have hbound : (2 * B + Hc) * (Q * R) + 2 * Hc * K +
      2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ)) ≤ C * R := by
    have hδ1 : δ ≤ 1 := hδR.trans hR1
    have hHle : Hc ≤ ((n + 1 : ℕ) : ℝ) / η ^ 2 := by
      dsimp [Hc]
      have h1 : ((n + 1 : ℕ) : ℝ) * δ / η ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * 1 / η ^ 2 := by
        gcongr
      simpa using h1
    have hterm1 : (2 * B + Hc) * (Q * R) ≤
        (2 * B + ((n + 1 : ℕ) : ℝ) / η ^ 2) * (Q * R) := by
      exact mul_le_mul_of_nonneg_right (add_le_add_right hHle (2 * B)) (mul_nonneg hQ hR)
    have hHcR : Hc ≤ (((n + 1 : ℕ) : ℝ) / η ^ 2) * R := by
      dsimp [Hc]
      have h1 : ((n + 1 : ℕ) : ℝ) * δ / η ^ 2 =
          (((n + 1 : ℕ) : ℝ) / η ^ 2) * δ := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hδR (by positivity)
    have hterm2 : 2 * Hc * K ≤ 2 * (((n + 1 : ℕ) : ℝ) / η ^ 2) * K * R := by
      calc
        2 * Hc * K ≤ 2 * ((((n + 1 : ℕ) : ℝ) / η ^ 2) * R) * K := by gcongr
        _ = 2 * (((n + 1 : ℕ) : ℝ) / η ^ 2) * K * R := by ring
    have hterm3 : 2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ)) ≤
        2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ))) * R := by
      have hfac : 8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ ≤
          8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * R := by
        apply mul_le_mul_of_nonneg_left hδR
        positivity
      calc
        2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * δ))
            ≤ 2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) * R)) := by gcongr
        _ = 2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ))) * R := by ring
    calc
      _ ≤ (2 * B + ((n + 1 : ℕ) : ℝ) / η ^ 2) * (Q * R) +
          2 * (((n + 1 : ℕ) : ℝ) / η ^ 2) * K * R +
          2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ))) * R :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = ((2 * B + ((n + 1 : ℕ) : ℝ) / η ^ 2) * Q +
          2 * (((n + 1 : ℕ) : ℝ) / η ^ 2) * K +
          2 * B * (K * (8 * ((n + 1 : ℕ) : ℝ) * (m : ℝ)))) * R := by ring
      _ = C * R := by dsimp [C]
  have hfinal := hcomp.trans hbound
  rw [hcover, hchange μ, hchange ν, hμint, hνint] at hfinal
  exact hfinal
/-- A fixed constant times the stretched exponential eventually drops below
any positive constant. -/
theorem eventually_const_mul_exp_lt_m4x8 {M C : ℝ} (hM : 0 ≤ M) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop,
      M * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) < C := by
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have hev := hroot.eventually_ge_atTop (max 1 (M / C + 1))
  filter_upwards [hev, eventually_ge_atTop (Real.exp 1)] with x hx hxexp
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hLpos : 0 < Real.log x := Real.log_pos hx1
  let u := Real.log x ^ (1 / 3 : ℝ)
  have hu1 : M / C + 1 ≤ u := (le_max_right _ _).trans hx
  have hupos : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < M / C + 1) hu1
  have hexp_ge : 1 + 3 * u ≤ Real.exp (3 * u) := by
    have := Real.add_one_le_exp (3 * u); linarith
  have hMexp : Real.exp (3 * u) = 1 / Real.exp (-3 * u) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have hinv : M / Real.exp (3 * u) < C := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have hcu : M < C * u := by
      have := mul_le_mul_of_nonneg_left hu1 hC.le
      have : C * (M / C + 1) = M + C := by field_simp [hC.ne']
      linarith
    have hle : C * u ≤ C * (1 + 3 * u) := by
      have : 0 ≤ C * (1 + 2 * u) := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hexp_ge hC.le
    linarith
  have heq : M * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) =
      M / Real.exp (3 * u) := by
    dsimp only [u]
    rw [show -3 * Real.log x ^ (1 / 3 : ℝ) = -(3 * Real.log x ^ (1 / 3 : ℝ)) by ring,
      Real.exp_neg, one_div, ← div_eq_mul_inv]
  rw [heq]
  exact hinv
/-- One-dimensional prime count in an interval above a positive power of x,
with relative length at most four reference widths. -/
theorem prime_count_window_m4x8 {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ u v : ℝ,
      x ^ a ≤ u → u ≤ v → v ≤ x →
      v - u ≤ v * (4 * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - (v - u) / Real.log v| ≤
        C * v * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-A) := by
  obtain ⟨K, T, hK, hT⟩ := T131PrimeWindow866.theta_error_scaled ha (show (0 : ℝ) < 6 by norm_num)
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop,
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 / 8 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 3 (by norm_num)).comp hroot
    have he := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
    simpa [Function.comp_def] using he
  have hsave : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ A * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * A) 3
      (by norm_num)).comp hroot
    filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_nonneg hx1.le),
      show (1 / 3 : ℝ) * (3 * A) = A by ring] at hx
  have hpow : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x ^ a :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop (Real.exp 1)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hsmall.and (hsave.and (hpow.and (eventually_ge_atTop (2 : ℝ)))))
  refine ⟨2 * K + 32, max (max T X) 2, by positivity, fun x hx u v hu huv hvx hw => ?_⟩
  have hTX : max T X ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  obtain ⟨hesmall, hesave, hxexp, -⟩ := hX x ((le_max_right _ _).trans hTX)
  let e := Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
  have he0 : 0 < e := Real.exp_pos _
  have heL : e ≤ Real.log x ^ (-A) := by
    rw [Real.rpow_neg (Real.log_nonneg hx1.le), ← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hx1) _), mul_comm]
    exact hesave
  have hexpu1 : Real.exp 1 ≤ u := hxexp.trans hu
  have hu1 : 1 < u := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hexpu1
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hexpu1
  have hloguv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hlogv := hlogu.trans hloguv
  have hhalf : v / 2 ≤ u := by
    have h4e : 4 * e ≤ 1 / 2 := by linarith [hesmall, he0]
    have h := hw.trans (mul_le_mul_of_nonneg_left h4e hv0.le)
    linarith
  have hloggap : Real.log v - Real.log u ≤ 8 * e := by
    have hratio : (v - u) / u ≤ 2 * (v - u) / v := by
      rw [div_le_div_iff₀ hu0 hv0]
      calc
        (v - u) * v ≤ (v - u) * (2 * u) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr huv)
        _ = 2 * (v - u) * u := by ring
    have hwdiv : (v - u) / v ≤ 4 * e := (div_le_iff₀ hv0).mpr (by linarith [hw])
    calc
      Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv0.ne' hu0.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      _ = (v - u) / u := by field_simp
      _ ≤ 2 * (v - u) / v := hratio
      _ = 2 * ((v - u) / v) := by ring
      _ ≤ 2 * (4 * e) := by gcongr
      _ = 8 * e := by ring
  have hexp2 : Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) = e ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hθdiff : |Chebyshev.theta v - Chebyshev.theta u - (v - u)| ≤ 2 * K * v * e ^ 2 := by
    rw [show Chebyshev.theta v - Chebyshev.theta u - (v - u) =
      (Chebyshev.theta v - v) - (Chebyshev.theta u - u) by ring]
    have hup := hT x ((le_max_left _ _).trans hTX) v (hu.trans huv)
    have hlo := hT x ((le_max_left _ _).trans hTX) u hu
    rw [hexp2] at hup hlo
    calc
      _ ≤ |Chebyshev.theta v - v| + |Chebyshev.theta u - u| := abs_sub _ _
      _ ≤ K * v * e ^ 2 + K * u * e ^ 2 := add_le_add hup hlo
      _ ≤ 2 * K * v * e ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hK) (sq_nonneg e)
        linarith
  have hcount := T131PrimeWindow861.prime_count_error_of_theta_window hu1 huv hθdiff
  have hE0 : 0 ≤ 2 * K * v * e ^ 2 := by positivity
  have hnum : 0 ≤ (v - u) * (Real.log v - Real.log u) :=
    mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hloguv)
  have hden : 1 ≤ Real.log u * Real.log v := one_le_mul_of_one_le_of_one_le hlogu hlogv
  have hvar : (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) ≤
      32 * v * e ^ 2 := by
    have h1 : (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) ≤
        (v - u) * (Real.log v - Real.log u) := div_le_self hnum hden
    have h2 : (v - u) * (Real.log v - Real.log u) ≤ (v * (4 * e)) * (8 * e) :=
      mul_le_mul hw hloggap (sub_nonneg.mpr hloguv) (by positivity)
    have h3 : (v * (4 * e)) * (8 * e) = 32 * v * e ^ 2 := by ring
    linarith
  have herr : 2 * K * v * e ^ 2 / Real.log u ≤ 2 * K * v * e ^ 2 :=
    div_le_self hE0 hlogu
  have hbound : |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) -
      (v - u) / Real.log v| ≤ (2 * K + 32) * v * e ^ 2 := by
    calc
      _ ≤ 2 * K * v * e ^ 2 / Real.log u +
          (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) := hcount
      _ ≤ 2 * K * v * e ^ 2 + 32 * v * e ^ 2 := add_le_add herr hvar
      _ = (2 * K + 32) * v * e ^ 2 := by ring
  have he2L : e ^ 2 ≤ e * Real.log x ^ (-A) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left heL he0.le
  calc
    _ ≤ (2 * K + 32) * v * e ^ 2 := hbound
    _ = (2 * K + 32) * v * (e ^ 2) := by ring
    _ ≤ (2 * K + 32) * v * (e * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left he2L (by positivity)
    _ = (2 * K + 32) * v * e * Real.log x ^ (-A) := by ring
/-- Elementary harmonic bound on a short integer interval whose log width is
at most one. -/
theorem inv_sum_Icc_le_m4x8 {A B : ℕ} {x a b L u : ℝ}
    (hx0 : 0 < x) (hx1 : 1 < x) (hA2 : 2 ≤ A) (hAB : A ≤ B)
    (hAeq : (A : ℝ) = ⌊x ^ a⌋₊) (hBeq : (B : ℝ) = ⌊x ^ b⌋₊)
    (ha : 0 < a) (hab : a ≤ b) (hL : L = Real.log x)
    (hu : u = L * (b - a)) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹) ≤ 4 * u + 4 * x ^ (-a) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hsum : (∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹) ≤
      ((B - A + 1 : ℕ) : ℝ) / A := by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc A B, (A : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hnA : A ≤ n := (Finset.mem_Icc.mp hn).1
        exact inv_anti₀ hApos (by exact_mod_cast hnA)
      _ = ((B - A + 1 : ℕ) : ℝ) * (A : ℝ)⁻¹ := by
        have hcard : (Finset.Icc A B).card = B - A + 1 := by
          rw [Nat.card_Icc]
          omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((B - A + 1 : ℕ) : ℝ) / A := by ring
  have hcast : ((B - A + 1 : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]
  have hBle : (B : ℝ) ≤ x ^ b := by rw [hBeq]; exact Nat.floor_le (Real.rpow_pos_of_pos hx0 _).le
  have hAlt : x ^ a < (A : ℝ) + 1 := by
    rw [hAeq]; exact Nat.lt_floor_add_one _
  have hxapos : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  have hexpb : x ^ b = x ^ a * Real.exp u := by
    have hsplit : b = a + (b - a) := by ring
    rw [hsplit, Real.rpow_add hx0]
    congr 1
    rw [Real.rpow_def_of_pos hx0, hu, hL]
  have hexp_le : Real.exp u ≤ 1 + 2 * u := by
    have habs : |Real.exp u - 1| ≤ 2 * |u| := Real.abs_exp_sub_one_le (by
      rw [abs_of_nonneg hu0]
      exact hu1)
    have hnonneg : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu0)
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hu0] at habs
    linarith
  have hdiff : x ^ b - x ^ a ≤ 2 * u * x ^ a := by
    rw [hexpb]
    nlinarith [mul_le_mul_of_nonneg_left hexp_le hxapos.le]
  have hA_ge : x ^ a / 2 ≤ (A : ℝ) := by
    have hxage : (2 : ℝ) ≤ x ^ a := by
      have := Nat.floor_le (Real.rpow_pos_of_pos hx0 a).le
      rw [← hAeq] at this
      exact (show (2 : ℝ) ≤ (A : ℝ) by exact_mod_cast hA2).trans this
    linarith
  have hnum : ((B - A + 1 : ℕ) : ℝ) ≤ 2 * u * x ^ a + 2 := by
    rw [hcast]
    -- A > x^a - 1 so -A ≤ -(x^a-1)
    linarith
  have hbound : ((B - A + 1 : ℕ) : ℝ) / A ≤ 4 * u + 4 * x ^ (-a) := by
    have hstep1 : ((B - A + 1 : ℕ) : ℝ) / A ≤ (2 * u * x ^ a + 2) / A :=
      div_le_div_of_nonneg_right hnum hApos.le
    have hstep2 : (2 * u * x ^ a + 2) / A ≤ (2 * u * x ^ a + 2) / (x ^ a / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hA_ge
    have h1 : ((B - A + 1 : ℕ) : ℝ) / A ≤ (2 * u * x ^ a + 2) / (x ^ a / 2) :=
      hstep1.trans hstep2
    have h2 : (2 * u * x ^ a + 2) / (x ^ a / 2) = 4 * u + 4 * (x ^ a)⁻¹ := by
      field_simp [hxapos.ne']
      ring
    have h3 : (x ^ a)⁻¹ = x ^ (-a) := (Real.rpow_neg hx0.le a).symm
    linarith
  exact hsum.trans hbound
/-- A bound on the reciprocal prime mass of a thin slab of one linear form
in exponent coordinates, by slicing one nonconstant coordinate and bounding
the resulting short integer interval harmonically. -/
theorem layer_reciprocal_sum_m4x8 {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hg : g j ≠ 0) (B0 : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ τ : ℝ, 0 ≤ τ →
      τ * Real.log x ≤ |g j| / 2 →
      (∑ a ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊).filter
        (fun a => (∀ i, (a i).Prime ∧ δ ≤ Real.log (a i) / Real.log x) ∧
          |(∑ i, g i * (Real.log (a i) / Real.log x)) - B0| ≤ τ),
        (∏ i, (a i : ℝ))⁻¹)
      ≤ C * (1 + Real.log x) ^ n *
          (τ * Real.log x + Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) := by
  classical
  have hpowv : ∀ᶠ x : ℝ in atTop, (x : ℝ) ^ (-(δ / 2)) ≤
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
    have hlog23 : Tendsto (fun x : ℝ => Real.log x ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop
    have hev := (hlog23.eventually_ge_atTop (max 1 (6 / δ))).and
      (eventually_gt_atTop (1 : ℝ))
    filter_upwards [hev] with x hx
    obtain ⟨hL23, hx1⟩ := hx
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hL13 : 0 < Real.log x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hL23' : 6 / δ ≤ Real.log x ^ (2 / 3 : ℝ) := (le_max_right _ _).trans hL23
    have hsplit : Real.log x = Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hcond : 3 * Real.log x ^ (1 / 3 : ℝ) ≤ (δ / 2) * Real.log x := by
      have h1 : (δ / 2) * Real.log x ^ (2 / 3 : ℝ) ≥ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hL23' (show 0 ≤ δ / 2 by positivity)
        field_simp at hmul ⊢
        linarith
      calc
        3 * Real.log x ^ (1 / 3 : ℝ) ≤
            ((δ / 2) * Real.log x ^ (2 / 3 : ℝ)) * Real.log x ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hL13.le
        _ = (δ / 2) * (Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ)) := by ring
        _ = (δ / 2) * Real.log x := by rw [← hsplit]
    have hx0 : 0 < x := zero_lt_one.trans hx1
    calc
      (x : ℝ) ^ (-(δ / 2)) = Real.exp (-(δ / 2) * Real.log x) := by
        rw [Real.rpow_def_of_pos hx0]; congr 1 <;> ring
      _ ≤ Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hxbig : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (δ / 2) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 2)).eventually_ge_atTop 2
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    (hpowv.and (hxbig.and (eventually_ge_atTop (2 : ℝ))))
  let K0 : ℝ := max 1 (max (8 / |g j|) 4)
  have hgjpos : 0 < |g j| := abs_pos.mpr hg
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  refine ⟨K0, max X0 2, hK0, fun x hx τ hτ hτL => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hX0x : X0 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxpowv, hxbigv, -⟩ := hX0 x hX0x
  let L := Real.log x
  let U := ⌊x⌋₊
  let β (p : ℕ) := Real.log (p : ℝ) / L
  let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  have hL : 0 < L := Real.log_pos hx1
  have he0 : 0 < e := Real.exp_pos _
  have hxpowv' : x ^ (-(δ / 2)) ≤ e := by simpa [e, L] using hxpowv
  have hxbigv' : (2 : ℝ) ≤ x ^ (δ / 2) := hxbigv
  let All : Finset (Fin (n + 1) → ℕ) :=
    Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 U
  let Wset : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n => Finset.Icc 1 U
  let tuple (p : ℕ) (w : Fin n → ℕ) : Fin (n + 1) → ℕ :=
    Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℕ) j (p, w)
  let Good (a : Fin (n + 1) → ℕ) : Prop :=
    (∀ i, (a i).Prime ∧ δ ≤ β (a i)) ∧
      |(∑ i, g i * β (a i)) - B0| ≤ τ
  let Sset : Finset (Fin (n + 1) → ℕ) := All.filter Good
  have hinner : ∀ w ∈ Wset,
      (∑ p ∈ Finset.Icc 1 U,
        if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0)
      ≤ (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) * (K0 * (τ * L + e)) := by
    intro w hw
    let Sother : ℝ := ∑ i : Fin n, g (j.succAbove i) * β (w i)
    let D : ℝ := B0 - Sother
    let c : ℝ := D / g j
    let r : ℝ := τ / |g j|
    let aa : ℝ := max (c - r) (δ / 2)
    let bb : ℝ := min (c + r) 1
    have hβ_split : ∀ p : ℕ,
        (∑ i : Fin (n + 1), g i * β (tuple p w i)) = g j * β p + Sother := by
      intro p
      rw [j.sum_univ_succAbove (fun i => g i * β (tuple p w i))]
      simp only [Sother, tuple, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    have hterm (p : ℕ) (hp : p ∈ Finset.Icc 1 U) :
        (if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0)
        ≤ (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) *
            (if Good (tuple p w) then (p : ℝ)⁻¹ else 0) := by
      by_cases hG : Good (tuple p w)
      · rw [if_pos hG, if_pos hG]
        have hprod : (∏ i : Fin (n + 1), ((tuple p w i : ℕ) : ℝ)⁻¹) =
            (p : ℝ)⁻¹ * ∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹ := by
          rw [Fin.prod_univ_succAbove (fun i => ((tuple p w i : ℕ) : ℝ)⁻¹) j]
          simp only [tuple, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove]
        rw [hprod]
        exact le_of_eq (mul_comm _ _)
      · rw [if_neg hG]
        positivity
    have hp_bounds : ∀ p : ℕ, p ∈ Finset.Icc 1 U → Good (tuple p w) →
        (aa ≤ β p ∧ β p ≤ bb) ∧ (⌊x ^ aa⌋₊ ≤ p ∧ p ≤ ⌊x ^ bb⌋₊) := by
      intro p hpI hG
      obtain ⟨hGp, hGs⟩ := hG
      have hβδ : δ ≤ β p := by
        have h := (hGp j).2
        have htj : tuple p w j = p := by simp [tuple]
        simpa [htj] using h
      have hp_leU : p ≤ U := (Finset.mem_Icc.mp hpI).2
      have hUle : (U : ℝ) ≤ x := Nat.floor_le hx0.le
      have hpprime : p.Prime := by
        have h := (hGp j).1
        have htj : tuple p w j = p := by simp [tuple]
        simpa [htj] using h
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hβ1 : β p ≤ 1 := by
        have hlog : Real.log (p : ℝ) ≤ Real.log x := by
          apply Real.log_le_log hp0
          exact (by exact_mod_cast hp_leU : (p : ℝ) ≤ (U : ℝ)).trans hUle
        dsimp [β, L]
        exact (div_le_one hL).mpr hlog
      have hsum_eq : (∑ i : Fin (n + 1), g i * β (tuple p w i)) - B0 =
          g j * β p - D := by
        rw [hβ_split p]
        dsimp [D]
        ring
      have hg2' : |g j * β p - D| ≤ τ := by
        have := hGs
        rwa [hsum_eq] at this
      have hcenter : |β p - c| ≤ τ / |g j| := by
        have hmul : |g j| * |β p - c| = |g j * β p - D| := by
          rw [← abs_mul]
          congr 1
          dsimp [c]
          field_simp [hg]
        rw [le_div_iff₀ hgjpos, mul_comm, hmul]
        exact hg2'
      have ha_le : aa ≤ β p := by
        dsimp [aa]
        exact max_le (by linarith [(abs_le.mp hcenter).1])
          (by linarith [hδ, hβδ])
      have hb_ge : β p ≤ bb := by
        dsimp [bb]
        exact le_min (by linarith [(abs_le.mp hcenter).2]) hβ1
      have hlogpa : aa * L ≤ Real.log (p : ℝ) := by
        have := (le_div_iff₀ hL).mp ha_le
        linarith
      have hlogpb : Real.log (p : ℝ) ≤ bb * L := by
        have := (div_le_iff₀ hL).mp hb_ge
        linarith
      have hxa_le_p : x ^ aa ≤ (p : ℝ) := by
        apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 aa) hp0).mp
        rwa [Real.log_rpow hx0]
      have hp_le_xb : (p : ℝ) ≤ x ^ bb := by
        apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 bb)).mp
        rwa [Real.log_rpow hx0]
      refine ⟨⟨ha_le, hb_ge⟩, ?_, ?_⟩
      · exact (Nat.cast_le.mp (le_trans (Nat.floor_le (Real.rpow_pos_of_pos hx0 aa).le) hxa_le_p))
      · exact Nat.le_floor hp_le_xb
    have hrec_le :
        (∑ p ∈ Finset.Icc 1 U,
          if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0)
        ≤ (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) *
            (∑ p ∈ Finset.Icc 1 U, if Good (tuple p w) then (p : ℝ)⁻¹ else 0) := by
      calc
        _ ≤ ∑ p ∈ Finset.Icc 1 U,
              (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) *
                (if Good (tuple p w) then (p : ℝ)⁻¹ else 0) :=
            Finset.sum_le_sum fun p hp => hterm p hp
        _ = _ := by rw [← Finset.mul_sum]
    have hI : (∑ p ∈ Finset.Icc 1 U, if Good (tuple p w) then (p : ℝ)⁻¹ else 0)
        ≤ K0 * (τ * L + e) := by
      rw [← Finset.sum_filter]
      have haa_ge : δ / 2 ≤ aa := le_max_right _ _
      have haa_pos : 0 < aa := lt_of_lt_of_le (by positivity : (0 : ℝ) < δ / 2) haa_ge
      have hxpowv'' : x ^ (-aa) ≤ e := by
        exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : -aa ≤ -(δ / 2))).trans hxpowv'
      by_cases hab : aa ≤ bb
      · have hsubset : (Finset.Icc 1 U).filter (fun p => Good (tuple p w)) ⊆
            Finset.Icc ⌊x ^ aa⌋₊ ⌊x ^ bb⌋₊ := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_Icc.mpr (hp_bounds p hp.1 hp.2).2
        have hle1 : (∑ p ∈ (Finset.Icc 1 U).filter (fun p => Good (tuple p w)), (p : ℝ)⁻¹)
            ≤ ∑ p ∈ Finset.Icc ⌊x ^ aa⌋₊ ⌊x ^ bb⌋₊, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => by positivity
        have hA2 : 2 ≤ ⌊x ^ aa⌋₊ := by
          have hxa2 : (2 : ℝ) ≤ x ^ aa :=
            hxbigv'.trans (Real.rpow_le_rpow_of_exponent_le hx1.le haa_ge)
          exact Nat.le_floor (by exact_mod_cast hxa2)
        have hAB : ⌊x ^ aa⌋₊ ≤ ⌊x ^ bb⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1.le hab)
        have hba : bb - aa ≤ 2 * r := by
          have h1 : bb ≤ c + r := min_le_left _ _
          have h2 : c - r ≤ aa := le_max_left _ _
          linarith
        have hu1 : L * (bb - aa) ≤ 1 := by
          calc
            L * (bb - aa) ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hba hL.le
            _ = 2 * (τ * L) / |g j| := by
              dsimp [r]
              field_simp [hgjpos.ne']
            _ ≤ 1 := by
              rw [div_le_one hgjpos]
              linarith [hτL]
        have hu0 : 0 ≤ L * (bb - aa) := mul_nonneg hL.le (sub_nonneg.mpr hab)
        have hint := inv_sum_Icc_le_m4x8 (A := ⌊x ^ aa⌋₊) (B := ⌊x ^ bb⌋₊)
          hx0 hx1 hA2 hAB rfl rfl haa_pos hab rfl rfl hu0 hu1
        have hu_le : L * (bb - aa) ≤ 2 * (τ * L) / |g j| := by
          calc
            L * (bb - aa) ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hba hL.le
            _ = 2 * (τ * L) / |g j| := by
              dsimp [r]
              field_simp [hgjpos.ne']
        have hK1 : 4 * (L * (bb - aa)) ≤ K0 * (τ * L) := by
          have h8 : 8 / |g j| ≤ K0 := le_trans (le_max_left _ _) (le_max_right _ _)
          have hτL0 : 0 ≤ τ * L := mul_nonneg hτ hL.le
          calc
            4 * (L * (bb - aa)) ≤ 4 * (2 * (τ * L) / |g j|) := by gcongr
            _ = (8 / |g j|) * (τ * L) := by ring
            _ ≤ K0 * (τ * L) := mul_le_mul_of_nonneg_right h8 hτL0
        have hK2 : 4 * x ^ (-aa) ≤ K0 * e := by
          have h4 : (4 : ℝ) ≤ K0 := le_trans (le_max_right _ _) (le_max_right _ _)
          have he0' := he0.le
          calc
            4 * x ^ (-aa) ≤ 4 * e := by gcongr
            _ ≤ K0 * e := by
              have h4' : 4 ≤ K0 := by
                dsimp [K0]; exact le_trans (le_max_right _ _) (le_max_right _ _)
              exact mul_le_mul_of_nonneg_right h4' he0.le
        calc
          (∑ p ∈ (Finset.Icc 1 U).filter (fun p => Good (tuple p w)), (p : ℝ)⁻¹)
              ≤ 4 * (L * (bb - aa)) + 4 * x ^ (-aa) := hle1.trans hint
          _ ≤ K0 * (τ * L) + K0 * e := add_le_add hK1 hK2
          _ = K0 * (τ * L + e) := by ring
      · have hempty : (Finset.Icc 1 U).filter (fun p => Good (tuple p w)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rw [Finset.mem_filter] at hp
          have h := (hp_bounds p hp.1 hp.2).1
          linarith [h.1, h.2]
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg hK0 (by positivity)
    calc
      (∑ p ∈ Finset.Icc 1 U,
          if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0)
          ≤ (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) *
              (∑ p ∈ Finset.Icc 1 U, if Good (tuple p w) then (p : ℝ)⁻¹ else 0) := hrec_le
      _ ≤ (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) * (K0 * (τ * L + e)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
  have houter : (∑ w ∈ Wset, ∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) ≤ (1 + L) ^ n := by
    have hsum1 : (∑ n' ∈ Finset.Icc 1 U, (n' : ℝ)⁻¹) ≤ 1 + Real.log (U : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log U
    have hUpos : 0 < U := Nat.floor_pos.mpr (by linarith)
    have hlogU : Real.log (U : ℝ) ≤ L := by
      have := Real.log_le_log (by exact_mod_cast hUpos) (Nat.floor_le hx0.le)
      simpa [L] using this
    have hWsum : (∑ w ∈ Wset, ∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) =
        (∑ n' ∈ Finset.Icc 1 U, (n' : ℝ)⁻¹) ^ n := by
      dsimp only [Wset]
      rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun (_ : Fin n) (d : ℕ) => (d : ℝ)⁻¹)]
      simp [Finset.prod_const]
    rw [hWsum]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
    linarith
  have hreindex :
      (∑ a ∈ Sset, (∏ i, (a i : ℝ))⁻¹) =
      ∑ w ∈ Wset, ∑ p ∈ Finset.Icc 1 U,
        if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0 := by
    have hall : All = ((Finset.Icc 1 U) ×ˢ Wset).map
        (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℕ) j).toEmbedding := by
      have h := Finset.filter_piFinset_eq_map_insertNthEquiv
        (S := fun _ : Fin (n + 1) => (Finset.Icc 1 U : Finset ℕ)) (p := j)
        (P := fun _ : Fin n → ℕ => (True : Prop))
      have hW : Fintype.piFinset (j.removeNth (fun _ : Fin (n + 1) => (Finset.Icc 1 U : Finset ℕ))) = Wset := rfl
      simpa [All, Wset, hW] using h
    dsimp only [Sset]
    rw [Finset.sum_filter, hall, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Good, tuple, Fin.insertNthEquiv_apply, Equiv.coe_toEmbedding]
    simp only [Finset.prod_inv_distrib]
  calc
    (∑ a ∈ Sset, (∏ i, (a i : ℝ))⁻¹)
        = ∑ w ∈ Wset, ∑ p ∈ Finset.Icc 1 U,
            if Good (tuple p w) then (∏ i, ((tuple p w i : ℕ) : ℝ)⁻¹) else 0 := hreindex
    _ ≤ ∑ w ∈ Wset, (∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) * (K0 * (τ * L + e)) :=
      Finset.sum_le_sum hinner
    _ = (∑ w ∈ Wset, ∏ i : Fin n, ((w i : ℕ) : ℝ)⁻¹) * (K0 * (τ * L + e)) := by
      rw [← Finset.sum_mul]
    _ ≤ (1 + L) ^ n * (K0 * (τ * L + e)) :=
      mul_le_mul_of_nonneg_right houter (mul_nonneg hK0 (by positivity))
    _ = K0 * (1 + L) ^ n * (τ * L + e) := by ring
/-- The left limit at zero of one affine inequality determines the
non-strict or strict inequality at the section, with the sign rule of the
coefficient of the shifted coordinate. -/
theorem left_limit_affine_m4x8 (s : Bool) (cl b L0 : ℝ) :
    (∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
      (if s then L0 - cl * u < b else L0 - cl * u ≤ b))
      ↔ (if (if s then decide (cl ≤ 0) else decide (cl < 0)) then L0 < b else L0 ≤ b) := by
  cases s
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
    by_cases hcl : cl < 0
    · simp only [hcl, decide_true, ite_true]
      constructor
      · rintro ⟨η, hη, h⟩
        by_contra hcon
        push_neg at hcon
        have h0 := h (η / 2) (by positivity) (by linarith)
        have hpos : 0 < (-cl) * (η / 2) := mul_pos (by linarith) (by positivity)
        have : L0 - cl * (η / 2) = L0 + (-cl) * (η / 2) := by ring
        rw [this] at h0
        linarith
      · intro hL
        have hgap : 0 < b - L0 := by linarith
        refine ⟨(b - L0) / (2 * (-cl)), div_pos hgap (by linarith), fun u hu0 hu1 => ?_⟩
        have hmul : (-cl) * u < (-cl) * ((b - L0) / (2 * (-cl))) := by
          apply mul_lt_mul_of_pos_left hu1 (by linarith)
        have heq : (-cl) * ((b - L0) / (2 * (-cl))) = (b - L0) / 2 := by
          have hclne : cl ≠ 0 := by linarith
          field_simp [hclne]
        have : L0 - cl * u = L0 + (-cl) * u := by ring
        rw [this]
        linarith
    · have hclge : 0 ≤ cl := le_of_not_gt hcl
      simp only [hcl, decide_false, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨η, hη, h⟩
        by_contra hcon
        push_neg at hcon
        rcases eq_or_lt_of_le hclge with hzero | hpos
        · subst hzero
          have h0 := h (η / 2) (by positivity) (by linarith)
          linarith
        · have hgap : 0 < L0 - b := by linarith
          let u0 := min (η / 2) ((L0 - b) / (2 * cl))
          have hu0 : 0 < u0 := lt_min (by positivity) (by positivity)
          have huη : u0 < η := (min_le_left _ _).trans_lt (by linarith)
          have h0 := h u0 hu0 huη
          have hle : cl * u0 ≤ (L0 - b) / 2 := by
            have hlt : u0 ≤ (L0 - b) / (2 * cl) := min_le_right _ _
            have := mul_le_mul_of_nonneg_left hlt hpos.le
            have heq : cl * ((L0 - b) / (2 * cl)) = (L0 - b) / 2 := by
              field_simp [hpos.ne']
            linarith
          have : L0 - cl * u0 = L0 + -(cl * u0) := by ring
          rw [this] at h0
          linarith
      · intro hL
        refine ⟨1, by norm_num, fun u hu0 hu1 => ?_⟩
        have hnn : 0 ≤ cl * u := mul_nonneg hclge hu0.le
        have : L0 - cl * u = L0 + -(cl * u) := by ring
        rw [this]
        linarith
  · simp only [ite_true, decide_eq_true_eq]
    by_cases hcl : cl ≤ 0
    · simp only [hcl, decide_true, ite_true]
      constructor
      · rintro ⟨η, hη, h⟩
        by_contra hcon
        push_neg at hcon
        rcases lt_or_eq_of_le hcl with hneg | hzero
        · have h0 := h (η / 2) (by positivity) (by linarith)
          have hpos : 0 < (-cl) * (η / 2) := mul_pos (by linarith) (by positivity)
          have : L0 - cl * (η / 2) = L0 + (-cl) * (η / 2) := by ring
          rw [this] at h0
          linarith
        · subst hzero
          have h0 := h (η / 2) (by positivity) (by linarith)
          linarith
      · intro hL
        rcases lt_or_eq_of_le hcl with hneg | hzero
        · have hgap : 0 < b - L0 := by linarith
          refine ⟨(b - L0) / (2 * (-cl)), div_pos hgap (by linarith), fun u hu0 hu1 => ?_⟩
          have hmul : (-cl) * u < (-cl) * ((b - L0) / (2 * (-cl))) := by
            apply mul_lt_mul_of_pos_left hu1 (by linarith)
          have heq : (-cl) * ((b - L0) / (2 * (-cl))) = (b - L0) / 2 := by
            have hclne : cl ≠ 0 := by linarith
            field_simp [hclne]
          have : L0 - cl * u = L0 + (-cl) * u := by ring
          rw [this]
          linarith
        · subst hzero
          refine ⟨1, by norm_num, fun u hu0 hu1 => ?_⟩
          linarith
    · have hclpos : 0 < cl := lt_of_not_ge hcl
      simp only [hcl, decide_false, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨η, hη, h⟩
        by_contra hcon
        push_neg at hcon
        have hgap : 0 < L0 - b := by linarith
        let u0 := min (η / 2) ((L0 - b) / (2 * cl))
        have hu0 : 0 < u0 := lt_min (by positivity) (by positivity)
        have huη : u0 < η := (min_le_left _ _).trans_lt (by linarith)
        have h0 := h u0 hu0 huη
        have hle : cl * u0 ≤ (L0 - b) / 2 := by
          have hlt : u0 ≤ (L0 - b) / (2 * cl) := min_le_right _ _
          have := mul_le_mul_of_nonneg_left hlt hclpos.le
          have heq : cl * ((L0 - b) / (2 * cl)) = (L0 - b) / 2 := by
            field_simp [hclpos.ne']
          linarith
        have : L0 - cl * u0 = L0 + -(cl * u0) := by ring
        rw [this] at h0
        linarith
      · intro hL
        refine ⟨1, by norm_num, fun u hu0 hu1 => ?_⟩
        have hpos : 0 < cl * u := mul_pos hclpos hu0
        have : L0 - cl * u = L0 + -(cl * u) := by ring
        rw [this]
        linarith
/-- If the left-limit condition and the value at distance `t` differ for
an affine inequality, the coefficient of the shifted coordinate is nonzero
and the value at the section is within `|cl| t` of the boundary. -/
theorem row_mismatch_m4x8 {s : Bool} {cl b L0 t : ℝ} (ht : 0 ≤ t)
    (hdiff : ¬ ((if (if s then decide (cl ≤ 0) else decide (cl < 0)) then
        L0 < b else L0 ≤ b) ↔
      (if s then L0 - cl * t < b else L0 - cl * t ≤ b))) :
    cl ≠ 0 ∧ |L0 - b| ≤ |cl| * t := by
  have hclne : cl ≠ 0 := by
    intro h0
    subst cl
    apply hdiff
    cases s <;> simp
  refine ⟨hclne, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hgap : |cl| * t < |L0 - b| := hcon
  apply hdiff
  cases s
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
    by_cases hcl : cl < 0
    · simp only [hcl, decide_true, ite_true]
      have hclabs : |cl| = -cl := abs_of_neg hcl
      have hclt : 0 ≤ (-cl) * t := mul_nonneg (by linarith) ht
      constructor
      · intro hLb
        have : L0 - cl * t = L0 + (-cl) * t := by ring
        rw [abs_of_neg (by linarith : L0 - b < 0)] at hgap
        rw [hclabs] at hgap
        rw [this]
        linarith
      · intro hle
        by_contra hLb
        push_neg at hLb
        have habs : |L0 - b| = L0 - b := abs_of_nonneg (by linarith)
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + (-cl) * t := by ring
        rw [this] at hle
        nlinarith
    · have hclge : 0 ≤ cl := le_of_not_gt hcl
      simp only [hcl, decide_false, Bool.false_eq_true, ite_false]
      have hclabs : |cl| = cl := abs_of_nonneg hclge
      have hclt : 0 ≤ cl * t := mul_nonneg hclge ht
      constructor
      · intro hLb
        have habs : |L0 - b| = b - L0 := by rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + -(cl * t) := by ring
        rw [this]
        linarith
      · intro hle
        by_contra hLb
        push_neg at hLb
        have habs : |L0 - b| = L0 - b := abs_of_nonneg (by linarith)
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + -(cl * t) := by ring
        rw [this] at hle
        nlinarith
  · simp only [ite_true, decide_eq_true_eq]
    by_cases hcl : cl ≤ 0
    · simp only [hcl, decide_true, ite_true]
      have hclabs : |cl| = -cl := abs_of_nonpos hcl
      have hclt : 0 ≤ (-cl) * t := mul_nonneg (by linarith) ht
      constructor
      · intro hLb
        have habs : |L0 - b| = b - L0 := by rw [abs_of_neg (by linarith)]; ring
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + (-cl) * t := by ring
        rw [this]
        linarith
      · intro hlt
        by_contra hLb
        push_neg at hLb
        have habs : |L0 - b| = L0 - b := abs_of_nonneg (by linarith)
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + (-cl) * t := by ring
        rw [this] at hlt
        nlinarith
    · have hclpos : 0 < cl := lt_of_not_ge hcl
      simp only [hcl, decide_false, Bool.false_eq_true, ite_false]
      have hclabs : |cl| = cl := abs_of_pos hclpos
      have hclt : 0 ≤ cl * t := mul_nonneg hclpos.le ht
      constructor
      · intro hLb
        have habs : |L0 - b| = b - L0 := by rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + -(cl * t) := by ring
        rw [this]
        linarith
      · intro hlt
        by_contra hLb
        push_neg at hLb
        have habs : |L0 - b| = L0 - b := abs_of_nonneg (by linarith)
        rw [habs, hclabs] at hgap
        have : L0 - cl * t = L0 + -(cl * t) := by ring
        rw [this] at hlt
        nlinarith
/-- One affine row evaluated on the left section of the simplex at total
exponent one is equivalent to its transformed affine inequality on the first
n+1 coordinates. -/
theorem row_leftSection_iff_m4x8 {n : ℕ}
    (row : (Fin (n + 2) → ℝ) × ℝ × Bool) (α : Fin (n + 1) → ℝ) :
    let c := row.1
    let cl := c (Fin.last (n + 1))
    let L0 := cl + ∑ i : Fin (n + 1), (c i.castSucc - cl) * α i
    ((if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
        L0 < row.2.1 else L0 ≤ row.2.1) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        (if row.2.2 then
          (∑ i : Fin (n + 2), row.1 i *
            (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
        else
          (∑ i : Fin (n + 2), row.1 i *
            (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1)) := by
  intro c cl L0
  have hlin (u : ℝ) :
      (∑ i : Fin (n + 2), row.1 i *
        (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) =
        L0 - cl * u := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit : (∑ i : Fin (n + 1), c i.castSucc * α i) =
        (∑ i : Fin (n + 1), (c i.castSucc - cl) * α i) +
          cl * ∑ i : Fin (n + 1), α i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    dsimp only [L0, cl] at hsplit ⊢
    rw [hsplit]
    ring
  have hiff := left_limit_affine_m4x8 row.2.2 cl row.2.1 L0
  constructor
  · intro h
    have hbase : (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
        L0 < row.2.1 else L0 ≤ row.2.1) := by
      simpa only [L0, cl] using h
    obtain ⟨η, hη, hu⟩ := hiff.mpr hbase
    refine ⟨η, hη, fun u hu0 hu1 => ?_⟩
    have := hu u hu0 hu1
    rw [hlin u]
    exact this
  · rintro ⟨η, hη, hu⟩
    apply hiff.mp
    refine ⟨η, hη, fun u hu0 hu1 => ?_⟩
    have := hu u hu0 hu1
    rw [hlin u] at this
    exact this
/-- A list of affine inequalities in coordinates is equivalent to the same
system indexed by `Fin` of the list length. -/
theorem forall_fin_list_iff_m4x8 {n : ℕ}
    (rowList : List ((Fin (n + 1) → ℝ) × ℝ × Bool)) (α : Fin (n + 1) → ℝ) :
    (∀ r : Fin rowList.length,
        (if (rowList[r.val]'r.isLt).2.2 then
          (∑ i, (rowList[r.val]'r.isLt).1 i * α i) < (rowList[r.val]'r.isLt).2.1
        else
          (∑ i, (rowList[r.val]'r.isLt).1 i * α i) ≤ (rowList[r.val]'r.isLt).2.1))
      ↔ (∀ row ∈ rowList,
        (if row.2.2 then (∑ i, row.1 i * α i) < row.2.1
         else (∑ i, row.1 i * α i) ≤ row.2.1)) := by
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h r
    exact h r.val r.isLt
/-- The left section affine cell, including lower coordinate bounds and a
strict residual bound, is a finite affine polytope. -/
theorem left_section_to_poly_m4x8 (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) :
    ∃ (m : ℕ) (A : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ) (strict : Fin m → Bool),
      ∀ α : Fin (n + 1) → ℝ,
        ((∀ i : Fin (n + 1), δ ≤ α i) ∧
          (∑ i : Fin (n + 1), α i) < 1 - δ ∧
          (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1)))
        ↔ ∀ r : Fin m, if strict r then (∑ i, A r i * α i) < b r
          else (∑ i, A r i * α i) ≤ b r := by
  classical
  let trRow (row : (Fin (n + 2) → ℝ) × ℝ × Bool) :
      (Fin (n + 1) → ℝ) × ℝ × Bool :=
    let c := row.1
    let cl := c (Fin.last (n + 1))
    (fun i : Fin (n + 1) => c i.castSucc - cl, row.2.1 - cl,
      if row.2.2 then decide (cl ≤ 0) else decide (cl < 0))
  let extra : List ((Fin (n + 1) → ℝ) × ℝ × Bool) :=
    List.ofFn (fun i : Fin (n + 1) =>
      ((fun j : Fin (n + 1) => if j = i then (-1 : ℝ) else 0), -δ, false)) ++
      [((fun _ : Fin (n + 1) => (1 : ℝ)), 1 - δ, true)]
  let rowList := extra ++ rows.map trRow
  let A : Fin rowList.length → Fin (n + 1) → ℝ :=
    fun r i => (rowList[r.val]'r.isLt).1 i
  let b : Fin rowList.length → ℝ :=
    fun r => (rowList[r.val]'r.isLt).2.1
  let strict : Fin rowList.length → Bool :=
    fun r => (rowList[r.val]'r.isLt).2.2
  refine ⟨rowList.length, A, b, strict, fun α => ?_⟩
  have hextra :
      (∀ row ∈ extra,
        (if row.2.2 then (∑ i, row.1 i * α i) < row.2.1
         else (∑ i, row.1 i * α i) ≤ row.2.1))
      ↔ ((∀ i : Fin (n + 1), δ ≤ α i) ∧
          (∑ i : Fin (n + 1), α i) < 1 - δ) := by
    constructor
    · intro h
      constructor
      · intro i
        have hmem : (fun j : Fin (n + 1) => if j = i then (-1 : ℝ) else 0, -δ, false) ∈ extra := by
          simp only [extra]
          apply List.mem_append_left
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩
        have hi := h _ hmem
        simp only [Bool.false_eq_true, ite_false] at hi
        have hsum : (∑ j : Fin (n + 1),
            (if j = i then (-1 : ℝ) else 0) * α j) = -α i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hi'
            simp at hi'
        rw [hsum] at hi
        linarith
      · have hmem : ((fun _ : Fin (n + 1) => (1 : ℝ)), 1 - δ, true) ∈ extra := by
          simp only [extra]
          apply List.mem_append_right
          simp
        have hr := h _ hmem
        simp only [ite_true] at hr
        simpa using hr
    · rintro ⟨hcoord, hres⟩ row hrow
      have hmem := List.mem_append.mp hrow
      rcases hmem with h1 | h2
      · rw [List.mem_ofFn'] at h1
        obtain ⟨i, rfl⟩ := h1
        simp only [Bool.false_eq_true, ite_false]
        have hsum : (∑ j : Fin (n + 1),
            (if j = i then (-1 : ℝ) else 0) * α j) = -α i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hi'
            simp at hi'
        rw [hsum]
        linarith [hcoord i]
      · have hrowval : row = ((fun _ : Fin (n + 1) => (1 : ℝ)), 1 - δ, true) := by
          simpa using h2
        subst hrowval
        simp only [ite_true]
        simpa using hres
  have hrowsmap :
      (∀ row ∈ rows.map trRow,
        (if row.2.2 then (∑ i, row.1 i * α i) < row.2.1
         else (∑ i, row.1 i * α i) ≤ row.2.1))
      ↔ (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1)) := by
    constructor
    · intro h row hrow
      have hmem : trRow row ∈ rows.map trRow := List.mem_map.mpr ⟨row, hrow, rfl⟩
      have htr := h (trRow row) hmem
      have hiff := row_leftSection_iff_m4x8 row α
      dsimp only [trRow] at htr ⊢
      -- convert htr to the L0 form, then use hiff
      let c := row.1
      let cl := c (Fin.last (n + 1))
      let L0 := cl + ∑ i : Fin (n + 1), (c i.castSucc - cl) * α i
      change (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
        (∑ i, (c i.castSucc - cl) * α i) < row.2.1 - cl
        else (∑ i, (c i.castSucc - cl) * α i) ≤ row.2.1 - cl) at htr
      have hbase : (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
          L0 < row.2.1 else L0 ≤ row.2.1) := by
        have hsum : (∑ i : Fin (n + 1), (c i.castSucc - cl) * α i) =
            L0 - cl := by dsimp [L0]; ring
        by_cases hs : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) = true
        · rw [if_pos hs] at htr
          rw [if_pos hs]
          rw [hsum] at htr
          linarith
        · have hsf : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) = false := by
            cases h : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) <;> simp_all
          rw [if_neg (by simp [hsf])] at htr
          rw [if_neg (by simp [hsf])]
          rw [hsum] at htr
          linarith
      exact hiff.mp (by
        simpa only [c, L0, cl] using hbase)
    · intro h x hx
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
      have hrowη := h row hrow
      have hiff := row_leftSection_iff_m4x8 row α
      let c := row.1
      let cl := c (Fin.last (n + 1))
      let L0 := cl + ∑ i : Fin (n + 1), (c i.castSucc - cl) * α i
      have hbase : (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
          L0 < row.2.1 else L0 ≤ row.2.1) := by
        apply hiff.mpr
        simpa only [c, L0, cl] using hrowη
      dsimp only [trRow]
      have hsum : (∑ i : Fin (n + 1), (c i.castSucc - cl) * α i) = L0 - cl := by
        dsimp [L0]; ring
      by_cases hs : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) = true
      · rw [if_pos hs] at hbase ⊢
        rw [hsum]; linarith
      · have hsf : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) = false := by
          cases h : (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) <;> simp_all
        have hcond : ¬ ((if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) = true) := by
          rw [hsf]; simp
        rw [if_neg hcond] at hbase ⊢
        rw [hsum]; linarith
  have hlist :
      (∀ r : Fin rowList.length, if strict r then (∑ i, A r i * α i) < b r
        else (∑ i, A r i * α i) ≤ b r)
      ↔ ∀ row ∈ rowList,
        (if row.2.2 then (∑ i, row.1 i * α i) < row.2.1
         else (∑ i, row.1 i * α i) ≤ row.2.1) := by
    simpa only [strict, A, b] using forall_fin_list_iff_m4x8 (n := n) rowList α
  rw [hlist, show rowList = extra ++ rows.map trRow from rfl, List.forall_mem_append]
  rw [hextra, hrowsmap]
  tauto

/-- Linear evaluation of one affine row on a simplex slice. -/
theorem row_value_identity_m4x8 {n : ℕ}
    (row : (Fin (n + 2) → ℝ) × ℝ × Bool) (α : Fin (n + 1) → ℝ) (u : ℝ) :
    (∑ i : Fin (n + 2), row.1 i *
      (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) =
      row.1 (Fin.last (n + 1)) +
        (∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * α i) -
        row.1 (Fin.last (n + 1)) * u := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  let cl := row.1 (Fin.last (n + 1))
  have hsplit : (∑ i : Fin (n + 1), row.1 i.castSucc * α i) =
      (∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * α i) +
        cl * ∑ i : Fin (n + 1), α i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit]
  ring

/-- The row condition at positive distance u is the affine condition with
`L0` shifted by `-cl * u`. -/
theorem row_left_at_m4x8 {n : ℕ}
    (row : (Fin (n + 2) → ℝ) × ℝ × Bool) (α : Fin (n + 1) → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    (if row.2.2 then
      (∑ i : Fin (n + 2), row.1 i *
        (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
     else
      (∑ i : Fin (n + 2), row.1 i *
        (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1)
    ↔
    (if row.2.2 then
      (row.1 (Fin.last (n + 1)) +
        ∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * α i) -
        row.1 (Fin.last (n + 1)) * u < row.2.1
     else
      (row.1 (Fin.last (n + 1)) +
        ∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * α i) -
        row.1 (Fin.last (n + 1)) * u ≤ row.2.1) := by
  rw [row_value_identity_m4x8 row α u]

/-- When the gradient in the first coordinates vanishes and the row bound
equals the constant row value, the left-limit condition agrees with the
actual condition at every positive distance. -/
theorem zero_gradient_match_m4x8 {s : Bool} {cl b t : ℝ} (ht : 0 < t)
    (hclb : cl = b) :
    ((if (if s then decide (cl ≤ 0) else decide (cl < 0)) then
        cl < b else cl ≤ b)
      ↔ (if s then cl - cl * t < b else cl - cl * t ≤ b)) := by
  subst hclb
  cases s
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
    by_cases hc : cl < 0
    · simp only [hc, decide_true, ite_true, lt_self_iff_false]
      constructor
      · intro h; exact False.elim h
      · intro h
        have hclt : cl * t < 0 := mul_neg_of_neg_of_pos hc ht
        have : cl < cl - cl * t := by linarith
        exact absurd h (not_le_of_gt this)
    · have hcge : 0 ≤ cl := le_of_not_gt hc
      simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      constructor
      · intro _
        have hnn : 0 ≤ cl * t := mul_nonneg hcge ht.le
        linarith
      · intro _; exact le_rfl
  · simp only [ite_true, decide_eq_true_eq]
    by_cases hc : cl ≤ 0
    · simp only [hc, decide_true, ite_true, lt_self_iff_false]
      constructor
      · intro h; exact False.elim h
      · intro h
        rcases lt_or_eq_of_le hc with hneg | hzero
        · have hclt : cl * t < 0 := mul_neg_of_neg_of_pos hneg ht
          have : cl < cl - cl * t := by linarith
          exact absurd h (not_lt_of_ge this.le)
        · subst hzero
          simp at h
    · have hcpos : 0 < cl := lt_of_not_ge hc
      simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      constructor
      · intro _
        have hp : 0 < cl * t := mul_pos hcpos ht
        linarith
      · intro _; exact le_rfl

open scoped Classical in
/-- A sum over the union of two filtered sets is at most the sum of the two
filtered sums for a nonnegative weight. -/
theorem sum_filter_or_le_m4x8 {α : Type*} (A : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ A, 0 ≤ f a) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ a ∈ A.filter (fun a => P a ∨ Q a), f a) ≤
      (∑ a ∈ A.filter P, f a) + (∑ a ∈ A.filter Q, f a) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]
  have := hf a ha
  linarith

open scoped Classical in
/-- A sum over a finite list of filtered sets is at most the sum over the list
of the individual filtered sums, for nonnegative weights. -/
theorem sum_filter_exists_list_le_m4x8 {α β : Type*} (A : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ A, 0 ≤ f a) :
    ∀ (rows : List β) (Cond : β → α → Prop) [∀ r, DecidablePred (Cond r)],
      (∑ a ∈ A.filter (fun a => ∃ r ∈ rows, Cond r a), f a) ≤
        (rows.map (fun r => ∑ a ∈ A.filter (Cond r), f a)).sum := by
  intro rows
  induction rows with
  | nil =>
    intro Cond _
    have hempty : A.filter (fun a => ∃ r ∈ ([] : List β), Cond r a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ h
      rcases h with ⟨r, hr, -⟩
      simp at hr
    rw [hempty, Finset.sum_empty]
    simp
  | cons r rest ih =>
    intro Cond _
    have hpred : (fun a => ∃ q ∈ r :: rest, Cond q a) =
        (fun a => Cond r a ∨ ∃ q ∈ rest, Cond q a) := by
      funext a
      apply propext
      constructor
      · rintro ⟨q, hq, hcq⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl hcq
        · exact Or.inr ⟨q, hq', hcq⟩
      · rintro (h | ⟨q, hq, hcq⟩)
        · exact ⟨r, List.mem_cons_self, h⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, hcq⟩
    simp only [hpred]
    have hsplit := sum_filter_or_le_m4x8 A f hf (Cond r) (fun a => ∃ q ∈ rest, Cond q a)
    have hih := ih Cond
    calc
      (∑ a ∈ A.filter (fun a => Cond r a ∨ ∃ q ∈ rest, Cond q a), f a)
          ≤ (∑ a ∈ A.filter (Cond r), f a) +
            (∑ a ∈ A.filter (fun a => ∃ q ∈ rest, Cond q a), f a) := hsplit
      _ ≤ (∑ a ∈ A.filter (Cond r), f a) +
            (rest.map (fun q => ∑ a ∈ A.filter (Cond q), f a)).sum :=
        add_le_add le_rfl hih
      _ = ((r :: rest).map (fun q => ∑ a ∈ A.filter (Cond q), f a)).sum := by
        simp

/-- A finite list of affine slab conditions on prime exponent tuples has
reciprocal product mass bounded by a fixed constant times `(log x)^n e`. -/
theorem rows_layer_sum_m4x8 {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      let L := Real.log x
      let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
      let beta (p : ℕ) := Real.log (p : ℝ) / L
      let Rset := (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊).filter
        (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
      (∑ a ∈ Rset.filter (fun a => ∃ row ∈ rows,
          row.1 (Fin.last (n + 1)) ≠ 0 ∧
          (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
          |(∑ i, (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
            (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
            2 * |row.1 (Fin.last (n + 1))| * e / L),
        (∏ i, (a i : ℝ))⁻¹)
      ≤ C * (1 + L) ^ n * e := by
  classical
  let Cond : ℝ → ((Fin (n + 2) → ℝ) × ℝ × Bool) → (Fin (n + 1) → ℕ) → Prop :=
    fun x row a =>
      row.1 (Fin.last (n + 1)) ≠ 0 ∧
      (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
      |(∑ i, (row.1 i.castSucc - row.1 (Fin.last (n + 1))) *
          (Real.log (a i : ℝ) / Real.log x)) -
        (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
        2 * |row.1 (Fin.last (n + 1))| *
          Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x
  have hrowBound : ∀ row : (Fin (n + 2) → ℝ) × ℝ × Bool,
      ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
        let L := Real.log x
        let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
        let beta (p : ℕ) := Real.log (p : ℝ) / L
        let All := Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊
        let Rset := All.filter (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
        (∑ a ∈ Rset.filter (Cond x row), (∏ i, (a i : ℝ))⁻¹) ≤ C * (1 + L) ^ n * e := by
    intro row
    by_cases hact : row.1 (Fin.last (n + 1)) ≠ 0 ∧
        ∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))
    · obtain ⟨hcl, hgrad⟩ := hact
      let g : Fin (n + 1) → ℝ := fun i => row.1 i.castSucc - row.1 (Fin.last (n + 1))
      let B0 : ℝ := row.2.1 - row.1 (Fin.last (n + 1))
      let j : Fin (n + 1) := Classical.choose hgrad
      have hgj : g j ≠ 0 := by
        intro h0
        have hne := Classical.choose_spec hgrad
        exact hne (sub_eq_zero.mp h0)
      obtain ⟨C1, X1, hC1, hlay⟩ :=
        layer_reciprocal_sum_m4x8 (n := n) (δ := δ) hδ g j hgj B0
      have hgjpos : 0 < |g j| := abs_pos.mpr hgj
      obtain ⟨Xτ, hXτ⟩ := eventually_atTop.mp
        (eventually_const_mul_exp_lt_m4x8 (M := 4 * |row.1 (Fin.last (n + 1))|)
          (C := |g j|) (by positivity) hgjpos)
      refine ⟨C1 * (2 * |row.1 (Fin.last (n + 1))| + 1),
        max (max X1 Xτ) 3, by positivity, fun x hx => ?_⟩
      dsimp only
      set L : ℝ := Real.log x with hLdef
      set e : ℝ := Real.exp (-3 * L ^ (1 / 3 : ℝ)) with hedef
      have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
      have hx1 : 1 < x := by linarith
      have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos hx1
      have hX1x : X1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
      have hXτx : Xτ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
      let All := Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊
      let beta : ℕ → ℝ := fun p => Real.log (p : ℝ) / L
      let Rset := All.filter (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
      let τ : ℝ := 2 * |row.1 (Fin.last (n + 1))| * e / L
      have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
      have hτL : τ * L ≤ |g j| / 2 := by
        have hxτ := hXτ x hXτx
        have hτL_eq : τ * L = 2 * |row.1 (Fin.last (n + 1))| * e := by
          dsimp [τ]
          field_simp [hLpos.ne']
        rw [hτL_eq]
        linarith
      have hlayer := hlay x hX1x τ hτ0 hτL
      have hset : All.filter (fun a =>
            (∀ i, (a i).Prime ∧ δ ≤ beta (a i)) ∧
            |(∑ i, g i * beta (a i)) - B0| ≤ τ) =
          Rset.filter (Cond x row) := by
        ext a
        simp only [All, beta, Rset, Cond, g, B0, τ, L, e, Finset.mem_filter,
          Fintype.mem_piFinset]
        constructor <;> intro h <;> tauto
      rw [hset] at hlayer
      have hτe : τ * L + e = (2 * |row.1 (Fin.last (n + 1))| + 1) * e := by
        have hτL_eq : τ * L = 2 * |row.1 (Fin.last (n + 1))| * e := by
          dsimp [τ]
          field_simp [hLpos.ne']
        rw [hτL_eq]; ring
      have hbound_eq : C1 * (1 + Real.log x) ^ n *
            (τ * Real.log x + Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) =
          C1 * (2 * |row.1 (Fin.last (n + 1))| + 1) * (1 + L) ^ n * e := by
        have hLx : L = Real.log x := hLdef
        have hex : e = Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by rw [hedef, hLdef]
        rw [← hLx, ← hex, hτe]
        ring
      exact le_trans hlayer (le_of_eq hbound_eq)
    · refine ⟨0, 1, le_rfl, fun x hx => ?_⟩
      dsimp only
      set L : ℝ := Real.log x with hLdef
      set e : ℝ := Real.exp (-3 * L ^ (1 / 3 : ℝ)) with hedef
      have hempty : (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊).filter
          (fun a => (∀ i, (a i).Prime ∧ δ ≤ Real.log (a i : ℝ) / L) ∧
            Cond x row a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ h
        apply hact
        exact ⟨h.2.1, h.2.2.1⟩
      rw [Finset.filter_filter, hempty, Finset.sum_empty]
      simp
  choose Crow Xrow hCX using hrowBound
  have hCrow : ∀ row, 0 ≤ Crow row := fun row => (hCX row).1
  have hXrow : ∀ row x, Xrow row ≤ x →
      let L := Real.log x
      let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
      let beta (p : ℕ) := Real.log (p : ℝ) / L
      let All := Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊
      let Rset := All.filter (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
      (∑ a ∈ Rset.filter (Cond x row), (∏ i, (a i : ℝ))⁻¹) ≤
        Crow row * (1 + L) ^ n * e := fun row x hx => (hCX row).2 x hx
  let Xall := rows.foldr (fun row acc => max (Xrow row) acc) 1
  let Ctotal := (rows.map Crow).sum + 1
  have hCtotal : 0 ≤ Ctotal := by
    dsimp [Ctotal]
    have hsum : 0 ≤ (rows.map Crow).sum := List.sum_nonneg fun y hy => by
      obtain ⟨row, -, rfl⟩ := List.mem_map.mp hy
      exact hCrow row
    linarith
  have hXall : ∀ row ∈ rows, Xrow row ≤ Xall := by
    have hgeneral : ∀ (l : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) (acc : ℝ),
        ∀ row ∈ l, Xrow row ≤ l.foldr (fun r a => max (Xrow r) a) acc := by
      intro l
      induction l with
      | nil => intro acc row hrow; cases hrow
      | cons head tail ih =>
        intro acc row hrow
        rcases List.mem_cons.mp hrow with rfl | htail
        · simp only [List.foldr_cons]; exact le_max_left _ _
        · exact (ih acc row htail).trans (le_max_right _ _)
    intro row hrow
    exact hgeneral rows 1 row hrow
  refine ⟨Ctotal, max Xall 3, hCtotal, fun x hx => ?_⟩
  dsimp only
  set L : ℝ := Real.log x with hLdef
  set e : ℝ := Real.exp (-3 * L ^ (1 / 3 : ℝ)) with hedef
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos hx1
  have hXx : Xall ≤ x := (le_max_left _ _).trans hx
  let beta : ℕ → ℝ := fun p => Real.log (p : ℝ) / L
  let All := Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊
  let Rset := All.filter (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
  let f : (Fin (n + 1) → ℕ) → ℝ := fun a => (∏ i, (a i : ℝ))⁻¹
  have hf : ∀ a ∈ Rset, 0 ≤ f a := by
    intro a ha
    dsimp [f]
    positivity
  have hunion := sum_filter_exists_list_le_m4x8 Rset f hf rows (Cond x)
  have htarget : Rset.filter (fun a => ∃ row ∈ rows, Cond x row a) =
      Rset.filter (fun a => ∃ row ∈ rows,
          row.1 (Fin.last (n + 1)) ≠ 0 ∧
          (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
          |(∑ i, (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
            (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
            2 * |row.1 (Fin.last (n + 1))| * e / L) := by
    rfl
  -- the two expressions differ only by unfolding beta and e through the lets
  simp only [L, e, beta] at htarget ⊢
  have hstep : (∑ a ∈ Rset.filter (fun a => ∃ row ∈ rows, Cond x row a), f a) ≤
      (rows.map (fun row => ∑ a ∈ Rset.filter (Cond x row), f a)).sum := hunion
  calc
    (∑ a ∈ Rset.filter (fun a => ∃ row ∈ rows,
        row.1 (Fin.last (n + 1)) ≠ 0 ∧
        (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
        |(∑ i, (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
          (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
          2 * |row.1 (Fin.last (n + 1))| * e / L), f a)
        = (∑ a ∈ Rset.filter (fun a => ∃ row ∈ rows, Cond x row a), f a) := by rfl
    _ ≤ (rows.map (fun row => ∑ a ∈ Rset.filter (Cond x row), f a)).sum := hstep
    _ ≤ (rows.map (fun row => Crow row * (1 + L) ^ n * e)).sum := by
      apply List.sum_le_sum
      intro row hrow
      have hxr : Xrow row ≤ x := (hXall row hrow).trans hXx
      have hb := hXrow row x hxr
      simpa only [L, e, beta, All, Rset, f, Cond] using hb
    _ = (rows.map Crow).sum * ((1 + L) ^ n * e) := by
      have : (fun x_1 => Crow x_1 * (1 + L) ^ n * e) =
          (fun x_1 => Crow x_1 * ((1 + L) ^ n * e)) := by funext y; ring
      rw [this, List.sum_map_mul_right]
    _ ≤ Ctotal * (1 + L) ^ n * e := by
      have hc : (rows.map Crow).sum ≤ Ctotal := by dsimp [Ctotal]; linarith
      have hp : 0 ≤ (1 + L) ^ n * e := by
        apply mul_nonneg (pow_nonneg (by linarith) n)
        dsimp [e]; positivity
      nlinarith


/-- The number of ordered prime r-tuples with product a fixed positive
integer is at most the r-th power of the number of its prime factors with
multiplicity, hence polylogarithmic in the product. -/
theorem card_prime_tuples_prod_le_m4x8 {r : ℕ} (hr : 0 < r) {x : ℕ}
    (S : Finset (Fin r → ℕ))
    (hS : ∀ p ∈ S, (∀ i, (p i).Prime) ∧ ∏ i, p i = x) :
    S.card ≤ x.primeFactorsList.length ^ r := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hprodpos : 0 < ∏ i, p0 i :=
      Finset.prod_pos fun i _ => ((hS p0 hp0).1 i).pos
    have hx0 : x ≠ 0 := by
      intro hx
      have hEq : (∏ i, p0 i) = x := (hS p0 hp0).2
      rw [hx] at hEq
      rw [hEq] at hprodpos
      exact lt_irrefl 0 hprodpos
    have hx2 : 2 ≤ x := by
      have hge2 : 2 ^ r ≤ ∏ i, p0 i := by
        calc
          2 ^ r = ∏ _i : Fin r, (2 : ℕ) := by simp
          _ ≤ ∏ i, p0 i := by
            exact Finset.prod_le_prod (fun i _ => ((hS p0 hp0).1 i).two_le)
      rw [(hS p0 hp0).2] at hge2
      have hgt : 1 < 2 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
      omega
    have hnil : x.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil x).mpr hx2
    have hLpos : 0 < x.primeFactorsList.length := List.length_pos_iff.mpr hnil
    let L := x.primeFactorsList.length
    have hLpos' : 0 < L := by simpa only [L] using hLpos
    have hex (p : Fin r → ℕ) (hp : p ∈ S) (i : Fin r) :
        ∃ k : Fin L, x.primeFactorsList[k.val]'k.isLt = p i := by
      have hpi := (hS p hp).1 i
      have hdiv : p i ∣ x := by
        rw [← (hS p hp).2]
        exact Finset.dvd_prod_of_mem (fun j => p j) (Finset.mem_univ i)
      have hmem : p i ∈ x.primeFactorsList :=
        (Nat.mem_primeFactorsList hx0).mpr ⟨hpi, hdiv⟩
      obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨k, by simpa only [L] using hk⟩, hval⟩
    let f : (Fin r → ℕ) → (Fin r → Fin L) := fun p i =>
      if h : ∃ k : Fin L, x.primeFactorsList[k.val]'k.isLt = p i then
        Classical.choose h
      else ⟨0, hLpos'⟩
    have hfval (p : Fin r → ℕ) (hp : p ∈ S) (i : Fin r) :
        x.primeFactorsList[(f p i).val]'(f p i).isLt = p i := by
      have h := hex p hp i
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hinj : Set.InjOn f ↑S := by
      intro p hp q hq hpq
      have fpq : f p = f q := hpq
      funext i
      have hpval := hfval p hp i
      have hqval := hfval q hq i
      have hcong := congrFun fpq i
      calc
        p i = x.primeFactorsList[(f p i).val]'(f p i).isLt := hpval.symm
        _ = x.primeFactorsList[(f q i).val]'(f q i).isLt := by
          rw [hcong]
        _ = q i := hqval
    have hcard := Finset.card_le_card_of_injOn f
      (fun p hp => Finset.mem_univ (f p)) hinj
    have huniv : (Finset.univ : Finset (Fin r → Fin L)).card = L ^ r := by
      simp [Fintype.card_fun]
    rw [huniv] at hcard
    simpa only [L] using hcard
  · have hzero : S.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [hzero]
    exact Nat.zero_le _

/-- The stretched exponential divided by log x tends to zero. -/
theorem eventually_exp_div_log_lt_m4x8 {K C : ℝ} (hK : 0 ≤ K) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop,
      K * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x < C := by
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (4 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp Real.tendsto_log_atTop
  have hev := hroot.eventually_ge_atTop (max 1 (K / (3 * C) + 1))
  filter_upwards [hev, eventually_ge_atTop (Real.exp 1)] with x hx hxexp
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxexp
  have hLpos : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hL13pos : 0 < Real.log x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL43_ge : K / (3 * C) + 1 ≤ Real.log x ^ (4 / 3 : ℝ) :=
    (le_max_right _ _).trans hx
  have hL43pos : 0 < Real.log x ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
  let L := Real.log x
  let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  have hexp_ge : 1 + 3 * L ^ (1 / 3 : ℝ) ≤ Real.exp (3 * L ^ (1 / 3 : ℝ)) := by
    have := Real.add_one_le_exp (3 * L ^ (1 / 3 : ℝ))
    linarith
  have he_le : e ≤ 1 / (1 + 3 * L ^ (1 / 3 : ℝ)) := by
    dsimp only [e]
    rw [show -3 * L ^ (1 / 3 : ℝ) = -(3 * L ^ (1 / 3 : ℝ)) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) hexp_ge
  have hL43 : L ^ (4 / 3 : ℝ) = L * L ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hden : 3 * L ^ (4 / 3 : ℝ) ≤ L * (1 + 3 * L ^ (1 / 3 : ℝ)) := by
    rw [hL43]
    nlinarith [hLpos, hL13pos]
  have hEL : e / L ≤ 1 / (3 * L ^ (4 / 3 : ℝ)) := by
    calc
      e / L ≤ (1 / (1 + 3 * L ^ (1 / 3 : ℝ))) / L :=
        div_le_div_of_nonneg_right he_le hLpos.le
      _ = 1 / (L * (1 + 3 * L ^ (1 / 3 : ℝ))) := by field_simp
      _ ≤ 1 / (3 * L ^ (4 / 3 : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hden
  have hKC : K / (3 * L ^ (4 / 3 : ℝ)) < C := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * L ^ (4 / 3 : ℝ))]
    have hlt : K / (3 * C) < L ^ (4 / 3 : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 3 * C)
    have hcancel : 3 * C * (K / (3 * C)) = K := by
      field_simp [hC.ne']
    rw [hcancel] at hmul
    linarith
  calc
    K * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x
        = K * (e / L) := by dsimp only [e, L]; ring
    _ ≤ K * (1 / (3 * L ^ (4 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hEL hK
    _ = K / (3 * L ^ (4 / 3 : ℝ)) := by ring
    _ < C := hKC

/-- For all rows of a finite list with zero gradient in the first coordinates,
apart from exact boundary rows, the slab threshold is eventually below the
distance to the row boundary. -/
theorem eventually_zero_grad_slab_m4x8 {n : ℕ}
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) :
    ∀ᶠ x : ℝ in atTop, ∀ row ∈ rows,
      row.1 (Fin.last (n + 1)) ≠ 0 →
      (∀ i : Fin (n + 1), row.1 i.castSucc = row.1 (Fin.last (n + 1))) →
      row.1 (Fin.last (n + 1)) ≠ row.2.1 →
      2 * |row.1 (Fin.last (n + 1))| *
          Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x <
        |row.1 (Fin.last (n + 1)) - row.2.1| := by
  induction rows with
  | nil => filter_upwards; simp
  | cons row rest ih =>
    have hrow : ∀ᶠ x : ℝ in atTop,
        (row.1 (Fin.last (n + 1)) ≠ 0 →
        (∀ i : Fin (n + 1), row.1 i.castSucc = row.1 (Fin.last (n + 1))) →
        row.1 (Fin.last (n + 1)) ≠ row.2.1 →
        2 * |row.1 (Fin.last (n + 1))| *
            Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x <
          |row.1 (Fin.last (n + 1)) - row.2.1|) := by
      by_cases hc : row.1 (Fin.last (n + 1)) ≠ 0 ∧
          row.1 (Fin.last (n + 1)) ≠ row.2.1
      · have hD : 0 < |row.1 (Fin.last (n + 1)) - row.2.1| :=
          abs_pos.mpr (sub_ne_zero.mpr hc.2)
        exact (eventually_exp_div_log_lt_m4x8
          (K := 2 * |row.1 (Fin.last (n + 1))|) (by positivity) hD).mono
          (fun x hx hc0 hg hne => hx)
      · filter_upwards with x hc0 hg hne
        exact absurd ⟨hc0, hne⟩ hc
    filter_upwards [hrow, ih] with x hxrow hxrest row hmem hc hg hne
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hxrow hc hg hne
    · exact hxrest row htail hc hg hne

/-- Any fixed power of `1 + log x` times the stretched exponential is
eventually below a constant times any negative power of log x. -/
theorem eventually_poly_log_mul_exp_le_m4x8 (m : ℕ) (A : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      (1 + Real.log x) ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤
        C * Real.log x ^ (-A) := by
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsave : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (A + (m : ℝ)) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (A + (m : ℝ))) 3
      (by norm_num)).comp hroot
    filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (A + (m : ℝ))) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (A + (m : ℝ))) = A + (m : ℝ) by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hsave.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨(2 : ℝ) ^ m, max X (Real.exp 1), by positivity, fun x hx => ?_⟩
  obtain ⟨hsavev, hxexp⟩ := hX x ((le_max_left _ _).trans hx)
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxexp
  have hLpos : 0 < Real.log x := zero_lt_one.trans_le hL1
  have h1L : 1 + Real.log x ≤ 2 * Real.log x := by linarith
  have hpow : (1 + Real.log x) ^ m ≤ (2 * Real.log x) ^ m :=
    pow_le_pow_left₀ (by linarith) h1L m
  have hLe : Real.log x ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.log x ^ (-A) := by
    have hsplit : Real.log x ^ (A + (m : ℝ)) =
        Real.log x ^ A * Real.log x ^ (m : ℝ) :=
      Real.rpow_add hLpos A (m : ℝ)
    have hApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos A
    have hm_eq : Real.log x ^ (m : ℝ) = Real.log x ^ m := Real.rpow_natCast _ m
    rw [hsplit, hm_eq] at hsavev
    have hmul : Real.log x ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤
        1 / Real.log x ^ A := by
      rw [le_div_iff₀ hApos]
      nlinarith [hsavev]
    rw [Real.rpow_neg hLpos.le, ← one_div]
    exact hmul
  calc
    (1 + Real.log x) ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
        ≤ (2 * Real.log x) ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 : ℝ) ^ m * (Real.log x ^ m * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) := by
      rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ m * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hLe (by positivity)

/-- The length of the prime factor list of n is at most twice log n. -/
theorem primeFactorsList_length_le_log_m4x8 {x : ℕ} (hx : 2 ≤ x) :
    (x.primeFactorsList.length : ℝ) ≤ 2 * Real.log x := by
  have hx0 : x ≠ 0 := by omega
  have hprod2 : 2 ^ x.primeFactorsList.length ≤ x := by
    conv_rhs => rw [← Nat.prod_primeFactorsList hx0]
    have hlist : ∀ (l : List ℕ), (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hall
        have ha : 2 ≤ a := hall a (by simp)
        have ht : ∀ p ∈ t, 2 ≤ p := fun p hp => hall p (by simp [hp])
        have hih := ih ht
        rw [List.length_cons, pow_succ, List.prod_cons]
        have htpos : 2 ^ t.length ≤ t.prod := hih
        nlinarith [ha, hih, show (0:ℕ) < 2 ^ t.length from by positivity]
    apply hlist
    intro p hp
    exact (Nat.prime_of_mem_primeFactorsList hp).two_le
  have h2pow_pos : (0 : ℝ) < ((2 : ℕ) ^ x.primeFactorsList.length : ℕ) := by positivity
  have hcastx : (((2 : ℕ) ^ x.primeFactorsList.length : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hprod2
  have hlog := Real.log_le_log h2pow_pos hcastx
  have hlogpow : Real.log (((2 : ℕ) ^ x.primeFactorsList.length : ℕ) : ℝ) =
      (x.primeFactorsList.length : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlogpow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlen_nonneg : (0 : ℝ) ≤ (x.primeFactorsList.length : ℝ) := Nat.cast_nonneg _
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  nlinarith

/-- A power of log x is eventually dominated by the reference width times
any negative power of log x. -/
theorem eventually_log_pow_le_referenceWidth_m4x8 (M : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (Real.log x) ^ M ≤ referenceWidth x * Real.log x ^ (-A) := by
  let N := M + Nat.ceil A
  have hAN : A ≤ ((N - M : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil A
    have hNM : N - M = Nat.ceil A := by dsimp [N]; omega
    rw [hNM]
    exact h1
  have hNge : M ≤ N := by dsimp [N]; omega
  have hlogdiv : Tendsto (fun x : ℝ => Real.log x / 4) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) Real.tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ =>
      (Real.log x / 4) ^ N * Real.exp (-(Real.log x / 4))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hlogdiv
  have hroot23 : Tendsto (fun x : ℝ => Real.log x ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((ht.eventually (ge_mem_nhds zero_lt_one)).and
      ((hroot23.eventually_ge_atTop 6).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop
        (max (4 * Real.log ((4 : ℝ) ^ N)) (max 1 216))).and
      (eventually_ge_atTop (2 : ℝ)))))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨htv, hrootv, hLge, hx2⟩ := hX x hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let L := Real.log x
  have hLpos : 0 < L := Real.log_pos hx1
  have hLparts : 4 * Real.log ((4 : ℝ) ^ N) ≤ L ∧ 216 ≤ L := by
    have h := hLge
    simp only [max_le_iff, L] at h
    exact ⟨h.1, h.2.2⟩
  have hLge216 : 216 ≤ L := hLparts.2
  have hLge_log : 4 * Real.log ((4 : ℝ) ^ N) ≤ L := hLparts.1
  have hL1 : 1 ≤ L := by linarith
  have hpow4 : L ^ N ≤ (4 : ℝ) ^ N * Real.exp (L / 4) := by
    have htv' : (L / 4) ^ N * Real.exp (-(L / 4)) ≤ 1 := by simpa [L] using htv
    have hdiv : (L / 4) ^ N / Real.exp (L / 4) ≤ 1 := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      exact htv'
    have h1 : (L / 4) ^ N ≤ Real.exp (L / 4) :=
      (div_le_one (Real.exp_pos (L / 4))).mp hdiv
    have h3 : (4 : ℝ) ^ N * (L / 4) ^ N = L ^ N := by
      rw [div_pow]
      field_simp [show (4 : ℝ) ^ N ≠ 0 by positivity]
    calc
      L ^ N = (4 : ℝ) ^ N * (L / 4) ^ N := h3.symm
      _ ≤ (4 : ℝ) ^ N * Real.exp (L / 4) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3root : 3 * L ^ (1 / 3 : ℝ) ≤ L / 2 := by
    have hL13pos : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hsplitL : L = L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    have h23 : (6 : ℝ) ≤ L ^ (2 / 3 : ℝ) := hrootv
    nlinarith [hL13pos, hsplitL, h23]
  have hlog4 : Real.log ((4 : ℝ) ^ N) ≤ L / 4 := by
    linarith [hLge_log]
  have h4le : (4 : ℝ) ^ N ≤ Real.exp (L / 4) := by
    have := Real.exp_le_exp.mpr hlog4
    rwa [Real.exp_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ N)] at this
  have hH_eq : referenceWidth x = Real.exp (L - 3 * L ^ (1 / 3 : ℝ)) := by
    have harg : L - 3 * L ^ (1 / 3 : ℝ) = Real.log x + (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
      dsimp [L]; ring
    rw [harg, Real.exp_add, Real.exp_log hx0]
    dsimp [referenceWidth, L]
  have hH_ge : (4 : ℝ) ^ N * Real.exp (L / 4) ≤ referenceWidth x := by
    rw [hH_eq]
    have hhalf : L / 2 ≤ L - 3 * L ^ (1 / 3 : ℝ) := by linarith
    have hexp1 : Real.exp (L / 2) ≤ Real.exp (L - 3 * L ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr hhalf
    have hexp2 : Real.exp (L / 2) = Real.exp (L / 4) * Real.exp (L / 4) := by
      rw [show L / 2 = L / 4 + L / 4 by ring, Real.exp_add]
    have hmul : (4 : ℝ) ^ N * Real.exp (L / 4) ≤
        Real.exp (L / 4) * Real.exp (L / 4) := by
      apply mul_le_mul_of_nonneg_right h4le (Real.exp_pos _).le
      -- order: 4^N * exp <= exp * exp
    rw [← hexp2] at hmul
    exact hmul.trans hexp1
  have hLM : L ^ M * L ^ A ≤ L ^ N := by
    have hM : L ^ M = L ^ (M : ℝ) := (Real.rpow_natCast L M).symm
    rw [hM, ← Real.rpow_add hLpos, ← Real.rpow_natCast L N]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    have hAN : A ≤ ((Nat.ceil A : ℕ) : ℝ) := Nat.le_ceil A
    have hNcast : (N : ℝ) = (M : ℝ) + ((Nat.ceil A : ℕ) : ℝ) := by
      dsimp [N]
      norm_num
    rw [hNcast]
    linarith
  have hLneg : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hLpos.le A
  rw [hLneg, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
  calc
    L ^ M * L ^ A ≤ L ^ N := hLM
    _ ≤ (4 : ℝ) ^ N * Real.exp (L / 4) := hpow4
    _ ≤ referenceWidth x := hH_ge


/-- Eventually `x ^ (-(δ/2))` is at most the stretched exponential. -/
theorem eventually_rpow_neg_le_exp_m4x8 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (x : ℝ) ^ (-(δ / 2)) ≤
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
  have hlog23 : Tendsto (fun x : ℝ => Real.log x ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop
  have hev := (hlog23.eventually_ge_atTop (max 1 (6 / δ))).and
    (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hev] with x hx
  obtain ⟨hL23, hx1⟩ := hx
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  have hL13 : 0 < Real.log x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hL23' : 6 / δ ≤ Real.log x ^ (2 / 3 : ℝ) := (le_max_right _ _).trans hL23
  have hsplit : Real.log x = Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hcond : 3 * Real.log x ^ (1 / 3 : ℝ) ≤ (δ / 2) * Real.log x := by
    have h1 : (δ / 2) * Real.log x ^ (2 / 3 : ℝ) ≥ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hL23' (show 0 ≤ δ / 2 by positivity)
      field_simp at hmul ⊢
      linarith
    calc
      3 * Real.log x ^ (1 / 3 : ℝ) ≤
          ((δ / 2) * Real.log x ^ (2 / 3 : ℝ)) * Real.log x ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hL13.le
      _ = (δ / 2) * (Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ)) := by ring
      _ = (δ / 2) * Real.log x := by rw [← hsplit]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  calc
    (x : ℝ) ^ (-(δ / 2)) = Real.exp (-(δ / 2) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1 <;> ring
    _ ≤ Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Reciprocal sum over an integer interval of relative width at most the
reference width and above `x ^ (δ/2)` is at most three stretched exponentials. -/
theorem short_interval_recip_le_m4x8 {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      let e := Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
      e ≤ 1 / 2 ∧ ∀ u v : ℝ, x ^ (δ / 2) ≤ u → u ≤ v →
        v ≤ u / (1 - e) →
        (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (n : ℝ)⁻¹) ≤ 3 * e := by
  have hpowv := eventually_rpow_neg_le_exp_m4x8 hδ
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop,
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 / 2 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 3 (by norm_num)).comp hroot
    have he := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    simpa [Function.comp_def] using he
  have hxbig : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (δ / 2) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 2)).eventually_ge_atTop 2
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hpowv.and (hsmall.and (hxbig.and (eventually_ge_atTop (2 : ℝ)))))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hxpowv, hsmallv, hxbigv, hx2⟩ := hX x hx
  refine ⟨hsmallv, fun u v hu huv hv => ?_⟩
  let e := Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
  have he0 : 0 < e := Real.exp_pos _
  have hx1 : 1 < x := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hu
  by_cases hAB : ⌊u⌋₊ ≤ ⌊v⌋₊
  · have hsum : (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (n : ℝ)⁻¹) ≤
        (⌊v⌋₊ - ⌊u⌋₊ : ℕ) * (u⁻¹) := by
      calc
        _ ≤ ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, u⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have hnU : u < (n : ℝ) := by
            have hlo := (Finset.mem_Ioc.mp hn).1
            have := Nat.lt_of_floor_lt hlo
            exact_mod_cast this
          exact inv_anti₀ hu0 hnU.le
        _ = (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card * u⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = (⌊v⌋₊ - ⌊u⌋₊ : ℕ) * u⁻¹ := by rw [Nat.card_Ioc]
    have hcount : ((⌊v⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) ≤ v - u + 1 := by
      have hB : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (by linarith)
      have hA : u - 1 < (⌊u⌋₊ : ℝ) := by
        have := Nat.floor_le (le_of_lt hu0)
        have hlt := Nat.lt_floor_add_one u
        linarith
      have hcast : ((⌊v⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) = (⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) :=
        Nat.cast_sub hAB
      rw [hcast]; linarith
    have hratio : (v - u) / u ≤ 2 * e := by
      have hvle : v ≤ u / (1 - e) := hv
      have h1 : v / u ≤ 1 / (1 - e) := by
        have hpos : 0 < 1 - e := by linarith
        rw [div_le_iff₀ hu0]
        rw [show (1 : ℝ) / (1 - e) * u = u / (1 - e) by ring]
        rw [le_div_iff₀ hpos]
        exact (le_div_iff₀ hpos).mp (by simpa using hvle)
      have h2 : v / u - 1 ≤ e / (1 - e) := by
        have := sub_le_sub_right h1 1
        have heq : 1 / (1 - e) - 1 = e / (1 - e) := by
          have hpos : 0 < 1 - e := by linarith
          field_simp [hpos.ne']
          ring
        rw [heq] at this
        exact this
      have h3 : e / (1 - e) ≤ 2 * e := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - e)]
        nlinarith
      have : (v - u) / u = v / u - 1 := by field_simp
      linarith
    have hinv : 1 / u ≤ e := by
      have hu_ge : x ^ (δ / 2) ≤ u := hu
      have := inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hu_ge
      calc
        1 / u ≤ 1 / x ^ (δ / 2) := by simpa [one_div] using this
        _ = (x : ℝ) ^ (-(δ / 2)) := by
          rw [Real.rpow_neg (zero_lt_one.trans hx1).le, one_div]
        _ ≤ e := hxpowv
    calc
      (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (n : ℝ)⁻¹) ≤ (⌊v⌋₊ - ⌊u⌋₊ : ℕ) * u⁻¹ := hsum
      _ ≤ (v - u + 1) * u⁻¹ := by gcongr
      _ = (v - u) / u + 1 / u := by field_simp
      _ ≤ 2 * e + e := add_le_add hratio hinv
      _ = 3 * e := by ring
  · have hempty : Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ = ∅ :=
      Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

/-- A prime set in a multiplicatively short window above a positive power of x,
whose products with P lie in the reference window, has cardinality at most
three reference widths divided by P. -/
theorem window_card_le_m4x8 {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      let AD := ⌊x - referenceWidth x⌋₊
      let B := ⌊x⌋₊
      0 < referenceWidth x ∧
      ∀ (P : ℕ) (S : Finset ℕ), 0 < P → (P : ℝ) ≤ x ^ (1 - δ) →
        (∀ p ∈ S, p.Prime ∧ AD < P * p ∧ P * p ≤ B) →
        (S.card : ℝ) ≤ 3 * referenceWidth x / P := by
  obtain ⟨X0, hX0⟩ := short_interval_recip_le_m4x8 hδ
  have hpowv := eventually_rpow_neg_le_exp_m4x8 hδ
  have hxbig : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (δ / 2) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 2)).eventually_ge_atTop 2
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop,
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 / 2 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 3 (by norm_num)).comp hroot
    have he := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    simpa [Function.comp_def] using he
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((eventually_ge_atTop X0).and (hxbig.and (hsmall.and (eventually_ge_atTop (2 : ℝ)))))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hxX0, hxbigv, hsmallv, hx2⟩ := hX x hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hHpos : 0 < referenceWidth x := referenceWidth_pos hx0
  refine ⟨hHpos, fun P S hP hPx hS => ?_⟩
  let e := Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
  let AD := ⌊x - referenceWidth x⌋₊
  let B := ⌊x⌋₊
  have he0 : 0 < e := Real.exp_pos _
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  let u : ℝ := (x - referenceWidth x) / P
  let v : ℝ := x / P
  have hflooru : ⌊u⌋₊ = AD / P := by
    dsimp [u, AD]
    rw [Nat.floor_div_natCast]
  have hfloorv : ⌊v⌋₊ = B / P := by
    dsimp [v, B]
    rw [Nat.floor_div_natCast]
  have hxH_eq : x - referenceWidth x = x * (1 - e) := by
    dsimp [e, referenceWidth]; ring
  have hPinv : (x : ℝ) ^ (-(1 - δ)) ≤ 1 / (P : ℝ) := by
    rw [le_div_iff₀ hPpos]
    calc
      (x : ℝ) ^ (-(1 - δ)) * (P : ℝ) ≤ (x : ℝ) ^ (-(1 - δ)) * x ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left hPx (Real.rpow_nonneg hx0.le _)
      _ = 1 := by
        rw [← Real.rpow_add hx0]
        norm_num
  have hu_ge : x ^ (δ / 2) ≤ u := by
    have hu_eq : u = x * (1 - e) * (1 / (P : ℝ)) := by
      dsimp [u]; rw [hxH_eq]; field_simp
    have hxδ_eq : x * (x : ℝ) ^ (-(1 - δ)) = x ^ δ := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1; ring
    have hlt : x * (1 - e) * (1 / (P : ℝ)) ≥ x ^ δ * (1 - e) := by
      have h1 : (1 - e) ≥ 0 := by linarith
      calc
        x * (1 - e) * (1 / (P : ℝ)) = x * (1 - e) * (1 / (P : ℝ)) := rfl
        _ ≥ x * (1 - e) * (x : ℝ) ^ (-(1 - δ)) := by
          apply mul_le_mul_of_nonneg_left hPinv
          have : 0 ≤ 1 - e := by linarith [hsmallv]
          positivity
        _ = x ^ δ * (1 - e) := by
          rw [← hxδ_eq]; ring
    have hxδsplit : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hu_eq]
    have hxbigpos : (0 : ℝ) ≤ x ^ (δ / 2) := Real.rpow_nonneg hx0.le _
    have hone_minus : (1 / 2 : ℝ) ≤ 1 - e := by linarith
    calc
      x ^ (δ / 2) ≤ x ^ (δ / 2) * (1 : ℝ) := by rw [mul_one]
      _ ≤ x ^ (δ / 2) * (x ^ (δ / 2) * (1 - e)) := by
        apply mul_le_mul_of_nonneg_left _ hxbigpos
        calc
          (1 : ℝ) ≤ x ^ (δ / 2) * (1 / 2) := by nlinarith [hxbigv]
          _ ≤ x ^ (δ / 2) * (1 - e) := by
            apply mul_le_mul_of_nonneg_left hone_minus hxbigpos
      _ = x ^ δ * (1 - e) := by rw [hxδsplit]; ring
      _ ≤ x * (1 - e) * (1 / (P : ℝ)) := hlt
  have hv_ratio : v ≤ u / (1 - e) := by
    have hu_eq : u = (x - referenceWidth x) / (P : ℝ) := rfl
    have hv_eq : v = x / (P : ℝ) := rfl
    have h1e : 0 < 1 - e := by linarith [hsmallv]
    rw [hu_eq, hv_eq, hxH_eq, le_div_iff₀ h1e]
    field_simp [hPpos.ne', h1e.ne']
    norm_num
  have hu0 : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hu_ge
  have huv : u ≤ v := by
    dsimp [u, v]
    exact div_le_div_of_nonneg_right (by linarith [hHpos]) hPpos.le
  have hsub : S ⊆ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hpu : u < (p : ℝ) := by
      dsimp [u]
      rw [div_lt_iff₀ hPpos]
      have hxHnonneg : 0 ≤ x - referenceWidth x := by
        rw [hxH_eq]
        have : 0 ≤ 1 - e := by linarith [hsmallv]
        positivity
      have hfloor_lt : AD < P * p := hlo
      have hreal : x - referenceWidth x < ((P * p : ℕ) : ℝ) := by
        have := (Nat.floor_lt hxHnonneg).mp hfloor_lt
        exact this
      have hcast : ((P * p : ℕ) : ℝ) = (P : ℝ) * (p : ℝ) := by push_cast; ring
      rw [hcast] at hreal
      linarith
    have hpv : (p : ℝ) ≤ v := by
      dsimp [v]
      rw [le_div_iff₀ hPpos]
      have hreal : ((P * p : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr hhi).trans (Nat.floor_le hx0.le)
      have hcast : ((P * p : ℕ) : ℝ) = (P : ℝ) * (p : ℝ) := by push_cast; ring
      rw [hcast] at hreal
      linarith
    have hfloor_lt_p : ⌊u⌋₊ < p := (Nat.floor_lt hu0.le).mpr hpu
    have hp_floor_v : p ≤ ⌊v⌋₊ := Nat.le_floor hpv
    exact Finset.mem_Ioc.mpr ⟨hfloor_lt_p, hp_floor_v⟩
  have hsumS : (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hshort := hX0 x hxX0
  obtain ⟨-, hshort'⟩ := hshort
  have hsum_bound := hshort' u v hu_ge huv hv_ratio
  have hcard_point : (S.card : ℝ) ≤ (x / (P : ℝ)) * ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have hterm : ∀ p ∈ S, (1 : ℝ) ≤ (x / (P : ℝ)) * (p : ℝ)⁻¹ := by
      intro p hp
      obtain ⟨hpp, -, hhi⟩ := hS p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hPp_le_x : (P : ℝ) * (p : ℝ) ≤ x := by
        have hreal : ((P * p : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr hhi).trans (Nat.floor_le hx0.le)
        have hcast : ((P * p : ℕ) : ℝ) = (P : ℝ) * (p : ℝ) := by push_cast; ring
        rwa [hcast] at hreal
      rw [show (x / (P : ℝ)) * (p : ℝ)⁻¹ = x / ((P : ℝ) * (p : ℝ)) by field_simp]
      rw [le_div_iff₀ (mul_pos hPpos hp0)]
      linarith
    calc
      (S.card : ℝ) = ∑ p ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ S, (x / (P : ℝ)) * (p : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (x / (P : ℝ)) * ∑ p ∈ S, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
  have hxP_nonneg : 0 ≤ x / (P : ℝ) := by positivity
  calc
    (S.card : ℝ) ≤ (x / (P : ℝ)) * ∑ p ∈ S, (p : ℝ)⁻¹ := hcard_point
    _ ≤ (x / (P : ℝ)) * (3 * e) := mul_le_mul_of_nonneg_left (hsumS.trans hsum_bound) hxP_nonneg
    _ = 3 * referenceWidth x / (P : ℝ) := by
      dsimp [e, referenceWidth]
      field_simp [hPpos.ne']
end LeanLab.BHP1997.PrimeCellGrid_m4x8
