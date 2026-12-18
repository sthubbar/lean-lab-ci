/-
P0069 pages 24 and 42. Bounds for the final factor order condition and the
boundary bands used in approximating a discarded C5 region by boxes.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace LeanLab.BHP1997.T131C5Boundary866

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- P0069 pages 24 and 42. Fix the product of the first four factors.
The fifth factors whose square crosses the reference window have small reciprocal sum. -/
theorem last_factor_clip_reciprocal_sum {x y m : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hhalf : y ≤ x / 2) (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ n ∈ s, x - y ≤ m * (n : ℝ) ^ 2 ∧ m * (n : ℝ) ^ 2 ≤ x) :
    (∑ n ∈ s, (1 : ℝ) / n) ≤ 2 * (y / x) + 2 / Real.sqrt (x / m) := by
  let z := Real.sqrt (x / m)
  let r := y / x
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hx hm)
  have hr : 0 ≤ r := div_nonneg hy hx.le
  have hhalf' : r ≤ 1 / 2 := (div_le_iff₀ hx).2 (by linarith)
  let w := (1 - r) * z
  have hw : 0 < w := mul_pos (by linarith) hz
  have hzw : z / 2 ≤ w :=
    calc
      z / 2 = (1 / 2 : ℝ) * z := by ring
      _ ≤ w := mul_le_mul_of_nonneg_right (by linarith) hz.le
  have hz2 : m * z ^ 2 = x := by
    rw [Real.sq_sqrt (div_nonneg hx.le hm.le)]
    field_simp
  have hw2 : m * w ^ 2 ≤ x - y := by
    calc
      m * w ^ 2 = (1 - r) ^ 2 * (m * z ^ 2) := by dsimp [w]; ring
      _ = (1 - r) ^ 2 * x := by rw [hz2]
      _ ≤ (1 - r) * x := mul_le_mul_of_nonneg_right (by
        nlinarith [mul_nonneg hr (show 0 ≤ 1 - r by linarith)]) hx.le
      _ = x - y := by dsimp [r]; field_simp
  have hbounds (n : ℕ) (hn : n ∈ s) : w ≤ (n : ℝ) ∧ (n : ℝ) ≤ z := by
    obtain ⟨hnL, hnU⟩ := hs n hn
    constructor
    · rw [← sq_le_sq₀ hw.le (Nat.cast_nonneg n)]
      exact (mul_le_mul_iff_right₀ hm).mp (hw2.trans hnL)
    · rw [← sq_le_sq₀ (Nat.cast_nonneg n) hz.le]
      exact (mul_le_mul_iff_right₀ hm).mp (hnU.trans_eq hz2.symm)
  have hcount : (s.card : ℝ) ≤ r * z + 1 := by
    have hcard : s.card ≤ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).card := by
      apply Finset.card_le_card
      intro n hn
      have ⟨hl, hu⟩ := hbounds n hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hl, Nat.le_floor hu⟩
    rw [Nat.card_Icc] at hcard
    by_cases h : ⌈w⌉₊ ≤ ⌊z⌋₊ + 1
    · have hcast : (s.card : ℝ) ≤ (⌊z⌋₊ : ℝ) + 1 - (⌈w⌉₊ : ℝ) := by
        exact_mod_cast hcard
      have he : z - w = r * z := by dsimp [w]; ring
      linarith [Nat.floor_le hz.le, Nat.le_ceil w]
    · have hzero : s.card = 0 := by omega
      rw [hzero, Nat.cast_zero]
      positivity
  calc
    (∑ n ∈ s, (1 : ℝ) / n) ≤ ∑ _n ∈ s, 2 / z := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        (1 : ℝ) / n ≤ 1 / (z / 2) :=
          one_div_le_one_div_of_le (by positivity) (hzw.trans (hbounds n hn).1)
        _ = 2 / z := by ring
    _ = (s.card : ℝ) * (2 / z) := by simp [nsmul_eq_mul]
    _ ≤ (r * z + 1) * (2 / z) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 2 * (y / x) + 2 / Real.sqrt (x / m) := by
      change (r * z + 1) * (2 / z) = 2 * r + 2 / z
      field_simp

/-- P0069 page 42. The volume of a thin band of a nonconstant linear inequality
inside an exponent box is bounded by the maximum length of one coordinate section
times the volume in the other four coordinates. -/
theorem c5_polytope_band_volume_le (a : Fin 5 → ℝ) (j : Fin 5) (ha : a j ≠ 0)
    (b l u δ : ℝ) :
    volume {α : Fin 5 → ℝ | (∀ i, α i ∈ Icc l u) ∧ |(∑ i, a i * α i) - b| ≤ δ} ≤
      ENNReal.ofReal (2 * δ / |a j|) * ENNReal.ofReal (u - l) ^ 4 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) j
  let B : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun _ => Icc l u)
  let center (y : Fin 4 → ℝ) := (b - ∑ i, a (j.succAbove i) * y i) / a j
  let r := δ / |a j|
  let E : Set (ℝ × (Fin 4 → ℝ)) :=
    {p | p.2 ∈ B ∧ p.1 ∈ Icc (center p.2 - r) (center p.2 + r)}
  have hB : MeasurableSet B :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc
  have hc : Measurable center := by fun_prop
  have hE : MeasurableSet E := by
    have hL : Measurable fun p : ℝ × (Fin 4 → ℝ) => center p.2 - r :=
      (hc.comp measurable_snd).sub measurable_const
    have hU : Measurable fun p : ℝ × (Fin 4 → ℝ) => center p.2 + r :=
      (hc.comp measurable_snd).add measurable_const
    exact (hB.preimage measurable_snd).inter
      ((measurableSet_le hL measurable_fst).inter (measurableSet_le measurable_fst hU))
  have hcontain : {α : Fin 5 → ℝ | (∀ i, α i ∈ Icc l u) ∧ |(∑ i, a i * α i) - b| ≤ δ} ⊆
      e ⁻¹' E := by
    intro α hα
    obtain ⟨hbox, hband⟩ := hα
    change (fun i : Fin 4 => α (j.succAbove i)) ∈ B ∧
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
  have hvolB : volume B = ENNReal.ofReal (u - l) ^ 4 := by
    change volume (Set.pi (Set.univ : Set (Fin 4)) fun _ => Icc l u) = _
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfiber (y : Fin 4 → ℝ) :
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
    _ = volume E := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) j).measure_preimage hE.nullMeasurableSet
    _ = ENNReal.ofReal (2 * δ / |a j|) * ENNReal.ofReal (u - l) ^ 4 := by
      change ((volume : Measure ℝ).prod (volume : Measure (Fin 4 → ℝ))) E = _
      rw [Measure.prod_apply_symm hE]
      simp_rw [hfiber]
      rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, hvolB]

/-- P0069 page 42. One-dimensional cell mass errors control the weighted
five-dimensional box sum over any chosen collection of boxes. -/
theorem c5_cell_product_error {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (R : Finset (Fin 5 → ι)) (hR : R ⊆ Fintype.piFinset (fun _ : Fin 5 => I))
    (u v : ι → ℝ) (hu : ∀ i ∈ I, 0 ≤ u i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (f : (Fin 5 → ι) → ℝ) {B M E : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ R, |f p| ≤ B)
    (hM : (∑ i ∈ I, max (u i) (v i)) ≤ M)
    (hE : (∑ i ∈ I, |u i - v i|) ≤ E) :
    |(∑ p ∈ R, f p * ∏ i, u (p i)) - (∑ p ∈ R, f p * ∏ i, v (p i))| ≤
      10 * B * M ^ 4 * E := by
  let P := Fintype.piFinset (fun _ : Fin 5 => I)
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
  have hpoint (p : Fin 5 → ι) (hp : p ∈ P) :
      |(∏ i, u (p i)) - ∏ i, v (p i)| ≤
        ((∏ i, w (p i)) - ∏ i, u (p i)) + ((∏ i, w (p i)) - ∏ i, v (p i)) := by
    have hpi : ∀ j, p j ∈ I := Fintype.mem_piFinset.mp hp
    have hpu : (∏ i, u (p i)) ≤ ∏ i, w (p i) :=
      Finset.prod_le_prod₀ (fun i _ => hu (p i) (hpi i)) (fun _ _ => le_max_left _ _)
    have hpv : (∏ i, v (p i)) ≤ ∏ i, w (p i) :=
      Finset.prod_le_prod₀ (fun i _ => hv (p i) (hpi i)) (fun _ _ => le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith
  have hbox (k : ι → ℝ) : ∑ p ∈ P, ∏ i, k (p i) = (∑ i ∈ I, k i) ^ 5 := by
    change (∑ p ∈ Fintype.piFinset (fun _ : Fin 5 => I), ∏ i, k (p i)) = _
    rw [← Finset.prod_univ_sum (fun _ : Fin 5 => I) (fun _ i => k i)]
    simp
  have hpower (D : ℝ) (hD : 0 ≤ D) (hDW : D ≤ W) (hd : W - D ≤ E) :
      W ^ 5 - D ^ 5 ≤ E * 5 * M ^ 4 := by
    have hpow := abs_pow_sub_pow_le (a := W) (b := D) (n := 5)
    simp only [abs_of_nonneg hW, abs_of_nonneg hD, abs_of_nonneg (sub_nonneg.mpr hDW),
      max_eq_left hDW, Nat.cast_ofNat] at hpow
    norm_num at hpow
    refine (le_abs_self _).trans (hpow.trans ?_)
    gcongr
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
    _ = B * ((W ^ 5 - U ^ 5) + (W ^ 5 - V ^ 5)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hbox, hbox, hbox]
    _ ≤ B * (E * 5 * M ^ 4 + E * 5 * M ^ 4) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (hpower U hU hUW hdiffU)
        (hpower V hV hVW hdiffV)) hB
    _ = _ := by ring


end LeanLab.BHP1997.T131C5Boundary866
