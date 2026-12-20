import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import LeanLab.BHP1997.T131PrincipalKernel1208

/-!
P0069 page 42. The continuous contribution from the sixth prime.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131PrincipalIntegral1208
open MeasureTheory Set

/-- P0069 page 42. The exponential of the logarithmic product integrates
over an exponent interval to the original relative window width divided by log x. -/
theorem integral_window_exp {L δ h : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ t in Set.Ioc (h + Real.log (1 - δ) / L) h, Real.exp (L * (t - h)) = δ / L := by
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  have huv : h + Real.log (1 - δ) / L ≤ h :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h1.le (by linarith)) hL.le)
  rw [← intervalIntegral.integral_of_le huv]
  have hder (t : ℝ) : HasDerivAt (fun s => Real.exp (L * (s - h)) / L) (Real.exp (L * (t - h))) t := by
    have h := (((hasDerivAt_id t).sub_const h).const_mul L).exp.div_const L
    simpa [hL.ne', mul_div_cancel_right₀] using h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := h + Real.log (1 - δ) / L) (b := h)
    (f := fun t => Real.exp (L * (t - h)) / L)
    (f' := fun t => Real.exp (L * (t - h))) (fun t _ => hder t)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (L * (t - h)))).intervalIntegrable _ _)
  rw [hi]
  rw [sub_self, mul_zero, Real.exp_zero,
    show L * (h + Real.log (1 - δ) / L - h) = Real.log (1 - δ) by field_simp; ring,
    Real.exp_log h1]
  ring

/-- P0069 page 42. In the continuous sixth-prime window, replacing the last
exponent in the denominator by its right endpoint has a uniform small error.
Removing the part below the fifth exponent adds an error only in the boundary strip. -/
theorem sixth_integral_error {L δ h b P : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hP : (1 / 10 : ℝ) ^ (5 : ℕ) ≤ P)
    (htop : 1 / 10 ≤ h + Real.log (1 - δ) / L) :
    let η := -Real.log (1 - δ) / L
    |(∫ t in Set.Ioc (h - η) h ∩ Set.Ici b, Real.exp (L * (t - h)) / (P * t)) -
        δ / L / (P * h)| ≤
      10 ^ (7 : ℕ) * η * (δ / L) +
        if h - η < b then 10 ^ (6 : ℕ) * (δ / L) else 0 := by
  classical
  dsimp only
  let η := -Real.log (1 - δ) / L
  let I := Set.Ioc (h - η) h
  let J := I ∩ Set.Ici b
  let f (t : ℝ) := Real.exp (L * (t - h)) / (P * t)
  let g (t : ℝ) := Real.exp (L * (t - h))
  have hleft : h - η = h + Real.log (1 - δ) / L := by dsimp [η]; ring
  have hη : 0 ≤ η := by
    have := Real.log_nonpos (show 0 ≤ 1 - δ by linarith) (by linarith : 1 - δ ≤ 1)
    exact div_nonneg (neg_nonneg.mpr this) hL.le
  have hleft' : 1 / 10 ≤ h - η := hleft ▸ htop
  have hh : 1 / 10 ≤ h := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hg : (∫ t in I, g t) = δ / L := by
    simpa only [I, g, hleft] using integral_window_exp (h := h) hL hδ hδ1
  have hsubset : I ⊆ Set.Icc (h - η) h := Set.Ioc_subset_Icc_self
  have hfi : IntegrableOn f I := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set hsubset
    apply (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (L * (t - h))) _).div
      (by fun_prop)
    intro t ht
    exact mul_ne_zero hP0.ne' (lt_of_lt_of_le (by norm_num) (hleft'.trans ht.1)).ne'
  have hgi : IntegrableOn g I :=
    ((by fun_prop : Continuous g).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsubset
  have hf0 (t : ℝ) (ht : t ∈ I) : 0 ≤ f t := by
    exact div_nonneg (Real.exp_pos _).le (mul_nonneg hP0.le (by linarith [ht.1]))
  have hg0 (t : ℝ) : 0 ≤ g t := (Real.exp_pos _).le
  have htp (t : ℝ) (ht : t ∈ I) : 0 < t := by linarith [ht.1]
  have hden (t : ℝ) (ht : t ∈ I) : (1 / 10 : ℝ) ^ (6 : ℕ) ≤ P * t := by
    have ht' : 1 / 10 ≤ t := hleft'.trans ht.1.le
    calc
      _ = (1 / 10 : ℝ) ^ (5 : ℕ) * (1 / 10) := by ring
      _ ≤ P * t := mul_le_mul hP ht' (by norm_num) hP0.le
  have hdenh (t : ℝ) (ht : t ∈ I) : (1 / 10 : ℝ) ^ (7 : ℕ) ≤ P * t * h := by
    calc
      _ = (1 / 10 : ℝ) ^ (6 : ℕ) * (1 / 10) := by ring
      _ ≤ P * t * h := mul_le_mul (hden t ht) hh (by norm_num) (by positivity [htp t ht])
  have hf_ub : (∫ t in I, f t) ≤ 10 ^ (6 : ℕ) * (δ / L) := by
    rw [← hg, ← integral_const_mul]
    refine integral_mono_ae hfi (hgi.const_mul _) ?_
    filter_upwards [ae_restrict_mem (by exact measurableSet_Ioc : MeasurableSet I)] with t ht
    change g t / (P * t) ≤ 10 ^ (6 : ℕ) * g t
    rw [div_le_iff₀ (mul_pos hP0 (htp t ht))]
    have hb : 1 ≤ 10 ^ (6 : ℕ) * (P * t) := by linarith [hden t ht]
    simpa only [one_mul, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hb (hg0 t)
  have hcut : |(∫ t in J, f t) - ∫ t in I, f t| ≤
      if h - η < b then 10 ^ (6 : ℕ) * (δ / L) else 0 := by
    by_cases hb : h - η < b
    · rw [ite_eq_left hb]
      have hji : (∫ t in J, f t) ≤ ∫ t in I, f t :=
        setIntegral_mono_set hfi ((ae_restrict_mem measurableSet_Ioc).mono hf0)
          (Filter.Eventually.of_forall (fun _ ht => ht.1))
      have hj0 : 0 ≤ ∫ t in J, f t := setIntegral_nonneg
        (measurableSet_Ioc.inter measurableSet_Ici) (fun t ht => hf0 t ht.1)
      rw [abs_of_nonpos (sub_nonpos.mpr hji)]
      linarith
    · rw [ite_eq_right hb, show J = I by
        exact inter_eq_left.mpr fun t ht => (le_of_not_gt hb).trans ht.1.le]
      simp
  have hmodel : (∫ t in I, g t / (P * h)) = δ / L / (P * h) := by
    simp only [div_eq_mul_inv, integral_mul_const, hg]
  have happ : |(∫ t in I, f t) - δ / L / (P * h)| ≤ 10 ^ (7 : ℕ) * η * (δ / L) := by
    rw [← hmodel, ← integral_sub hfi (hgi.div_const _), ← Real.norm_eq_abs, ← hg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.const_mul _) ?_
    filter_upwards [ae_restrict_mem (by exact measurableSet_Ioc : MeasurableSet I)] with t ht
    have ht0 := htp t ht
    have hh0 : 0 < h := by linarith
    change ‖g t / (P * t) - g t / (P * h)‖ ≤ 10 ^ (7 : ℕ) * η * g t
    rw [show g t / (P * t) - g t / (P * h) = (h - t) / (P * t * h) * g t by field_simp,
      Real.norm_eq_abs, abs_of_nonneg (by positivity [sub_nonneg.mpr ht.2])]
    apply mul_le_mul_of_nonneg_right _ (hg0 t)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 10 ^ (7 : ℕ) * (P * t * h) := by linarith [hdenh t ht]
    have h2 : η ≤ 10 ^ (7 : ℕ) * η * (P * t * h) := by
      simpa only [mul_left_comm, mul_assoc, mul_one] using mul_le_mul_of_nonneg_left h1 hη
    linarith only [h2, ht.1]
  change |(∫ t in J, f t) - δ / L / (P * h)| ≤ _
  calc
    _ ≤ |(∫ t in J, f t) - ∫ t in I, f t| + |(∫ t in I, f t) - δ / L / (P * h)| := by
      exact abs_sub_le _ _ _
    _ ≤ _ := by linarith only [hcut, happ]

open scoped ENNReal
set_option quotPrecheck false

local notation "boundaryStrip(" D "," eta ")" => {a : Fin 5 → ℝ |
  D a ∧ a 4 ≤ 1 - ∑ i, a i ∧ 1 - (∑ i, a i) - eta < a 4}

/-- P0069 page 42. The real volume of the strip where the two last coordinates
are within eta of each other is at most half eta. -/
theorem boundaryStrip_volume_le (D : (Fin 5 → ℝ) → Prop)
    (hD : MeasurableSet {a | D a}) (hbox : ∀ a, D a → ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0 ≤ η) :
    (volume : Measure (Fin 5 → ℝ)).real (boundaryStrip(D, η)) ≤ η / 2 := by
  let S := boundaryStrip(D, η)
  have hS : MeasurableSet S := by
    change MeasurableSet ({a | D a} ∩ ({a : Fin 5 → ℝ | a 4 ≤ 1 - ∑ i, a i} ∩
      {a | 1 - (∑ i, a i) - η < a 4}))
    exact hD.inter ((isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)
  let Q := Set.univ.pi (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQv : volume Q = 1 := by
    change volume (Set.univ.pi (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)) = 1
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  let i := Fin.last 4
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) i
  let T := E.symm ⁻¹' S
  let σ : Measure (Fin 4 → ℝ) := volume
  have hT : MeasurableSet T := hS.preimage E.symm.measurable
  have hV : (volume : Measure (Fin 5 → ℝ)) S = ((volume : Measure ℝ).prod σ) T := by
    exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) i).symm.measure_preimage hS.nullMeasurableSet).symm
  have hfiber (y : Fin 4 → ℝ) :
      (volume : Measure ℝ) ((fun t => (t, y)) ⁻¹' T) ≤
        Q.indicator (fun _ => ENNReal.ofReal (η / 2)) y := by
    let A := (fun t : ℝ => (t, y)) ⁻¹' T
    have hm (t : ℝ) (ht : t ∈ A) :
        D (i.insertNth t y) ∧ t ≤ 1 - (t + ∑ j, y j) ∧ 1 - (t + ∑ j, y j) - η < t := by
      have h : i.insertNth t y ∈ S := ht
      simpa only [S, i, Set.mem_ofPred_eq, Fin.sum_univ_succAbove _ (Fin.last 4),
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        show (4 : Fin 5) = Fin.last 4 by rfl] using h
    by_cases hy : y ∈ Q
    · rw [Set.indicator_of_mem hy]
      change (volume : Measure ℝ) A ≤ _
      have hsub : A ⊆ Set.Ioc ((1 - η - ∑ j, y j) / 2) ((1 - ∑ j, y j) / 2) := by
        intro t ht
        have hh := hm t ht
        exact ⟨by linarith only [hh.2.2], by linarith only [hh.2.1]⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Real.volume_Ioc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hy]
      have he : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht => hy <|
        Set.mem_univ_pi.mpr fun j => by
          simpa only [Fin.insertNth_apply_succAbove] using hbox _ (hm t ht).1 (i.succAbove j)
      rw [show ((fun t => (t, y)) ⁻¹' T) = A by rfl, he, measure_empty]
  have hh : (volume : Measure (Fin 5 → ℝ)) S ≤ ENNReal.ofReal (η / 2) := by
    rw [hV, Measure.prod_apply_symm hT]
    calc
      _ ≤ ∫⁻ y, Q.indicator (fun _ => ENNReal.ofReal (η / 2)) y ∂σ := lintegral_mono hfiber
      _ = _ := by
        rw [lintegral_indicator hQ, lintegral_const, Measure.restrict_apply_univ]
        change ENNReal.ofReal (η / 2) * volume Q = _
        rw [hQv, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

open T131PrincipalKernel1208

local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

local notation "c5Weight" => (fun a : Fin 5 → ℝ =>
  1 / ((∏ i, a i) * (1 - ∑ i, a i)))

private theorem region42_weight_nonneg {a : Fin 5 → ℝ} (ha : a ∈ Region42) :
    0 ≤ c5Weight a := by
  obtain ⟨hcoord, hlast⟩ := region42_bounds ha
  exact div_nonneg (by norm_num) (mul_nonneg
    (Finset.prod_nonneg fun j _ => by linarith [(hcoord j).1]) (by linarith))

/-- P0069 page 42. The displayed weight is integrable on the full region. -/
theorem region42_weight_integrable : IntegrableOn c5Weight Region42 := by
  have hvol : (volume : Measure (Fin 5 → ℝ)) Region42 ≠ ∞ := by
    have hsub : Region42 ⊆ Set.Icc (fun _ : Fin 5 => (0 : ℝ)) (fun _ => 1) := by
      intro a ha
      have hb := (region42_bounds ha).1
      exact ⟨fun i => by linarith [(hb i).1], fun i => by linarith [(hb i).2]⟩
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [Real.volume_Icc_pi]
    simp
  have hmeas : MeasurableSet Region42 := by measurability
  have hw : Measurable c5Weight := by fun_prop
  refine (integrableOn_const (C := (10 ^ 6 : ℝ)) hvol).mono'
    hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hmeas] with a ha
  have ⟨hcoord, hlast⟩ := region42_bounds ha
  have hprod : (1 / 10 : ℝ) ^ (5 : ℕ) ≤ ∏ i, a i := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 5 => (1 / 10 : ℝ))
        (fun _ _ => by norm_num) fun j _ => (hcoord j).1.le
  have hden : (1 / 10 : ℝ) ^ (6 : ℕ) ≤ (∏ i, a i) * (1 - ∑ i, a i) := by
    calc
      _ = (1 / 10 : ℝ) ^ (5 : ℕ) * (1 / 10) := by ring
      _ ≤ _ := mul_le_mul hprod (by linarith) (by norm_num) (hprod.trans' (by norm_num))
  rw [Real.norm_eq_abs, abs_of_nonneg (region42_weight_nonneg ha)]
  change (1 : ℝ) / _ ≤ _
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  linarith

/-- P0069 page 42. The integral over any measurable subregion is
nonnegative and at most the displayed integral over the full region. -/
theorem region42_integral_bounds (D : (Fin 5 → ℝ) → Prop) (hDms : MeasurableSet {a | D a})
    (hD : ∀ a, D a → a ∈ Region42) :
    0 ≤ (∫ a in {a | D a}, c5Weight a) ∧
      (∫ a in {a | D a}, c5Weight a) ≤ ∫ a in Region42, c5Weight a := by
  have hR : MeasurableSet Region42 := by measurability
  refine ⟨setIntegral_nonneg hDms (fun a ha => region42_weight_nonneg (hD a ha)), ?_⟩
  exact setIntegral_mono_set region42_weight_integrable
    ((ae_restrict_mem hR).mono fun _ ha => region42_weight_nonneg ha)
    (Filter.Eventually.of_forall hD)

private theorem region42_integral_section (D : (Fin 5 → ℝ) → Prop)
    {L η : ℝ} (hη : η ≤ 1 / 15) (a : Fin 5 → ℝ) (ha : D a)
    (haR : a ∈ Region42) :
    (∫ t, windowKernel D L η ((Fin.last 5).insertNth t a)) =
      ∫ t in Set.Ioc (1 - (∑ i, a i) - η) (1 - ∑ i, a i) ∩ Set.Ici (a 4),
        Real.exp (L * (t - (1 - ∑ i, a i))) / ((∏ i, a i) * t) := by
  let i := Fin.last 5
  let h := 1 - ∑ j, a j
  let J := Set.Ioc (h - η) h ∩ Set.Ici (a 4)
  have hJ : MeasurableSet J := measurableSet_Ioc.inter measurableSet_Ici
  obtain ⟨hB, hR⟩ := region42_bounds haR
  have hh : h < 0.18 := haR.2.2.2.2.2.1
  change (∫ t, windowKernel D L η (i.insertNth t a)) = ∫ t in J, _
  rw [← integral_indicator hJ]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  let z : Fin 6 → ℝ := i.insertNth t a
  have hlast : z 5 = t := Fin.insertNth_apply_same ..
  have hcast (j : Fin 5) : z j.castSucc = a j := by
    simpa only [i, Fin.succAbove_last] using Fin.insertNth_apply_succAbove (α := fun _ : Fin 6 => ℝ) i t a j
  have h4 : z 4 = a 4 := hcast 4
  have hsum : (∑ j, z j) = t + ∑ j, a j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hp : (∏ j, z j) = (∏ j, a j) * t := by
    rw [Fin.prod_univ_succAbove _ i]
    simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_comm]
  have hsupp : ((∀ j, z j ∈ Set.Icc (1 / 10 : ℝ) 1) ∧
        D (fun j : Fin 5 => z j.castSucc) ∧ z 4 ≤ z 5 ∧
        1 - η < ∑ j, z j ∧ ∑ j, z j ≤ 1) ↔ t ∈ J := by
    rw [h4, hlast, hsum]
    constructor
    · rintro ⟨_, _, hcut, hlo, hhi⟩
      exact ⟨⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩, hcut⟩
    · intro ht
      have hb (j : Fin 6) : z j ∈ Set.Icc (1 / 10 : ℝ) 1 := by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · rw [hcast]
          exact ⟨(hB j).1.le, by linarith [(hB j).2]⟩
        · change z 5 ∈ Set.Icc (1 / 10 : ℝ) 1
          rw [hlast]
          exact ⟨by linarith only [hR, hη, ht.1.1], ht.1.2.trans (by linarith)⟩
      refine ⟨hb, ?_, ht.2, ?_, ?_⟩
      · simpa only [hcast] using ha
      · have := ht.1.1
        dsimp [h] at this
        linarith
      · have := ht.1.2
        dsimp [h] at this
        linarith
  have hS : z ∈ {z : Fin 6 → ℝ |
      (∀ j, z j ∈ Set.Icc (1 / 10 : ℝ) 1) ∧ D (fun j : Fin 5 => z j.castSucc) ∧
      z 4 ≤ z 5 ∧ 1 - η < ∑ j, z j ∧ ∑ j, z j ≤ 1} ↔ t ∈ J := hsupp
  change windowKernel D L η z = J.indicator _ t
  by_cases ht : t ∈ J
  · rw [windowKernel, Set.indicator_of_mem (hS.mpr ht), Set.indicator_of_mem ht, hsum, hp]
    congr 2
    ring
  · rw [windowKernel, Set.indicator_of_notMem (fun hh => ht (hS.mp hh)), Set.indicator_of_notMem ht]

/-- P0069 page 42. The continuous six-coordinate window integral is its relative
width over the logarithmic scale times the displayed five-coordinate density,
up to the stated bound for variation of the last denominator and the ordering strip. -/
theorem windowKernel_integral_error (D : (Fin 5 → ℝ) → Prop) (hDms : MeasurableSet {a | D a})
    (hD : ∀ a, D a → a ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ z, D z ↔ ∀ l, ∑ i, a l i * z i ≤ b l)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (ht : -Real.log (1 - δ) / L ≤ 1 / 15) :
    let η := -Real.log (1 - δ) / L
    |(∫ z, windowKernel D L η z) -
      (δ / L) * ∫ a in {a | D a}, c5Weight a| ≤
        (11 * 10 ^ (6 : ℕ)) * η * (δ / L) := by
  classical
  let η := -Real.log (1 - δ) / L
  let W := {a | D a}
  let S := boundaryStrip(D, η)
  let B := Set.univ.pi (fun _ : Fin 6 => Set.Icc (1 / 10 : ℝ) 1)
  let f := windowKernel D L η
  let i := Fin.last 5
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  let U (a : Fin 5 → ℝ) := ∫ t, f (i.insertNth t a)
  let V (a : Fin 5 → ℝ) := W.indicator (fun a => (δ / L) * c5Weight a) a
  let M : ℝ := 10 ^ (7 : ℕ) * η * (δ / L)
  let N : ℝ := 10 ^ (6 : ℕ) * (δ / L)
  have hη : 0 ≤ η := by
    have := Real.log_nonpos (show 0 ≤ 1 - δ by linarith) (by linarith : 1 - δ ≤ 1)
    exact div_nonneg (neg_nonneg.mpr this) hL.le
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hBms : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBv : volume B ≠ ∞ := by
    change volume (Set.univ.pi (fun _ : Fin 6 => Set.Icc (1 / 10 : ℝ) 1)) ≠ ∞
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hBzero (z : Fin 6 → ℝ) (hz : z ∉ B) : f z = 0 := by
    change windowKernel D L η z = 0
    unfold windowKernel
    refine Set.indicator_of_notMem (fun hz' => hz (Set.mem_univ_pi.mpr hz'.1)) _
  have hf : Integrable f := by
    have hfB : IntegrableOn f B := (integrableOn_const (C := (10 ^ 6 : ℝ)) hBv).mono'
      (measurable_windowKernel D L η hpoly).aestronglyMeasurable
      (ae_of_all _ fun z => by
        have hz := windowKernel_bounds D hL.le η z
        rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
        exact hz.2)
    refine ((integrable_indicator_iff hBms).mpr hfB).congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hBzero z hz]
  have hRV : IntegrableOn c5Weight W :=
    region42_weight_integrable.mono_set (fun a ha => hD a ha)
  have hV : Integrable V := (integrable_indicator_iff hDms).mpr (hRV.const_mul (δ / L))
  have hVeq : (∫ a, V a) = (δ / L) * ∫ a in W, c5Weight a := by
    change (∫ a, W.indicator (fun a => (δ / L) * c5Weight a) a) = _
    rw [integral_indicator hDms, integral_const_mul]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i).symm
  have hprod : Integrable (fun p => f (E.symm p)) ((volume : Measure ℝ).prod volume) :=
    hmp.integrable_comp_of_integrable hf
  have hU : Integrable U := hprod.integral_prod_right
  have hUeq : (∫ z, f z) = ∫ a, U a :=
    (hmp.integral_comp' f).symm.trans (integral_prod_symm _ hprod)
  have hzero (a : Fin 5 → ℝ) (ha : a ∉ W) : U a - V a = 0 := by
    have hz (t : ℝ) : f (i.insertNth t a) = 0 := by
      change windowKernel D L η (i.insertNth t a) = 0
      unfold windowKernel
      apply Set.indicator_of_notMem
      intro hb
      apply ha
      have hh (j : Fin 5) : (Fin.insertNth (α := fun _ : Fin 6 => ℝ) i t a) j.castSucc = a j := by
        simpa only [i, Fin.succAbove_last] using Fin.insertNth_apply_succAbove (α := fun _ : Fin 6 => ℝ) i t a j
      change D a
      simpa only [hh] using hb.2.1
    have hUz : U a = 0 := by
      simp only [U, hz, integral_zero]
    rw [hUz, show V a = 0 from indicator_of_notMem ha _, sub_zero]
  have hbound (a : Fin 5 → ℝ) (ha : a ∈ W) :
      ‖U a - V a‖ ≤ M + S.indicator (fun _ => N) a := by
    have haR := hD a ha
    have hB := (region42_bounds haR).1
    have hres := (region42_bounds haR).2
    have hP : (1 / 10 : ℝ) ^ (5 : ℕ) ≤ ∏ j, a j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 5 => (1 / 10 : ℝ))
          (fun _ _ => by norm_num) fun j _ => (hB j).1.le
    have ht' : 1 / 10 ≤ 1 - (∑ j, a j) + Real.log (1 - δ) / L := by
      have : 1 / 10 ≤ 1 - (∑ j, a j) - η := by linarith only [hres, ht]
      convert this using 1
      dsimp [η]
      ring
    have hsec := sixth_integral_error (h := 1 - ∑ j, a j) (b := a 4) hL hδ hδ1 hP ht'
    have hseq : U a =
        ∫ t in Set.Ioc (1 - (∑ j, a j) - η) (1 - ∑ j, a j) ∩ Set.Ici (a 4),
          Real.exp (L * (t - (1 - ∑ j, a j))) / ((∏ j, a j) * t) :=
      region42_integral_section D ht a ha haR
    have hVval : V a = δ / L / ((∏ j, a j) * (1 - ∑ j, a j)) := by
      change W.indicator (fun a => (δ / L) * c5Weight a) a = _
      rw [Set.indicator_of_mem ha]
      ring
    rw [Real.norm_eq_abs, hseq, hVval]
    have hcut : a ∈ S ↔ 1 - (∑ j, a j) - η < a 4 := by
      exact ⟨fun h => h.2.2, fun h => ⟨ha, haR.2.2.2.2.1, h⟩⟩
    simpa only [M, N, η, Set.indicator, hcut] using hsec
  have hWbox (a : Fin 5 → ℝ) (ha : D a) (j : Fin 5) : a j ∈ Set.Icc (0 : ℝ) 1 := by
    have hj := (region42_bounds (hD a ha)).1 j
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hWv : volume W ≤ 1 := by
    refine (measure_mono (show W ⊆ Set.Icc (fun _ : Fin 5 => (0 : ℝ)) (fun _ => 1) from
      fun a ha => ⟨fun j => (hWbox a ha j).1, fun j => (hWbox a ha j).2⟩)).trans_eq ?_
    rw [Real.volume_Icc_pi]
    simp
  have hWfin : volume W ≠ ∞ :=
    ((lt_of_le_of_lt hWv (by simp : (1 : ℝ≥0∞) < ∞))).ne
  have hSv := boundaryStrip_volume_le D hDms hWbox hη
  have hSms : MeasurableSet S := by
    change MeasurableSet (W ∩ ({a : Fin 5 → ℝ | a 4 ≤ 1 - ∑ i, a i} ∩
      {a | 1 - (∑ i, a i) - η < a 4}))
    exact hDms.inter ((isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)
  have hSW : S ⊆ W := fun _ h => h.1
  have hSfin : volume S ≠ ∞ := ((measure_mono hSW).trans_lt hWfin.lt_top).ne
  have hNi : Integrable (S.indicator (fun _ => N)) :=
    (integrable_indicator_iff hSms).mpr (integrableOn_const hSfin)
  have hMi : IntegrableOn (fun _ : Fin 5 → ℝ => M) W := integrableOn_const hWfin
  have hmaj :
      |∫ a in W, U a - V a| ≤ ∫ a in W, M + S.indicator (fun _ => N) a := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hMi.add hNi.integrableOn) ?_
    filter_upwards [ae_restrict_mem hDms] with a ha
    exact hbound a ha
  have hNval : (∫ a in W, S.indicator (fun _ => N) a) = N * volume.real S := by
    rw [setIntegral_indicator hSms, Set.inter_eq_right.mpr hSW, setIntegral_const,
      smul_eq_mul, mul_comm]
  have hWreal : (volume : Measure (Fin 5 → ℝ)).real W ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hWv
  change |(∫ z, f z) - (δ / L) * ∫ a in W, c5Weight a| ≤ _
  rw [hUeq, ← hVeq, ← integral_sub hU hV, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine hmaj.trans ?_
  rw [integral_add hMi hNi.integrableOn, hNval, setIntegral_const, smul_eq_mul]
  calc
    _ ≤ 1 * M + N * (η / 2) := add_le_add (mul_le_mul_of_nonneg_right hWreal hM)
      (mul_le_mul_of_nonneg_left hSv hN)
    _ ≤ _ := by
      dsimp only [M, N]
      nlinarith only [mul_nonneg hη (div_nonneg hδ hL.le)]


end LeanLab.BHP1997.T131PrincipalIntegral1208
