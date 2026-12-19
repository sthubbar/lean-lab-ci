import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
import LeanLab.BHP1997.T131PrimeLogMass1208

/-!
P0069 page 42. The six prime window in logarithmic coordinates.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131PrincipalKernel1208
open Set MeasureTheory

set_option quotPrecheck false

noncomputable abbrev Region42 : Set (Fin 5 → ℝ) := {α : Fin 5 → ℝ |
  α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

private abbrev t131Win (D : (Fin 5 → ℝ) → Prop) (η : ℝ) : Set (Fin 6 → ℝ) := {z : Fin 6 → ℝ |
  (∀ i, z i ∈ Set.Icc (1 / 10 : ℝ) 1) ∧ D (fun j : Fin 5 => z j.castSucc) ∧
  z 4 ≤ z 5 ∧ 1 - η < ∑ i, z i ∧ ∑ i, z i ≤ 1}

/-- P0069 page 42. The exponential kernel for converting six logarithmic prime
weights to the unweighted count divided by x. -/
noncomputable def windowKernel (D : (Fin 5 → ℝ) → Prop) (L η : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  (t131Win D η).indicator (fun z => Real.exp (L * ((∑ i, z i) - 1)) / ∏ i, z i) z

/-- P0069 page 42. The logarithmic exponent window is measurable
when the first five exponents satisfy finitely many linear inequalities. -/
theorem measurable_windowKernel (D : (Fin 5 → ℝ) → Prop) (L η : ℝ)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ z, D z ↔ ∀ l, ∑ i, a l i * z i ≤ b l) :
    Measurable (windowKernel D L η) := by
  obtain ⟨m, a, b, hp⟩ := hpoly
  have hD : MeasurableSet {z : Fin 6 → ℝ | D (fun j : Fin 5 => z j.castSucc)} := by
    have he : {z : Fin 6 → ℝ | D (fun j : Fin 5 => z j.castSucc)} =
        ⋂ l, {z : Fin 6 → ℝ | ∑ i, a l i * z i.castSucc ≤ b l} := by
      ext z
      simp [hp]
    rw [he]
    exact MeasurableSet.iInter fun l => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hw : MeasurableSet (t131Win D η) := by
    have he : (t131Win D η) =
        (⋂ i : Fin 6, {z : Fin 6 → ℝ | z i ∈ Set.Icc (1 / 10 : ℝ) 1}) ∩
        {z : Fin 6 → ℝ | D (fun j : Fin 5 => z j.castSucc)} ∩
        {z : Fin 6 → ℝ | z 4 ≤ z 5} ∩ {z : Fin 6 → ℝ | 1 - η < ∑ i, z i} ∩
        {z : Fin 6 → ℝ | ∑ i, z i ≤ 1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [he]
    exact ((((MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (measurable_pi_apply i)).inter hD).inter
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet).inter
        (isOpen_lt continuous_const (by fun_prop)).measurableSet).inter
        (isClosed_le (by fun_prop) continuous_const).measurableSet
  exact (show Measurable (fun z : Fin 6 → ℝ =>
    Real.exp (L * ((∑ i, z i) - 1)) / ∏ i, z i) from by fun_prop).indicator hw

/-- P0069 page 42. The normalized kernel is nonnegative and is at most ten
to the sixth power on its support. -/
theorem windowKernel_bounds (D : (Fin 5 → ℝ) → Prop) {L : ℝ} (hL : 0 ≤ L)
    (η : ℝ) (z : Fin 6 → ℝ) :
    0 ≤ windowKernel D L η z ∧ windowKernel D L η z ≤ 10 ^ (6 : ℕ) := by
  by_cases hz : z ∈ t131Win D η
  · rw [windowKernel, Set.indicator_of_mem hz]
    have hP : 0 < ∏ i, z i :=
      Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hz.1 i).1
    refine ⟨div_nonneg (Real.exp_pos _).le hP.le, (div_le_iff₀ hP).mpr ?_⟩
    have hprod : (∏ _i : Fin 6, (1 / 10 : ℝ)) ≤ ∏ i, z i :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => (hz.1 i).1)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    have hExp : Real.exp (L * ((∑ i, z i) - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr hz.2.2.2.2))
    exact hExp.trans (by linarith)
  · rw [windowKernel, Set.indicator_of_notMem hz]
    norm_num

/-- P0069 page 42. The first five exponents lie strictly between one tenth
and 0.18. The remaining exponent is at least one sixth. -/
theorem region42_bounds {a : Fin 5 → ℝ} (ha : a ∈ Region42) :
    (∀ i, 1 / 10 < a i ∧ a i < 0.18) ∧ (1 / 6 ≤ 1 - ∑ i, a i) := by
  obtain ⟨h01, h12, h23, h34, h45, hsum, hlo, _⟩ := ha
  have h4 : a 4 < 0.18 := h45.trans_lt hsum
  have h2 : a 2 < 0.18 := (h23.trans h34).trans_lt h4
  have h0 : 1 / 10 < a 0 := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> dsimp <;> constructor <;> linarith
  · rw [Fin.sum_univ_five] at h45 ⊢
    linarith

private theorem convex_win (D : (Fin 5 → ℝ) → Prop) (η : ℝ)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ z, D z ↔ ∀ l, ∑ i, a l i * z i ≤ b l) :
    Convex ℝ (t131Win D η) := by
  obtain ⟨m, a, b, hp⟩ := hpoly
  intro u hu v hv r s hr hs hrs
  obtain ⟨huB, huD, huO, hul, huh⟩ := hu
  obtain ⟨hvB, hvD, hvO, hvl, hvh⟩ := hv
  refine ⟨fun i => ⟨?_, ?_⟩, (hp _).mpr fun l => ?_, ?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) ≤ r * u i + s * v i
    linarith only [mul_le_mul_of_nonneg_left (huB i).1 hr,
      mul_le_mul_of_nonneg_left (hvB i).1 hs, hrs]
  · change r * u i + s * v i ≤ 1
    linarith only [mul_le_mul_of_nonneg_left (huB i).2 hr,
      mul_le_mul_of_nonneg_left (hvB i).2 hs, hrs]
  · have hlin : (∑ j : Fin 5, a l j * ((r • u + s • v) j.castSucc)) =
        r * (∑ j : Fin 5, a l j * u j.castSucc) + s * (∑ j : Fin 5, a l j * v j.castSucc) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        change a l j * (r * u j.castSucc + s * v j.castSucc) = _
        ring
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left ((hp _).mp huD l) hr
    have h2 := mul_le_mul_of_nonneg_left ((hp _).mp hvD l) hs
    linarith only [h1, h2, congrArg (fun x => x * b l) hrs]
  · change r * u 4 + s * v 4 ≤ r * u 5 + s * v 5
    exact add_le_add (mul_le_mul_of_nonneg_left huO hr) (mul_le_mul_of_nonneg_left hvO hs)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases h : 0 < r
    · linarith only [mul_lt_mul_of_pos_left hul h, mul_le_mul_of_nonneg_left hvl.le hs,
        congrArg (fun x => x * (1 - η)) hrs]
    · have hs' : 0 < s := by linarith
      linarith only [mul_le_mul_of_nonneg_left hul.le hr, mul_lt_mul_of_pos_left hvl hs',
        congrArg (fun x => x * (1 - η)) hrs]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left huh hr, mul_le_mul_of_nonneg_left hvh hs, hrs]

private theorem kernel_mono_section {L : ℝ} (hL : 10 ≤ L) (i : Fin 6) (y : Fin 5 → ℝ)
    {u v : ℝ} (hu : 1 / 10 ≤ u) (huv : u ≤ v) (hy : ∀ j, 0 < y j) :
    Real.exp (L * ((∑ j, (i.insertNth u y) j) - 1)) / (∏ j, (i.insertNth u y) j) ≤
    Real.exp (L * ((∑ j, (i.insertNth v y) j) - 1)) / (∏ j, (i.insertNth v y) j) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  have hp : 0 < ∏ j, y j := Finset.prod_pos (fun j _ => hy j)
  have hl : 1 ≤ u * L := by nlinarith only [mul_nonneg (by linarith : 0 ≤ u - 1 / 10) (by linarith : 0 ≤ L), hL]
  have hb : v ≤ u * Real.exp (L * (v - u)) := by
    calc
      v ≤ u * (1 + L * (v - u)) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr huv)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (L * (v - u))) hu0.le
  simp_rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  have hE : Real.exp (L * (v + (∑ j, y j) - 1)) =
      Real.exp (L * (u + (∑ j, y j) - 1)) * Real.exp (L * (v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE, div_le_div_iff₀ (mul_pos hu0 hp) (mul_pos hv0 hp)]
  calc
    _ = (v * Real.exp (L * (u + (∑ j, y j) - 1))) * ∏ j, y j := by ring
    _ ≤ (u * Real.exp (L * (v - u)) * Real.exp (L * (u + (∑ j, y j) - 1))) *
        ∏ j, y j := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hp.le
    _ = _ := by ring

/-- P0069 page 42. A positive superlevel set of a one-coordinate section
of the normalized kernel is order-connected. -/
theorem windowKernel_level_ordConnected (D : (Fin 5 → ℝ) → Prop) {L : ℝ} (hL : 10 ≤ L)
    (η : ℝ) (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ z, D z ↔ ∀ l, ∑ i, a l i * z i ≤ b l)
    (i : Fin 6) (y : Fin 5 → ℝ) {t : ℝ} (ht : 0 < t) :
    {u | t ≤ windowKernel D L η (i.insertNth u y)}.OrdConnected := by
  have hs : {u : ℝ | i.insertNth u y ∈ t131Win D η}.OrdConnected := by
    apply Convex.ordConnected
    intro u hu v hv r s hr hs hrs
    have he : i.insertNth (r • u + s • v) y = r • i.insertNth u y + s • i.insertNth v y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        simp only [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
        linarith only [congrArg (fun x => x * y j) hrs]
    change i.insertNth (r • u + s • v) y ∈ t131Win D η
    rw [he]
    exact convex_win D η hpoly hu hv hr hs hrs
  refine Set.ordConnected_def.mpr ?_
  intro u hu v hv z hz
  have hmem (w : ℝ) (hw : t ≤ windowKernel D L η (i.insertNth w y)) :
      i.insertNth w y ∈ t131Win D η := by
    by_contra h
    rw [windowKernel, Set.indicator_of_notMem h] at hw
    exact ht.not_ge hw
  have hu' := hmem u hu
  have hz' : i.insertNth z y ∈ t131Win D η := hs.out hu' (hmem v hv) hz
  have hlow : 1 / 10 ≤ u := by simpa only [Fin.insertNth_apply_same] using (hu'.1 i).1
  have hy (j : Fin 5) : 0 < y j := by
    have hj := (hu'.1 (i.succAbove j)).1
    rw [Fin.insertNth_apply_succAbove] at hj
    linarith
  change t ≤ windowKernel D L η (i.insertNth u y) at hu
  change t ≤ windowKernel D L η (i.insertNth z y)
  rw [windowKernel, Set.indicator_of_mem hu'] at hu
  rw [windowKernel, Set.indicator_of_mem hz']
  exact hu.trans (kernel_mono_section hL i y hlow hz.1 hy)

/-- P0069 page 42. Under a relative theta bound, the six prime kernel has
close integrals under the logarithmic prime measure and Lebesgue measure. -/
theorem windowKernel_prime_comparison (D : (Fin 5 → ℝ) → Prop) (η : ℝ)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ z, D z ↔ ∀ l, ∑ i, a l i * z i ≤ b l)
    {x e : ℝ} (hx : 1 < x) (hL : 10 ≤ Real.log x) (he : 0 ≤ e) (he' : 3 * e ≤ 1 / 10)
    (hθ : ∀ u ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x, |Chebyshev.theta u - u| ≤ e * u) :
    |(∫ z, windowKernel D (Real.log x) η z
        ∂Measure.pi (fun _ : Fin 6 => T131PrimeLogMass1208.logPrimeMeasure x)) -
      ∫ z, windowKernel D (Real.log x) η z| ≤
      6 * (10 ^ (6 : ℕ) * (3 * e + (x ^ (1 / 10 : ℝ))⁻¹)) := by
  let B := Set.Icc (1 / 10 : ℝ) 1
  let μ := T131PrimeLogMass1208.logPrimeMeasure x
  let ν := (volume : Measure ℝ).restrict B
  let f := windowKernel D (Real.log x) η
  have hL1 : 1 ≤ Real.log x := by linarith
  have hμf : IsFiniteMeasure μ := T131PrimeLogMass1208.logPrimeMeasure_finite x
  have hνf : IsFiniteMeasure ν := ⟨by simp [ν, B, Real.volume_Icc]⟩
  have hμ : μ univ ≤ 1 := T131PrimeLogMass1208.logPrimeMeasure_univ_le_one hx hL1 he he' hθ
  have hν : ν univ ≤ 1 := by
    simp only [ν, B, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hf : Measurable f := measurable_windowKernel D _ η hpoly
  have hb (z : Fin 6 → ℝ) : 0 ≤ f z ∧ f z ≤ 10 ^ (6 : ℕ) :=
    windowKernel_bounds D (by linarith) η z
  have hsec (i : Fin 6) (y : Fin 5 → ℝ) :
      |(∫ t, f (i.insertNth t y) ∂μ) - ∫ t, f (i.insertNth t y) ∂ν| ≤
        (3 * e + (x ^ (1 / 10 : ℝ))⁻¹) * (10 ^ (6 : ℕ)) := by
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
    have hmeas : Measurable (fun t => f (i.insertNth t y)) := by
      change Measurable (fun t => f (E.symm (t, y)))
      exact hf.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
    refine T131PrimeMeasure1208.integral_sub_le_of_level_sets hmeas (by positivity)
      (fun _ => hb _) ?_
    intro t ht
    let S := {u | t ≤ f (i.insertNth u y)}
    have hS : S.OrdConnected := windowKernel_level_ordConnected D hL η hpoly i y ht.1
    have hsB : S ⊆ B := by
      intro u hu
      have hmem : i.insertNth u y ∈ t131Win D η := by
        by_contra hn
        change t ≤ f (i.insertNth u y) at hu
        change t ≤ windowKernel D (Real.log x) η (i.insertNth u y) at hu
        rw [windowKernel, Set.indicator_of_notMem hn] at hu
        exact ht.1.not_ge hu
      simpa only [Fin.insertNth_apply_same] using hmem.1 i
    have hνS : ν.real S = (volume : Measure ℝ).real S := by
      change ((volume : Measure ℝ).restrict B).real S = _
      rw [measureReal_restrict_apply hS.measurableSet, Set.inter_eq_left.mpr hsB]
    change |μ.real S - ν.real S| ≤ _
    rw [hνS]
    exact T131PrimeLogMass1208.logPrimeMeasure_discrepancy hx hL1 he hθ hS hsB
  have h := T131PrimeMeasure1208.integral_pi_sub_le_of_sections (n := 5) hμ hν hf
    (by positivity : 0 ≤ (3 * e + (x ^ (1 / 10 : ℝ))⁻¹) * (10 ^ (6 : ℕ))) hb hsec
  have hvol : (∫ z, f z ∂Measure.pi (fun _ : Fin 6 => ν)) = ∫ z, f z := by
    have heq : Measure.pi (fun _ : Fin 6 => ν) =
        (volume : Measure (Fin 6 → ℝ)).restrict (Set.univ.pi fun _ => B) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [heq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hn : z ∉ t131Win D η := fun hh => hz (Set.mem_univ_pi.mpr hh.1)
    change windowKernel D (Real.log x) η z = 0
    rw [windowKernel, Set.indicator_of_notMem hn]
  rw [hvol] at h
  convert h using 1; push_cast; ring

end LeanLab.BHP1997.T131PrincipalKernel1208
