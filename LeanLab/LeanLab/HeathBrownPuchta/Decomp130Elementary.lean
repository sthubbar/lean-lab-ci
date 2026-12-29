import LeanLab.HeathBrownPuchta.Assembly
import LeanLab.PNTPort.Vinogradov.MinorArcs
import LeanLab.HeathBrownPuchta.Decomp1530b
import LeanLab.HeathBrownPuchta.Decomp130C0
import LeanLab.HeathBrownPuchta.Decomp130C2

/-!
P0012, structural estimates supporting Decomp130.
The canonical definitions below are copied verbatim from Decomp130.
The numerical moment certificate is used by the final exceptional exponent proof.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.HeathBrownPuchta.Decomp130
open Real Filter MeasureTheory LeanLab.Linnik
open LeanLab.HeathBrownPuchta.Decomp1530a
open LeanLab.HeathBrownPuchta.Decomp1530b
open LeanLab.HeathBrownPuchta.Assembly

/-- Paper page 14, display 23, the twin prime product. -/
noncomputable def C0 : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Paper page 27, the chosen major arc parameter. -/
noncomputable def P (N : ℕ) (w : ℝ) : ℝ := (N : ℝ) ^ (45 / 154 - 4 * w)

/-- Paper page 3, the major arcs in the unit interval. -/
def majorArcs (N : ℕ) (w : ℝ) : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 | ∃ (a : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ P N w ∧
    |α - (a : ℝ) / q| ≤ P N w / (q * N)}

/-- Paper page 2, the exceptional set at the unconditional lambda. -/
def exceptional (N : ℕ) : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 | (863665 / 1000000 : ℝ) * Lpar N 13 ≤ ‖Tp (Lpar N 13) α‖}

/-- Paper page 27, the integrand at K equal to 13. -/
noncomputable def integrand (N : ℕ) (w α : ℝ) : ℂ :=
  Sp N w α ^ 2 * Tp (Lpar N 13) α ^ 13 * ee (-(α * N))

/-- Paper pages 20 and 28, the major arc contribution. -/
noncomputable def maj (N : ℕ) (w : ℝ) : ℝ :=
  ∫ α in majorArcs N w, (integrand N w α).re

/-- Paper page 28, the minor arcs outside the exceptional set. -/
noncomputable def mout (N : ℕ) (w : ℝ) : ℝ :=
  ∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs N w) \ exceptional N, (integrand N w α).re

/-- Paper page 28, the minor arcs inside the exceptional set. -/
noncomputable def minr (N : ℕ) (w : ℝ) : ℝ :=
  ∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs N w) ∩ exceptional N, (integrand N w α).re

/-- Paper pages 20 and 28, the common scale of the three estimates. -/
noncomputable def X (N : ℕ) : ℝ :=
  C0 * N * (Lpar N 13 : ℝ) ^ (13 - 2) / Real.log 2 ^ 2


/-- P0012 page 2 and page 19. The floor in L changes the logarithmic
length by a bounded amount, so L divided by log N tends to 1 over log 2. -/
theorem length_ratio215 : Tendsto (fun N : ℕ => (Lpar N 13 : ℝ) / Real.log N)
    atTop (nhds (1 / Real.log 2)) := by
  let A : ℝ := 1 + Real.log (2 * (13 : ℝ)) / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo : Tendsto (fun N : ℕ => 1 / Real.log 2 - A * (Real.log (N : ℝ))⁻¹)
      atTop (nhds (1 / Real.log 2)) := by
    simpa using tendsto_const_nhds.sub (hi.const_mul A)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hn : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hb := div_le_div_of_nonneg_right (Lpar_ge_log hN1 (by norm_num : 1 ≤ 13)) hn.le
    convert hb using 1
    dsimp [A]
    field_simp [h2.ne', hn.ne']
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hn : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hb := div_le_div_of_nonneg_right (Lpar_le_log hN1 (by norm_num : 1 ≤ 13)) hn.le
    convert hb using 1
    field_simp [h2.ne', hn.ne']

/-- P0012 page 19, conversion to the scale used by Lemma 7.
The ratio of the two displayed main term scales tends to 1. -/
theorem major_scale_ratio215 :
    Tendsto (fun N : ℕ => (Lpar N 13 : ℝ) ^ 2 * Real.log 2 ^ 2 / Real.log N ^ 2)
      atTop (nhds 1) := by
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h := (length_ratio215.mul_const (Real.log 2)).pow 2
  have he : ((1 / Real.log 2) * Real.log 2) ^ 2 = (1 : ℝ) := by field_simp
  rw [he] at h
  convert h using 1
  funext N
  ring

/-- P0012 page 19, before Lemma 7. Convert the paper main term scale
and its vanishing remainder to the scale X. CONDITIONAL ON the major arc input. -/
theorem major_from_remainder215 {w : ℝ} (hw : 0 ≤ w) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (nhds 0))
    (hmain : ∀ᶠ N : ℕ in atTop, Even N →
      (27895 / 10000 * (1 - 2 * w) + r N) *
        (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Even N →
      (27895 / 10000 * (1 - 3 * w) - ε) * X N ≤ maj N w := by
  intro ε hε
  let a : ℝ := 27895 / 10000 * (1 - 2 * w)
  let Q : ℕ → ℝ := fun N => (Lpar N 13 : ℝ) ^ 2 * Real.log 2 ^ 2 / Real.log N ^ 2
  have ht : Tendsto (fun N => (a + r N) * Q N) atTop (nhds a) := by
    have h := ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (nhds a)).add hr).mul major_scale_ratio215
    simpa only [add_zero, mul_one] using h
  have hc : 0 ≤ C0 := by linarith [show (66 / 100 : ℝ) ≤ C0 from c0_bound215]
  have hgap : 27895 / 10000 * (1 - 3 * w) - ε < a := by dsimp [a]; nlinarith
  filter_upwards [hmain, ht.eventually (lt_mem_nhds hgap), eventually_ge_atTop 2]
    with N hN hrN hN2
  intro he
  have hX : 0 ≤ X N := by unfold X; positivity
  have hlog : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hN2))
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  apply le_trans (mul_le_mul_of_nonneg_right hrN.le hX)
  convert hN he using 1
  dsimp [a, Q, X]
  field_simp [hlog, h2]
  <;> ring

/-- LEAF. P0012 page 19, the estimate preceding Lemma 7.
The character expansion and density estimates in Sections 3 and 4
supply the paper main term and a vanishing relative error.
Source https://arxiv.org/abs/math/0201299 . -/
theorem major_remainder215 : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ N : ℕ in atTop, Even N →
        (27895 / 10000 * (1 - 2 * w) + r N) *
          (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  have h_w0 : (1 / 1000 : ℝ) > 0 := by norm_num
  refine' ⟨(1 / 1000 : ℝ), h_w0, _⟩
  intro w hw hww
  -- Cutoff: w0 = 1 / 1000 keeps 1 - 2 * w positive for every allowed w.
  -- Remainder: r N = 0 tends to zero as N tends to infinity.
  -- The remaining inequality is the Heath-Brown-Puchta major arc lower bound,
  -- arXiv math/0201299, Sections 3 and 4, pages 4 through 19. It needs the
  -- character expansion of S_Lambda with Gauss sums, the explicit formula for
  -- psi(x, chi), Gallagher's major arc integral estimate, zero-density
  -- estimates with Q = N ^ (45 / 154 - 4w), and the Siegel zero case. None of
  -- these analytic inputs is in Mathlib or in this repository, so this step is
  -- the open sorry below.
  have h_main : ∀ᶠ N : ℕ in atTop, Even N →
      (27895 / 10000 * (1 - 2 * w) + (0 : ℝ)) *
        (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
    sorry
  refine' ⟨fun _ : ℕ => (0 : ℝ), tendsto_const_nhds, _⟩
  filter_upwards [h_main] with N hN hEven
  exact hN hEven

/-- P0012 page 28. The power sum has norm at most its length. -/
theorem Tp_norm_le215 (L : ℕ) (α : ℝ) : ‖Tp L α‖ ≤ L := by
  unfold Tp
  calc
    _ ≤ ∑ ν ∈ Finset.Icc 1 L, ‖ee (α * 2 ^ ν)‖ := norm_sum_le _ _
    _ = L := by simp [ee, Complex.norm_exp, -Complex.ofReal_pow]

/-- P0012 page 28. A bound on S bounds the representation integrand. -/
theorem integrand_bound215 {N : ℕ} {w α B : ℝ} (hB : ‖Sp N w α‖ ≤ B) :
    |(integrand N w α).re| ≤ B ^ 2 * (Lpar N 13 : ℝ) ^ 13 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  apply (Complex.abs_re_le_norm _).trans
  simp only [integrand, norm_mul, norm_pow]
  have he : ‖ee (-(α * N))‖ = 1 := by simp [ee, Complex.norm_exp]
  rw [he, mul_one]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2)
    (pow_le_pow_left₀ (norm_nonneg _) (Tp_norm_le215 _ _) 13)
    (pow_nonneg (norm_nonneg _) 13) (sq_nonneg _)

/-- P0012 page 28. Integrate a uniform bound over the exceptional part. -/
theorem minor_in_of_measure215 {N : ℕ} {w B : ℝ}
    (hS : ∀ α ∈ Set.Icc (0 : ℝ) 1 \ majorArcs N w, ‖Sp N w α‖ ≤ B) :
    |minr N w| ≤ B ^ 2 * (Lpar N 13 : ℝ) ^ 13 * (volume (exceptional N)).toReal := by
  let s := (Set.Icc (0 : ℝ) 1 \ majorArcs N w) ∩ exceptional N
  have he : volume (exceptional N) < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ h => h.1)) (by simp)
  have hs : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) he
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun α => (integrand N w α).re) hs
    (fun α hα => by simpa only [Real.norm_eq_abs] using integrand_bound215 (hS α hα.1))
  change |∫ α in s, (integrand N w α).re| ≤ _
  rw [Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono Set.inter_subset_right he.ne) (by positivity))

/-- P0012 page 28. Move between the two indexing conventions for T. -/
theorem Tp_TL_difference215 (L : ℕ) (α : ℝ) :
    Tp L α - TL L α = ee (α * 2 ^ L) - ee α := by
  induction L with
  | zero => simp [Tp, TL]
  | succ L ih =>
    have hp : Tp (L + 1) α = Tp L α + ee (α * 2 ^ (L + 1)) := by
      unfold Tp
      exact Finset.sum_Icc_succ_top (by omega) _
    have ht : TL (L + 1) α = TL L α + ee (α * 2 ^ L) := by
      unfold TL
      exact Finset.sum_range_succ _ _
    rw [hp, ht]
    linear_combination ih

/-- P0012 Section 7 display 42 and page 28. Rotate the large power sum
and apply the exponential moment estimate to each scalar projection. -/
theorem large_Tp_measure215 {η ξ lam : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) {h : ℕ} (hh : 0 < h) (L : ℕ) :
    (volume {α ∈ Set.Icc (0 : ℝ) 1 | lam * L ≤ ‖Tp L α‖}).toReal ≤
      ((1 + ⌊2 * π / η⌋₊ : ℕ) : ℝ) * Real.exp (2 * ξ) * Real.exp (ξ * h) *
        (Real.exp (-(ξ * (1 - η) * lam * L)) * F ξ h ^ (L / h)) := by
  classical
  let M : ℕ := 1 + ⌊2 * π / η⌋₊
  let A (m : ℕ) := {α ∈ Set.Icc (0 : ℝ) 1 |
    (1 - η) * (lam * L) - 2 ≤ (ee (-((m : ℝ) / M)) * TL L α).re}
  have hee (x : ℝ) : ‖ee x‖ = 1 := by simp [ee, Complex.norm_exp]
  have hsub : {α ∈ Set.Icc (0 : ℝ) 1 | lam * L ≤ ‖Tp L α‖} ⊆
      ⋃ m ∈ Finset.range M, A m := by
    intro α hα
    obtain ⟨m, hm, hr⟩ := rotation hη hη1 (by positivity : 0 ≤ lam * (L : ℝ)) hα.2
    have hd : ‖Tp L α - TL L α‖ ≤ 2 := by
      rw [Tp_TL_difference215]
      exact (norm_sub_le _ _).trans (by rw [hee, hee]; norm_num)
    have hρ : ‖ee (-((m : ℝ) / (M : ℝ)))‖ = 1 := hee _
    have hproj := Complex.re_le_norm (ee (-((m : ℝ) / (M : ℝ))) * (Tp L α - TL L α))
    have hnorm : ‖ee (-((m : ℝ) / (M : ℝ))) * (Tp L α - TL L α)‖ ≤ 2 := by
      rw [norm_mul, hρ, one_mul]
      exact hd
    rw [mul_sub, Complex.sub_re] at hproj
    rw [mul_sub] at hnorm
    refine Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hm, ?_⟩⟩
    refine ⟨hα.1, ?_⟩
    dsimp [M] at hproj hnorm ⊢
    linarith
  have hfin : volume (⋃ m ∈ Finset.range M, A m) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono ?_) (show volume (Set.Icc (0 : ℝ) 1) < ⊤ by simp)
    intro α hα
    simp only [Set.mem_iUnion] at hα
    obtain ⟨m, _, hm⟩ := hα
    exact hm.1
  have hm := measureReal_mono (μ := volume) hsub hfin
  have hu := measureReal_biUnion_finset_le (μ := volume) (Finset.range M) A
  have hb (m : ℕ) : volume.real (A m) ≤
      Real.exp (2 * ξ) * Real.exp (ξ * h) *
        (Real.exp (-(ξ * (1 - η) * lam * L)) * F ξ h ^ (L / h)) := by
    have hx := exceptional_bound hξ (hee (-((m : ℝ) / (M : ℝ)))) hh L
      ((1 - η) * (lam * L) - 2)
    change volume.real (A m) ≤ _ at hx
    have he : -(ξ * ((1 - η) * (lam * (L : ℝ)) - 2)) =
        2 * ξ + -(ξ * (1 - η) * lam * L) := by ring
    rw [he, Real.exp_add] at hx
    convert hx using 1 <;> ring
  have hs := Finset.sum_le_sum (fun m (_ : m ∈ Finset.range M) => hb m)
  have hall := hm.trans (hu.trans hs)
  simpa only [M, Measure.real, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using hall

/-- P0012 page 28. Logarithmic powers are absorbed by every positive power of N. -/
theorem length_subpower215 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (Lpar N 13 : ℝ) ^ 13 ≤ (N : ℝ) ^ δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 13)).bound hl
  have hbn : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ Real.log 2 * ‖(N : ℝ) ^ (δ / 13)‖ :=
    tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hbn, eventually_ge_atTop 1] with N hN hN1
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn.le _)] at hN
  have hL : (Lpar N 13 : ℝ) ≤ (N : ℝ) ^ (δ / 13) := by
    apply (Lpar_le_log hN1 (by norm_num : 1 ≤ 13)).trans
    rw [div_le_iff₀ hl]
    nlinarith
  calc
    _ ≤ ((N : ℝ) ^ (δ / 13)) ^ 13 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 13
    _ = (N : ℝ) ^ δ := by
      rw [← Real.rpow_mul_natCast hn.le]
      congr 1
      norm_num

private lemma ee_eq_e_x9m4 (x : ℝ) : ee x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold ee LeanLab.PNTPort.LargeSieve.e
  congr 1
  push_cast
  ring

private lemma vonMangoldt_zero_x9m4 :
    (ArithmeticFunction.vonMangoldt : ℕ → ℝ) 0 = 0 := by
  simp

private lemma log_weight_diff_le_x9m4 {i : ℕ} (hi : 2 ≤ i) :
    1 / Real.log (i : ℝ) - 1 / Real.log ((i + 1 : ℕ) : ℝ) ≤
      1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2) := by
  have hi2 : 1 < i := by omega
  have hpos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hlog : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast hi2)
  have hposn1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < i + 1 := by omega
    exact_mod_cast this
  have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
  have hlog1 : 0 < Real.log ((i + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    rw [hcast]
    linarith
  have hle : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log hpos
    rw [hcast]
    linarith
  have hd : Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ≤ 1 / (i : ℝ) := by
    have hx : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) / (i : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (ne_of_gt hposn1) (ne_of_gt hpos)] at h
    have hcalc : ((i + 1 : ℕ) : ℝ) / (i : ℝ) - 1 = 1 / (i : ℝ) := by
      rw [hcast]
      field_simp [ne_of_gt hpos]
      ring
    linarith
  have hL2le : (Real.log (i : ℝ)) ^ 2 ≤
      Real.log (i : ℝ) * Real.log ((i + 1 : ℕ) : ℝ) := by
    nlinarith [hlog, hle]
  have hrew : 1 / Real.log (i : ℝ) - 1 / Real.log ((i + 1 : ℕ) : ℝ) =
      (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) /
        (Real.log (i : ℝ) * Real.log ((i + 1 : ℕ) : ℝ)) := by
    rw [div_sub_div (1 : ℝ) (1 : ℝ) (ne_of_gt hlog) (ne_of_gt hlog1)]
    ring
  rw [hrew]
  have hstep := div_le_div₀ (le_of_lt (one_div_pos.mpr hpos)) hd
    (by positivity : 0 < (Real.log (i : ℝ)) ^ 2) hL2le
  calc
    (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) /
        (Real.log (i : ℝ) * Real.log ((i + 1 : ℕ) : ℝ))
        ≤ (1 / (i : ℝ)) / (Real.log (i : ℝ)) ^ 2 := hstep
    _ = 1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2) := by
      field_simp [ne_of_gt hpos, ne_of_gt hlog]

private lemma log_le_rpow_x9m4 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ Real.log 2 * (N : ℝ) ^ δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := (isLittleO_log_rpow_atTop hδ).bound hl
  have hbn : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ Real.log 2 * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hbn, eventually_ge_atTop 1] with N hN hN1
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn.le _)] at hN
  exact hN

private lemma sum_Icc_sub_shift_x9m4 (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (f (i + 1) - f i) = f (N + 1) - f 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega) (fun i => f (i + 1) - f i), ih]
    ring

private lemma rpow_telescoping_x9m4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) ≤
      (1 / (t * (2 : ℝ) ^ (t - 1))) * (((N : ℝ) + 1) ^ t) := by
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      ((i : ℝ) ^ (t - 1)) ≤
        (1 / (t * (2 : ℝ) ^ (t - 1))) *
          ((((i + 1 : ℕ) : ℝ) ^ t) - ((i : ℝ) ^ t)) := by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hipos1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ t) :=
      Real.concaveOn_rpow ht0.le ht1.le
    have hd : HasDerivAt (fun x : ℝ => x ^ t)
        (t * (((i : ℝ) + 1) ^ (t - 1))) ((i : ℝ) + 1) := by
      have h := Real.hasDerivAt_rpow_const (x := ((i : ℝ) + 1)) (p := t)
        (Or.inl (by linarith : ((i : ℝ) + 1) ≠ 0))
      simpa using h
    have hxi : (i : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hipos.le
    have hxi1 : ((i : ℝ) + 1) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hipos1.le
    have hslope : t * (((i : ℝ) + 1) ^ (t - 1)) ≤
        slope (fun x : ℝ => x ^ t) (i : ℝ) ((i : ℝ) + 1) :=
      hconc.le_slope_of_hasDerivAt (f := fun x : ℝ => x ^ t)
        (x := (i : ℝ)) (y := ((i : ℝ) + 1)) hxi hxi1 (by linarith) hd
    rw [slope_def_field] at hslope
    have hden : ((i : ℝ) + 1) - (i : ℝ) = 1 := by ring
    rw [hden, div_one] at hslope
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
    have htneg : t - 1 ≤ 0 := by linarith
    have h2i_ge : (i : ℝ) + 1 ≤ 2 * (i : ℝ) := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith
    have hpow : (2 : ℝ) ^ (t - 1) * ((i : ℝ) ^ (t - 1)) ≤
        ((i : ℝ) + 1) ^ (t - 1) := by
      have h1 : ((2 : ℝ) * (i : ℝ)) ^ (t - 1) ≤ ((i : ℝ) + 1) ^ (t - 1) :=
        Real.rpow_le_rpow_of_nonpos hipos1 h2i_ge htneg
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hipos.le] at h1
      exact h1
    have hmul : t * ((2 : ℝ) ^ (t - 1) * ((i : ℝ) ^ (t - 1))) ≤
        t * (((i : ℝ) + 1) ^ (t - 1)) :=
      mul_le_mul_of_nonneg_left hpow ht0.le
    have hkey : t * (2 : ℝ) ^ (t - 1) * ((i : ℝ) ^ (t - 1)) ≤
        ((i : ℝ) + 1) ^ t - (i : ℝ) ^ t := by
      nlinarith [hmul, hslope]
    have hCpos : 0 < t * (2 : ℝ) ^ (t - 1) := by positivity
    calc
      ((i : ℝ) ^ (t - 1)) = (1 / (t * (2 : ℝ) ^ (t - 1))) *
          (t * (2 : ℝ) ^ (t - 1) * ((i : ℝ) ^ (t - 1))) := by
        field_simp [ne_of_gt hCpos]
      _ ≤ (1 / (t * (2 : ℝ) ^ (t - 1))) *
          (((i : ℝ) + 1) ^ t - (i : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = (1 / (t * (2 : ℝ) ^ (t - 1))) *
          ((((i + 1 : ℕ) : ℝ) ^ t) - ((i : ℝ) ^ t)) := by rw [hcast]
  have hsum := Finset.sum_le_sum (fun i hi => hterm i hi)
  have hfac : 0 ≤ 1 / (t * (2 : ℝ) ^ (t - 1)) := by positivity
  calc
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1))
        ≤ ∑ i ∈ Finset.Icc 1 N,
            (1 / (t * (2 : ℝ) ^ (t - 1))) *
              ((((i + 1 : ℕ) : ℝ) ^ t) - ((i : ℝ) ^ t)) := hsum
    _ = (1 / (t * (2 : ℝ) ^ (t - 1))) *
          ∑ i ∈ Finset.Icc 1 N, ((((i + 1 : ℕ) : ℝ) ^ t) - ((i : ℝ) ^ t)) := by
      rw [Finset.mul_sum]
    _ = (1 / (t * (2 : ℝ) ^ (t - 1))) *
          (((((N + 1 : ℕ) : ℝ) ^ t)) - ((1 : ℝ) ^ t)) := by
      congr 1
      simpa using sum_Icc_sub_shift_x9m4 (fun k : ℕ => (k : ℝ) ^ t) N
    _ ≤ (1 / (t * (2 : ℝ) ^ (t - 1))) * (((N : ℝ) + 1) ^ t) := by
      have h1t : (1 : ℝ) ^ t = 1 := Real.one_rpow t
      have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
      rw [hN1, h1t]
      have hpow_nonneg : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ t := Real.rpow_nonneg (by positivity) _
      nlinarith [mul_nonneg hfac hpow_nonneg]

private lemma sum_rpow_log_sq_x9m4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) * (Real.log (i : ℝ)) ^ 2 ≤
      (1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t * (N : ℝ) ^ t *
        (Real.log N) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      ((i : ℝ) ^ (t - 1)) * (Real.log (i : ℝ)) ^ 2 ≤
        ((i : ℝ) ^ (t - 1)) * (Real.log (N : ℝ)) ^ 2 := by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
    have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hli0 : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi1)
    have hle : Real.log (i : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hipos (by exact_mod_cast hiN)
    have hsq : (Real.log (i : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hli0 hle 2
    have hpow_nonneg : 0 ≤ (i : ℝ) ^ (t - 1) := Real.rpow_nonneg hipos.le _
    exact mul_le_mul_of_nonneg_left hsq hpow_nonneg
  have hs := Finset.sum_le_sum hterm
  have htele := rpow_telescoping_x9m4 ht0 ht1 N
  have hfac_nonneg : 0 ≤ 1 / (t * (2 : ℝ) ^ (t - 1)) := by positivity
  calc
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) * (Real.log (i : ℝ)) ^ 2
        ≤ ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) * (Real.log (N : ℝ)) ^ 2 := hs
    _ = (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1))) * (Real.log (N : ℝ)) ^ 2 := by
      rw [Finset.sum_mul]
    _ ≤ ((1 / (t * (2 : ℝ) ^ (t - 1))) * (((N : ℝ) + 1) ^ t)) *
          (Real.log (N : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right htele (sq_nonneg _)
    _ ≤ ((1 / (t * (2 : ℝ) ^ (t - 1))) * ((2 : ℝ) ^ t * (N : ℝ) ^ t)) *
          (Real.log (N : ℝ)) ^ 2 := by
      have hNp1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hp : ((N : ℝ) + 1) ^ t ≤ (2 * (N : ℝ)) ^ t :=
        Real.rpow_le_rpow (by positivity) hNp1 ht0.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hNpos.le] at hp
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hfac_nonneg) (sq_nonneg _)
    _ = (1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t * (N : ℝ) ^ t *
          (Real.log (N : ℝ)) ^ 2 := by ring


private lemma sum_log_sq_le_x9m4 {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, (Real.log (i : ℝ)) ^ 2 ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      (Real.log (i : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro i hi
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hli0 : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi1)
    have hle : Real.log (i : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hipos (by exact_mod_cast hiN)
    exact pow_le_pow_left₀ hli0 hle 2
  calc
    ∑ i ∈ Finset.Icc 1 N, (Real.log (i : ℝ)) ^ 2
        ≤ ∑ i ∈ Finset.Icc 1 N, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hc : (Finset.Icc 1 N).card = N := by
        rw [Nat.card_Icc]
        omega
      rw [hc]

private lemma sum_rpow_log_sq_le_x9m4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hth : (1 / 2 : ℝ) ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) * (Real.log (i : ℝ)) ^ 2 ≤
      8 * (N : ℝ) ^ t * (Real.log (N : ℝ)) ^ 2 := by
  have hbase := sum_rpow_log_sq_x9m4 ht0 ht1 hN
  have hlow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ t - 1)
    simpa [Real.rpow_neg_one] using h
  have hhigh : (2 : ℝ) ^ t ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) ht1.le
    simpa using h
  have hprod_low : (1 / 4 : ℝ) ≤ t * (2 : ℝ) ^ (t - 1) := by
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ t * (2 : ℝ) ^ (t - 1) :=
      mul_le_mul hth hlow (by norm_num) ht0.le
    norm_num at h1 ⊢
    linarith
  have hrec : 1 / (t * (2 : ℝ) ^ (t - 1)) ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hprod_low
    norm_num at h ⊢
    exact h
  have hfac : (1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t ≤ 8 := by
    have h2pos : 0 ≤ (2 : ℝ) ^ t := by positivity
    calc
      (1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t
          ≤ 4 * 2 := mul_le_mul hrec hhigh h2pos (by norm_num)
      _ = 8 := by norm_num
  have hNpow_nonneg : 0 ≤ (N : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hlog_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  calc
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) * (Real.log (i : ℝ)) ^ 2
        ≤ (1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t *
            (N : ℝ) ^ t * (Real.log N) ^ 2 := hbase
    _ = ((1 / (t * (2 : ℝ) ^ (t - 1))) * (2 : ℝ) ^ t) *
          ((N : ℝ) ^ t * (Real.log N) ^ 2) := by ring
    _ ≤ 8 * ((N : ℝ) ^ t * (Real.log N) ^ 2) :=
      mul_le_mul_of_nonneg_right hfac (mul_nonneg hNpow_nonneg hlog_nonneg)
    _ = 8 * (N : ℝ) ^ t * (Real.log N) ^ 2 := by ring

private lemma primePower_count_le_x9m4 {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n,
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0)
      ≤ (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ) := by
  classical
  have hx : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hEq := Chebyshev.sum_PrimePow_eq_sum_sum
    (R := ℝ) (f := fun n : ℕ => if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0)
    (x := (N : ℝ)) hx
  rw [Nat.floor_natCast] at hEq
  let K : ℕ := ⌊Real.log (N : ℝ) / Real.log 2⌋₊
  have hEq' : (∑ n ∈ Finset.Ioc 0 N with IsPrimePow n,
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0)) =
      ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
        (if IsPrimePow (p ^ k) ∧ ¬ (p ^ k).Prime then (1 : ℝ) else 0) := by
    simpa [K] using hEq
  rw [hEq']
  have hK1 : 1 ≤ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN2
    have hone : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    exact Nat.le_floor (by simpa using hone : ((1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2)
  have hinner (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          (if IsPrimePow (p ^ k) ∧ ¬ (p ^ k).Prime then (1 : ℝ) else 0) ≤
        Real.sqrt (N : ℝ) := by
    by_cases hk1 : k = 1
    · subst k
      have hzero : ∀ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
          (if IsPrimePow (p ^ (1 : ℕ)) ∧ ¬ (p ^ (1 : ℕ)).Prime then (1 : ℝ) else 0) = 0 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp' : (p ^ (1 : ℕ)).Prime := by simpa using hp.2
        have hnot : ¬ (IsPrimePow (p ^ (1 : ℕ)) ∧ ¬ (p ^ (1 : ℕ)).Prime) :=
          fun h => h.2 hp'
        exact if_neg hnot
      calc
        ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
            (if IsPrimePow (p ^ (1 : ℕ)) ∧ ¬ (p ^ (1 : ℕ)).Prime then (1 : ℝ) else 0)
            = 0 := by rw [Finset.sum_congr rfl hzero]; simp
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    · have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hterm : ∀ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          (if IsPrimePow (p ^ k) ∧ ¬ (p ^ k).Prime then (1 : ℝ) else 0) ≤ 1 := by
        intro p hp
        split_ifs <;> norm_num
      have hcard : ((Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime).card ≤
          ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ := by
        have h := Finset.card_filter_le (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊) Nat.Prime
        have hcardIoc : (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).card =
            ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ := by simp
        rwa [hcardIoc] at h
      calc
        ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
            (if IsPrimePow (p ^ k) ∧ ¬ (p ^ k).Prime then (1 : ℝ) else 0)
            ≤ ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime, (1 : ℝ) :=
          Finset.sum_le_sum hterm
        _ = (((Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime).card : ℝ) := by
          simp
        _ ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ) := by exact_mod_cast hcard
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / k) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show (1 : ℕ) ≤ N by omega))
          exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
            (by exact_mod_cast hk2)
        _ = Real.sqrt (N : ℝ) := by rw [Real.sqrt_eq_rpow]
  calc
    ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
        (if IsPrimePow (p ^ k) ∧ ¬ (p ^ k).Prime then (1 : ℝ) else 0)
        ≤ ∑ k ∈ Finset.Icc 1 K, Real.sqrt (N : ℝ) := Finset.sum_le_sum hinner
    _ = (K : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Icc 1 K).card = K := by
        rw [Nat.card_Icc]
        omega
      rw [hcard]
    _ = (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ) := by rfl

private lemma prime_sum_diff_weighted_x9m4 (N : ℕ) (w : ℝ) (α : ℝ) (m : ℕ)
    (hN : 1 ≤ N) (hw : 0 < w) (hmdef : m = ⌊w * (N : ℝ)⌋₊) (hm2 : 2 ≤ m) :
    ‖Sp N w α - ∑ n ∈ Finset.Ioc m N,
      (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
        LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α))‖ ≤
      ∑ n ∈ Finset.Ioc 0 N,
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
  classical
  let g : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
      LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α))
  change ‖Sp N w α - ∑ n ∈ Finset.Ioc m N, g n‖ ≤ _
  have hprimes : primesIn N w = (Finset.Ioc m N).filter Nat.Prime := by
    ext p
    unfold primesIn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · intro h
      obtain ⟨⟨hp1, hpN⟩, hpprime, hpw⟩ := h
      refine ⟨⟨?_, hpN⟩, hpprime⟩
      have hmle : (m : ℝ) ≤ w * (N : ℝ) := by
        rw [hmdef]
        exact Nat.floor_le (by positivity : (0 : ℝ) ≤ w * (N : ℝ))
      have hmp : (m : ℝ) < (p : ℝ) := lt_of_le_of_lt hmle hpw
      exact_mod_cast hmp
    · intro h
      obtain ⟨⟨hmp, hpN⟩, hpprime⟩ := h
      refine ⟨⟨?_, hpN⟩, hpprime, ?_⟩
      · have hp1 : 1 ≤ p := hpprime.one_le
        omega
      · have hm1 : w * (N : ℝ) < (m : ℝ) + 1 := by
          rw [hmdef]
          exact Nat.lt_floor_add_one _
        have hmp1 : (m : ℝ) + 1 ≤ (p : ℝ) := by
          have : m + 1 ≤ p := by omega
          exact_mod_cast this
        linarith
  have hSp : Sp N w α =
      ∑ n ∈ Finset.Ioc m N,
        (if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) := by
    unfold Sp
    rw [hprimes, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpp : p.Prime
    · simp only [hpp, if_true]
      rw [ee_eq_e_x9m4, mul_comm]
    · simp [hpp]
  have hdiff : Sp N w α - ∑ n ∈ Finset.Ioc m N, g n =
      ∑ n ∈ Finset.Ioc m N,
        ((if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) - g n) := by
    rw [hSp, Finset.sum_sub_distrib]
  have hpt (n : ℕ) (hn : n ∈ Finset.Ioc m N) :
      ‖(if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) - g n‖ ≤
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
    have hn_gt : m < n := (Finset.mem_Ioc.mp hn).1
    have hn_le : n ≤ N := (Finset.mem_Ioc.mp hn).2
    have hn3 : 3 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    by_cases hprime : n.Prime
    · have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_apply_prime hprime
      have hquot : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) = 1 := by
        rw [hΛ, div_self (ne_of_gt hlogpos)]
      have hg : g n = LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) := by
        dsimp [g]
        rw [hquot]
        norm_num
      have hnot : ¬ (IsPrimePow n ∧ ¬ n.Prime) := by tauto
      rw [if_pos hprime, if_neg (by tauto : ¬ (IsPrimePow n ∧ ¬ n.Prime))]
      rw [hg, sub_self, norm_zero]
    · have hnotprime : ¬ n.Prime := hprime
      by_cases hpp : IsPrimePow n
      · have hcond : IsPrimePow n ∧ ¬ n.Prime := ⟨hpp, hnotprime⟩
        have hgnorm : ‖g n‖ ≤ 1 := by
          dsimp [g]
          have hnorme : ‖LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α)‖ = 1 :=
            LeanLab.PNTPort.LargeSieve.norm_e _
          rw [norm_mul, hnorme, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt hlogpos))]
          exact (div_le_one hlogpos).2 ArithmeticFunction.vonMangoldt_le_log
        have hzero_if : (if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) = 0 :=
          if_neg hnotprime
        rw [hzero_if, zero_sub, norm_neg, if_pos hcond]
        exact hgnorm
      · have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
        have hg0 : g n = 0 := by
          dsimp [g]
          rw [hΛ0]
          norm_num
        have hzero_if : (if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) = 0 :=
          if_neg hnotprime
        have hrhs : (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]
          tauto
        rw [hzero_if, hg0, sub_zero, norm_zero, hrhs]
  calc
    ‖Sp N w α - ∑ n ∈ Finset.Ioc m N, g n‖
        = ‖∑ n ∈ Finset.Ioc m N,
            ((if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) - g n)‖ := by
      rw [hdiff]
    _ ≤ ∑ n ∈ Finset.Ioc m N,
        ‖(if n.Prime then LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) else 0) - g n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc m N,
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.Ioc 0 N,
        (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
        rw [Finset.mem_Ioc]
        exact ⟨by omega, h2⟩
      · intro n hn hnotmem
        split_ifs <;> norm_num


private lemma sum_rpow_le_x9m4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hth : (1 / 2 : ℝ) ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1)) ≤ 8 * (N : ℝ) ^ t := by
  have htel := rpow_telescoping_x9m4 ht0 ht1 N
  have hlow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ t - 1)
    simpa [Real.rpow_neg_one] using h
  have hprod_low : (1 / 4 : ℝ) ≤ t * (2 : ℝ) ^ (t - 1) := by
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ t * (2 : ℝ) ^ (t - 1) :=
      mul_le_mul hth hlow (by norm_num) ht0.le
    norm_num at h1 ⊢
    linarith
  have hC0 : 1 / (t * (2 : ℝ) ^ (t - 1)) ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hprod_low
    norm_num at h ⊢
    exact h
  have hhigh : (2 : ℝ) ^ t ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) ht1.le
    simpa using h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNp1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp : ((N : ℝ) + 1) ^ t ≤ 2 * (N : ℝ) ^ t := by
    have h1 : ((N : ℝ) + 1) ^ t ≤ (2 * (N : ℝ)) ^ t :=
      Real.rpow_le_rpow (by positivity) hNp1 ht0.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hNpos.le] at h1
    have hNt : 0 ≤ (N : ℝ) ^ t := Real.rpow_nonneg hNpos.le _
    exact h1.trans (mul_le_mul_of_nonneg_right hhigh hNt)
  calc
    ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (t - 1))
        ≤ (1 / (t * (2 : ℝ) ^ (t - 1))) * (((N : ℝ) + 1) ^ t) := htel
    _ ≤ 4 * (2 * (N : ℝ) ^ t) :=
      mul_le_mul hC0 hp (by positivity) (by norm_num)
    _ = 8 * (N : ℝ) ^ t := by ring

set_option maxHeartbeats 4000000
/-- LEAF. P0012 page 27, the first unweighted minor arc bound
following Vaughan Theorem 3.1. The constant can depend on w.
Source https://arxiv.org/abs/math/0201299 page 27 reference 17. -/
theorem vaughan_minor_raw215 : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∃ B ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ α ∈ Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α‖ ≤ B * Real.log N ^ 3 *
          ((N : ℝ) ^ (4 / 5 : ℝ) + (N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨(1 / 100 : ℝ), by norm_num, ?_⟩
  intro w hw hww
  let a : ℝ := 45 / 154 - 4 * w
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have ha_lt : a < 1 := by dsimp [a]; nlinarith
  have hdelta : 0 < a - 1 / 5 := by dsimp [a]; nlinarith
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hP_tend : Tendsto (fun N : ℕ => P N w) atTop atTop := by
    unfold P
    exact (tendsto_rpow_atTop ha_pos).comp tendsto_natCast_atTop_atTop
  have hP_big : ∀ᶠ N : ℕ in atTop, max (2 : ℝ) (4 / w) ≤ P N w :=
    hP_tend.eventually (eventually_ge_atTop (max (2 : ℝ) (4 / w)))
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      max (2 : ℝ) (-2 * Real.log w) ≤ Real.log (N : ℝ) :=
    hlog_tend.eventually (eventually_ge_atTop (max (2 : ℝ) (-2 * Real.log w)))
  have hwN_ev : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ≤ w * (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈(3 : ℝ) / w⌉₊)] with N hN
    have hN' : ((⌈(3 : ℝ) / w⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hceil : (3 : ℝ) / w ≤ (⌈(3 : ℝ) / w⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (3 : ℝ) ≤ w * ((⌈(3 : ℝ) / w⌉₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ hw] at hceil
      linarith
    have h2 : w * ((⌈(3 : ℝ) / w⌉₊ : ℕ) : ℝ) ≤ w * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN' hw.le
    linarith
  refine ⟨1000000, by norm_num, ?_⟩
  filter_upwards [hP_big, hlog_big, hwN_ev, log_le_rpow_x9m4 hdelta,
    log_le_rpow_x9m4 (show (0 : ℝ) < 3 / 10 by norm_num),
    eventually_ge_atTop 1, eventually_ge_atTop 2]
    with N hPbig hlogbig hwN hlogrpow hlogrpow3 hN1 hN2
  intro α hα
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNge1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogbig
  have hlogN_ge_neg : (-2 * Real.log w) ≤ Real.log (N : ℝ) :=
    le_trans (le_max_right _ _) hlogbig
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  let m : ℕ := ⌊w * (N : ℝ)⌋₊
  let Pnat : ℕ := ⌊P N w⌋₊
  let Qnat : ℕ := ⌈(N : ℝ) / P N w⌉₊
  have hPge2 : (2 : ℝ) ≤ P N w := le_trans (le_max_left _ _) hPbig
  have hPge4w : (4 / w : ℝ) ≤ P N w := le_trans (le_max_right _ _) hPbig
  have hPpos : 0 < P N w := lt_of_lt_of_le (by norm_num) hPge2
  have hfloor_m_le : (m : ℝ) ≤ w * (N : ℝ) := by
    dsimp [m]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ w * (N : ℝ))
  have hm1_gt_wN : w * (N : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (w * (N : ℝ))
    dsimp [m]
    have hcast : ((⌊w * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) =
        (⌊w * (N : ℝ)⌋₊ : ℝ) + 1 := by norm_num
    linarith
  have hm_ge : 2 ≤ m := by
    have hfl := hm1_gt_wN
    have : (2 : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_add] at hfl
      push_cast at hfl
      linarith
    exact_mod_cast this
  have hm_lt_N : m < N := by
    have hwlt1 : w < 1 := by linarith
    have hwNltN : w * (N : ℝ) < (N : ℝ) := by nlinarith
    have hmlt : (m : ℝ) < (N : ℝ) := by linarith [hfloor_m_le, hwNltN]
    exact_mod_cast hmlt
  have hPnat_le : (Pnat : ℝ) ≤ P N w := by
    dsimp [Pnat]
    exact Nat.floor_le (le_of_lt hPpos)
  have hPnat_two : 2 ≤ Pnat := by
    have hfl : P N w < (Pnat : ℝ) + 1 := by
      dsimp [Pnat]
      exact Nat.lt_floor_add_one _
    have hgt1 : (1 : ℝ) < (Pnat : ℝ) := by linarith
    have : 1 < Pnat := by exact_mod_cast hgt1
    omega
  have hPnat_one : 1 ≤ Pnat := by omega
  have hP_N_le_2Pnat : P N w ≤ 2 * (Pnat : ℝ) := by
    have hfl : P N w < (Pnat : ℝ) + 1 := by
      dsimp [Pnat]
      exact Nat.lt_floor_add_one _
    linarith
  have hPN_le_N : P N w ≤ (N : ℝ) := by
    unfold P
    have h := Real.rpow_le_rpow_of_exponent_le hNge1r ha_lt.le
    simpa using h
  have hQ_ge_x : (N : ℝ) / P N w ≤ (Qnat : ℝ) := by
    dsimp [Qnat]
    exact Nat.le_ceil _
  have hQ_pos : 1 ≤ Qnat := by
    dsimp [Qnat]
    rw [Nat.one_le_ceil_iff]
    exact div_pos hNpos hPpos
  have hQ_le_2x : (Qnat : ℝ) ≤ 2 * ((N : ℝ) / P N w) := by
    have hxnonneg : (0 : ℝ) ≤ (N : ℝ) / P N w := by positivity
    have hlt : (Qnat : ℝ) < (N : ℝ) / P N w + 1 := by
      dsimp [Qnat]
      exact Nat.ceil_lt_add_one hxnonneg
    have hx1 : (1 : ℝ) ≤ (N : ℝ) / P N w := by
      rw [le_div_iff₀ hPpos]
      linarith
    linarith
  have hQ_le_m : Qnat ≤ m := by
    have hdivle : (N : ℝ) / P N w ≤ (N : ℝ) * (w / 4) := by
      rw [div_le_iff₀ hPpos]
      have hbig : (1 : ℝ) ≤ (w / 4) * P N w := by
        have h := mul_le_mul_of_nonneg_left hPge4w (by positivity : (0 : ℝ) ≤ w / 4)
        have e : (w / 4) * (4 / w) = 1 := by field_simp [ne_of_gt hw]
        linarith
      have := mul_le_mul_of_nonneg_left hbig hNpos.le
      nlinarith
    have hx_bound : 2 * ((N : ℝ) / P N w) ≤ (w * (N : ℝ)) / 2 := by linarith
    have hfloor_m_ge_half : (w * (N : ℝ)) / 2 ≤ (m : ℝ) := by
      have hfl := hm1_gt_wN
      rw [Nat.cast_add] at hfl
      push_cast at hfl
      linarith
    have hQm_real : (Qnat : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hQm_real
  have hQ_le_N : Qnat ≤ N := by omega
  have hQ_le_2NP : (Qnat : ℝ) ≤ 2 * (N : ℝ) / P N w := by
    calc
      (Qnat : ℝ) ≤ 2 * ((N : ℝ) / P N w) := hQ_le_2x
      _ = 2 * (N : ℝ) / P N w := by ring
  have hminor : LeanLab.PNTPort.Vinogradov.MinorAt Pnat Qnat α := by
    intro aa q hq1 hqP
    have hqpos : 0 < q := by omega
    have hq_le_P : (q : ℝ) ≤ P N w := by
      have hqPnat : (q : ℝ) ≤ (Pnat : ℝ) := by exact_mod_cast hqP
      exact hqPnat.trans hPnat_le
    have hnotle : ¬ |α - (aa : ℝ) / q| ≤ P N w / (q * N) := by
      intro hle
      exact hα.2 ⟨hα.1, aa, q, hqpos, hq_le_P, hle⟩
    have hgt : P N w / (q * N) < |α - (aa : ℝ) / q| := lt_of_not_ge hnotle
    have hqposr : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hNlt : (N : ℝ) < P N w * ((Qnat : ℝ) + 1) := by
      have h1 : P N w * ((N : ℝ) / P N w) ≤ P N w * (Qnat : ℝ) :=
        mul_le_mul_of_nonneg_left hQ_ge_x (le_of_lt hPpos)
      have h2 : P N w * ((N : ℝ) / P N w) = (N : ℝ) := by
        field_simp [ne_of_gt hPpos]
      nlinarith
    have hqNpos : (0 : ℝ) < (q : ℝ) * (N : ℝ) := mul_pos hqposr hNpos
    have hgoal : 1 / ((q : ℝ) * ((Qnat : ℝ) + 1)) <
        P N w / ((q : ℝ) * (N : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity : 0 < (q : ℝ) * ((Qnat : ℝ) + 1)) hqNpos]
      have : (q : ℝ) * (N : ℝ) < (q : ℝ) * (P N w * ((Qnat : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hNlt hqposr
      nlinarith
    have hsmall : 1 / ((q : ℝ) * (Qnat + 1)) < P N w / (q * N) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hgoal
    exact lt_trans hsmall hgt
  let Bnd : ℕ → ℝ := fun t => 300 * ((t : ℝ) / Real.sqrt (Pnat : ℝ) +
      (t : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((t : ℝ) * (Qnat : ℝ))) *
      (1 + Real.log (t : ℝ)) ^ 4
  let X : ℝ := (N : ℝ) / Real.sqrt (Pnat : ℝ) + (N : ℝ) ^ ((4 : ℝ) / 5) +
    Real.sqrt ((N : ℝ) * (Qnat : ℝ))
  have hXnorm_nonneg : 0 ≤ X := by dsimp [X]; positivity
  have hSbound : ∀ t : ℕ, Qnat ≤ t → t ≤ N →
      ‖LeanLab.PNTPort.Vinogradov.S t α‖ ≤ Bnd t := by
    intro t hQt htN
    have h := LeanLab.PNTPort.Vinogradov.minor_sup (P := Pnat) (Q := Qnat) (N := t)
      hPnat_one hQ_pos hQt hminor
    simpa [Bnd] using h
  let c : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) * LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α)
  let wt : ℕ → ℂ := fun n => ((1 / Real.log (n : ℝ) : ℝ) : ℂ)
  have hG (t : ℕ) :
      (∑ j ∈ Finset.range (t + 1), c j) = LeanLab.PNTPort.Vinogradov.S t α := by
    have hset : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have hc0 : c 0 = 0 := by
      dsimp [c]
      rw [vonMangoldt_zero_x9m4]
      norm_num
    rw [hc0, zero_add]
    unfold LeanLab.PNTPort.Vinogradov.S
    apply Finset.sum_congr rfl
    intro n hn
    rfl
  let W0 : ℂ := ∑ n ∈ Finset.Ioc m N,
    (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
      LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α))
  have hW0_eq : W0 = ∑ n ∈ Finset.Ioc m N, wt n * c n := by
    dsimp [W0, wt, c]
    apply Finset.sum_congr rfl
    intro n hn
    have hn_gt : m < n := (Finset.mem_Ioc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn2 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn2
    have hreal : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) =
        (1 / Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
      field_simp [ne_of_gt hlogpos]
    rw [hreal]
    push_cast
    ring
  have hAbel : W0 = wt N * LeanLab.PNTPort.Vinogradov.S N α -
      wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α -
      ∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
        LeanLab.PNTPort.Vinogradov.S i α := by
    have h := Finset.sum_Ioc_by_parts (f := wt) (g := c) (m := m) (n := N) hm_lt_N
    rw [hW0_eq]
    rw [show (∑ i ∈ Finset.Ioc m N, wt i * c i) =
        ∑ i ∈ Finset.Ioc m N, wt i • c i by simp [smul_eq_mul]]
    rw [h]
    simp only [smul_eq_mul]
    simp_rw [hG]
  have hlog_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have hwNpos : 0 < w * (N : ℝ) := by positivity
    have hle : w * (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := le_of_lt hm1_gt_wN
    have hmlog := Real.log_le_log hwNpos hle
    have hmul : Real.log (w * (N : ℝ)) = Real.log w + Real.log (N : ℝ) :=
      Real.log_mul (ne_of_gt hw) (ne_of_gt hNpos)
    linarith
  have hlog_m1_pos : (0 : ℝ) < Real.log ((m + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < (1 / 2 : ℝ) * Real.log (N : ℝ)) hlog_half
  have h16N : (1 + Real.log (N : ℝ)) ^ 4 / Real.log (N : ℝ) ≤
      16 * (Real.log (N : ℝ)) ^ 3 := by
    have h1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hpow4 : (1 + Real.log (N : ℝ)) ^ 4 ≤ 16 * (Real.log (N : ℝ)) ^ 4 := by
      calc
        (1 + Real.log (N : ℝ)) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        _ = 16 * (Real.log (N : ℝ)) ^ 4 := by ring
    rw [div_le_iff₀ hlogNpos]
    nlinarith
  have hterm1 : ‖wt N * LeanLab.PNTPort.Vinogradov.S N α‖ ≤
      4800 * (Real.log (N : ℝ)) ^ 3 * X := by
    have hwt_norm : ‖wt N‖ = 1 / Real.log (N : ℝ) := by
      dsimp [wt]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hlogNpos)]
    have hS := hSbound N hQ_le_N le_rfl
    calc
      ‖wt N * LeanLab.PNTPort.Vinogradov.S N α‖
          = (1 / Real.log (N : ℝ)) * ‖LeanLab.PNTPort.Vinogradov.S N α‖ := by
            rw [norm_mul, hwt_norm]
      _ ≤ (1 / Real.log (N : ℝ)) * Bnd N :=
            mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 300 * (X * ((1 + Real.log (N : ℝ)) ^ 4 / Real.log (N : ℝ))) := by
            dsimp [Bnd, X]
            field_simp [ne_of_gt hlogNpos] <;> ring
      _ ≤ 300 * (X * (16 * (Real.log (N : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h16N hXnorm_nonneg) (by norm_num)
      _ = 4800 * (Real.log (N : ℝ)) ^ 3 * X := by ring
  have hterm2 : ‖wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖ ≤
      9600 * (Real.log (N : ℝ)) ^ 3 * X := by
    have hwt_norm : ‖wt (m + 1)‖ = 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
      dsimp [wt]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hlog_m1_pos)]
    have hwt_le : ‖wt (m + 1)‖ ≤ 2 / Real.log (N : ℝ) := by
      rw [hwt_norm, div_le_div_iff₀ hlog_m1_pos hlogNpos]
      linarith
    have hm_le_N : m ≤ N := by omega
    have hm_le_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_N
    have hS := hSbound m hQ_le_m hm_le_N
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hdiv_le : (m : ℝ) / Real.sqrt (Pnat : ℝ) ≤
        (N : ℝ) / Real.sqrt (Pnat : ℝ) :=
      div_le_div_of_nonneg_right hm_le_r (Real.sqrt_nonneg _)
    have hpow_le : (m : ℝ) ^ ((4 : ℝ) / 5) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hm_le_r (by norm_num)
    have hsqrt_le : Real.sqrt ((m : ℝ) * (Qnat : ℝ)) ≤
        Real.sqrt ((N : ℝ) * (Qnat : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm_le_r (by positivity))
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hmpos hm_le_r
    have hsum_le : (m : ℝ) / Real.sqrt (Pnat : ℝ) +
        (m : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((m : ℝ) * (Qnat : ℝ)) ≤
        (N : ℝ) / Real.sqrt (Pnat : ℝ) +
          (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((N : ℝ) * (Qnat : ℝ)) := by
      linarith
    have hfac_le : (1 + Real.log (m : ℝ)) ^ 4 ≤
        (1 + Real.log (N : ℝ)) ^ 4 := by
      apply pow_le_pow_left₀
      · positivity
      · linarith
    have hsum_le_X : (m : ℝ) / Real.sqrt (Pnat : ℝ) +
        (m : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((m : ℝ) * (Qnat : ℝ)) ≤ X :=
      hsum_le
    have hBnd_le : Bnd m ≤ 300 * (X * (1 + Real.log (N : ℝ)) ^ 4) := by
      have hb : Bnd m = 300 * (((m : ℝ) / Real.sqrt (Pnat : ℝ) +
          (m : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((m : ℝ) * (Qnat : ℝ))) *
          (1 + Real.log (m : ℝ)) ^ 4) := by dsimp [Bnd]; ring
      rw [hb]
      have hsum_m_nonneg : 0 ≤ (m : ℝ) / Real.sqrt (Pnat : ℝ) +
          (m : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((m : ℝ) * (Qnat : ℝ)) := by positivity
      have hlogmfac_nonneg : 0 ≤ (1 + Real.log (m : ℝ)) ^ 4 := by positivity
      have h1 := mul_le_mul hsum_le_X hfac_le hlogmfac_nonneg hXnorm_nonneg
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    calc
      ‖wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖
          = ‖wt (m + 1)‖ * ‖LeanLab.PNTPort.Vinogradov.S m α‖ := norm_mul _ _
      _ ≤ (2 / Real.log (N : ℝ)) * Bnd m :=
            mul_le_mul hwt_le hS (norm_nonneg _) (by positivity)
      _ ≤ (2 / Real.log (N : ℝ)) * (300 * (X * (1 + Real.log (N : ℝ)) ^ 4)) :=
            mul_le_mul_of_nonneg_left hBnd_le (by positivity)
      _ = 600 * (X * ((1 + Real.log (N : ℝ)) ^ 4 / Real.log (N : ℝ))) := by
            field_simp [ne_of_gt hlogNpos] <;> ring
      _ ≤ 600 * (X * (16 * (Real.log (N : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h16N hXnorm_nonneg) (by norm_num)
      _ = 9600 * (Real.log (N : ℝ)) ^ 3 * X := by ring
  have htail : ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
        LeanLab.PNTPort.Vinogradov.S i α‖ ≤
      38400 * (Real.log (N : ℝ)) ^ 2 * X := by
    have hnorm_wt (i : ℕ) (hi : i ∈ Finset.Ioc m (N - 1)) :
        ‖wt (i + 1) - wt i‖ =
          1 / Real.log (i : ℝ) - 1 / Real.log ((i + 1 : ℕ) : ℝ) := by
      dsimp [wt]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hi_ge : m + 1 ≤ i := by
        have := (Finset.mem_Ioc.mp hi).1
        omega
      have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
      have hli : 0 < Real.log (i : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (show 1 < i by omega)
      have hli1 : 0 < Real.log ((i + 1 : ℕ) : ℝ) := by
        rw [hcast]
        apply Real.log_pos
        linarith
      have hle : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log hipos
        rw [hcast]
        linarith
      have hdiff_nonpos : 1 / Real.log ((i + 1 : ℕ) : ℝ) -
          1 / Real.log (i : ℝ) ≤ 0 := by
        have h := one_div_le_one_div_of_le hli hle
        linarith
      rw [abs_of_nonpos hdiff_nonpos]
      ring
    have hpt (i : ℕ) (hi : i ∈ Finset.Ioc m (N - 1)) :
        ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ ≤
          4800 * (Real.log (N : ℝ)) ^ 2 *
            (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
              Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
      have hi_ge : m + 1 ≤ i := by
        have := (Finset.mem_Ioc.mp hi).1
        omega
      have hiN : i ≤ N := by
        have := (Finset.mem_Ioc.mp hi).2
        omega
      have hi2 : 2 ≤ i := by omega
      have hi_ge_Q : Qnat ≤ i := by omega
      have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hlogi_le : Real.log (i : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hipos (by exact_mod_cast hiN)
      have hlogi_ge_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (i : ℝ) := by
        have hle : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
        have hlogm_le := Real.log_le_log (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hle
        linarith [hlog_half]
      have hlogi_ge1 : (1 : ℝ) ≤ Real.log (i : ℝ) := by linarith
      have hlogi_pos : 0 < Real.log (i : ℝ) := by linarith
      have hwtabs := hnorm_wt i hi
      have hwt_le_diff := log_weight_diff_le_x9m4 hi2
      have hS := hSbound i hi_ge_Q hiN
      have hlogfac : (1 + Real.log (i : ℝ)) ^ 4 ≤
          (1 + Real.log (N : ℝ)) ^ 4 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      have hBnd_i_le : Bnd i = 300 *
          (((i : ℝ) / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5) +
            Real.sqrt ((i : ℝ) * (Qnat : ℝ))) * (1 + Real.log (i : ℝ)) ^ 4) := by
        dsimp [Bnd]; ring
      have hratio : (1 + Real.log (i : ℝ)) ^ 4 / (Real.log (i : ℝ)) ^ 2 ≤
          16 * (Real.log (N : ℝ)) ^ 2 := by
        have h1 : 1 + Real.log (i : ℝ) ≤ 2 * Real.log (i : ℝ) := by linarith
        have hpow4 : (1 + Real.log (i : ℝ)) ^ 4 ≤
            16 * (Real.log (i : ℝ)) ^ 4 := by
          calc
            (1 + Real.log (i : ℝ)) ^ 4 ≤ (2 * Real.log (i : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) h1 4
            _ = 16 * (Real.log (i : ℝ)) ^ 4 := by ring
        have hsq : (Real.log (i : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hlogi_pos) hlogi_le 2
        rw [div_le_iff₀ (by positivity : 0 < (Real.log (i : ℝ)) ^ 2)]
        nlinarith
      have hterm_le : ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ ≤
          (1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2)) * Bnd i := by
        rw [norm_mul, hwtabs]
        have hnonneg_diff : 0 ≤ 1 / Real.log (i : ℝ) -
            1 / Real.log ((i + 1 : ℕ) : ℝ) := by
          have hle : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := by
            have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
            apply Real.log_le_log hipos
            rw [hcast]
            linarith
          have h := one_div_le_one_div_of_le hlogi_pos hle
          linarith
        exact mul_le_mul hwt_le_diff hS (norm_nonneg _) (by positivity)
      have hpow45 : (i : ℝ) ^ ((4 : ℝ) / 5) / (i : ℝ) =
          (i : ℝ) ^ ((4 : ℝ) / 5 - 1) := by
        rw [Real.rpow_sub (by positivity : (0 : ℝ) < i) ((4 : ℝ) / 5) 1,
          Real.rpow_one]
      have hsqrtdiv : Real.sqrt ((i : ℝ) * (Qnat : ℝ)) / (i : ℝ) =
          Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1) := by
        have hprod : Real.sqrt ((i : ℝ) * (Qnat : ℝ)) =
            Real.sqrt (i : ℝ) * Real.sqrt (Qnat : ℝ) :=
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ i) (Qnat : ℝ)
        have hsqrt_i : Real.sqrt (i : ℝ) = (i : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
        rw [hprod, hsqrt_i]
        calc
          (i : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt (Qnat : ℝ) / (i : ℝ)
              = Real.sqrt (Qnat : ℝ) * ((i : ℝ) ^ ((1 : ℝ) / 2) / (i : ℝ)) := by ring
          _ = Real.sqrt (Qnat : ℝ) * ((i : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
              rw [Real.rpow_sub (by positivity : (0 : ℝ) < i) ((1 : ℝ) / 2) 1,
                Real.rpow_one]
      have hdiv_expr : ((i : ℝ) / Real.sqrt (Pnat : ℝ) +
            (i : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt ((i : ℝ) * (Qnat : ℝ))) / (i : ℝ) =
          1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
            Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1) := by
        rw [add_div, add_div, hpow45, hsqrtdiv]
        have hfirst : (i : ℝ) / Real.sqrt (Pnat : ℝ) / (i : ℝ) =
            1 / Real.sqrt (Pnat : ℝ) := by
          field_simp [ne_of_gt hipos]
        rw [hfirst]
      calc
        ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖
            ≤ (1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2)) * Bnd i := hterm_le
        _ = (1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2)) *
            (300 * (((i : ℝ) / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5) +
              Real.sqrt ((i : ℝ) * (Qnat : ℝ))) * (1 + Real.log (i : ℝ)) ^ 4)) := by
            rw [hBnd_i_le]
        _ = 300 * (((i : ℝ) / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5) +
              Real.sqrt ((i : ℝ) * (Qnat : ℝ))) / (i : ℝ) *
              ((1 + Real.log (i : ℝ)) ^ 4 / (Real.log (i : ℝ)) ^ 2)) := by
            field_simp [ne_of_gt hipos, ne_of_gt hlogi_pos] <;> ring
        _ ≤ 300 * (((i : ℝ) / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5) +
              Real.sqrt ((i : ℝ) * (Qnat : ℝ))) / (i : ℝ) *
              (16 * (Real.log (N : ℝ)) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 300)
            exact mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 4800 * (Real.log (N : ℝ)) ^ 2 *
              (((i : ℝ) / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5) +
                Real.sqrt ((i : ℝ) * (Qnat : ℝ))) / (i : ℝ)) := by ring
        _ = 4800 * (Real.log (N : ℝ)) ^ 2 *
              (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
                Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
            rw [hdiv_expr]
    have hsum_le : ∑ i ∈ Finset.Ioc m (N - 1),
        ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ ≤
        ∑ i ∈ Finset.Icc 1 N,
          (4800 * (Real.log (N : ℝ)) ^ 2 *
            (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
              Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1))) := by
      have h1 : ∑ i ∈ Finset.Ioc m (N - 1),
          ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ ≤
          ∑ i ∈ Finset.Ioc m (N - 1),
            (4800 * (Real.log (N : ℝ)) ^ 2 *
              (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
                Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1))) :=
        Finset.sum_le_sum hpt
      have h2 : ∑ i ∈ Finset.Ioc m (N - 1),
            (4800 * (Real.log (N : ℝ)) ^ 2 *
              (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
                Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1))) ≤
          ∑ i ∈ Finset.Icc 1 N,
            (4800 * (Real.log (N : ℝ)) ^ 2 *
              (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
                Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
          rw [Finset.mem_Icc]
          exact ⟨by omega, by omega⟩
        · intro i hi _
          have hpow1 : 0 ≤ (i : ℝ) ^ ((4 : ℝ) / 5 - 1) :=
            Real.rpow_nonneg (by positivity) _
          have hpow2 : 0 ≤ (i : ℝ) ^ ((1 : ℝ) / 2 - 1) :=
            Real.rpow_nonneg (by positivity) _
          have hsqrt : 0 ≤ Real.sqrt (Qnat : ℝ) := Real.sqrt_nonneg _
          positivity
      exact h1.trans h2
    have hsum1 : ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ ((4 : ℝ) / 5 - 1)) ≤
        8 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
      simpa using sum_rpow_le_x9m4 (t := (4 : ℝ) / 5)
        (by norm_num) (by norm_num) (by norm_num) hN1
    have hsum2 : ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ ((1 : ℝ) / 2 - 1)) ≤
        8 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa using sum_rpow_le_x9m4 (t := (1 : ℝ) / 2)
        (by norm_num) (by norm_num) (by norm_num) hN1
    have hsqrtQ_nonneg : 0 ≤ Real.sqrt (Qnat : ℝ) := Real.sqrt_nonneg _
    have hconst : ∑ i ∈ Finset.Icc 1 N, (1 / Real.sqrt (Pnat : ℝ)) =
        (N : ℝ) / Real.sqrt (Pnat : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
      rw [hcard]
      ring
    have hsum3 : ∑ i ∈ Finset.Icc 1 N,
        (Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1)) =
        Real.sqrt (Qnat : ℝ) *
          ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
      rw [Finset.mul_sum]
    have hsqrtNhalf : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
    have hsqrtNQ : Real.sqrt ((N : ℝ) * (Qnat : ℝ)) =
        Real.sqrt (N : ℝ) * Real.sqrt (Qnat : ℝ) :=
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ N) (Qnat : ℝ)
    have hsum_bound : ∑ i ∈ Finset.Ioc m (N - 1),
          ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ ≤
          38400 * (Real.log (N : ℝ)) ^ 2 * X := by
      calc
        ∑ i ∈ Finset.Ioc m (N - 1),
          ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖
          ≤ ∑ i ∈ Finset.Icc 1 N,
            (4800 * (Real.log (N : ℝ)) ^ 2 *
              (1 / Real.sqrt (Pnat : ℝ) + (i : ℝ) ^ ((4 : ℝ) / 5 - 1) +
                Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1))) := hsum_le
        _ = 4800 * (Real.log (N : ℝ)) ^ 2 *
              ((∑ i ∈ Finset.Icc 1 N, (1 / Real.sqrt (Pnat : ℝ))) +
                (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ ((4 : ℝ) / 5 - 1))) +
                (∑ i ∈ Finset.Icc 1 N,
                  (Real.sqrt (Qnat : ℝ) * (i : ℝ) ^ ((1 : ℝ) / 2 - 1)))) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.mul_sum]
        _ ≤ 4800 * (Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) / Real.sqrt (Pnat : ℝ) +
                8 * (N : ℝ) ^ ((4 : ℝ) / 5) +
                8 * Real.sqrt ((N : ℝ) * (Qnat : ℝ))) := by
              rw [hconst, hsum3]
              have h3 : Real.sqrt (Qnat : ℝ) *
                  ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ ((1 : ℝ) / 2 - 1)) ≤
                  8 * Real.sqrt ((N : ℝ) * (Qnat : ℝ)) := by
                have h3' : Real.sqrt (Qnat : ℝ) * (8 * (N : ℝ) ^ ((1 : ℝ) / 2)) =
                    8 * Real.sqrt ((N : ℝ) * (Qnat : ℝ)) := by
                  rw [hsqrtNQ, ← hsqrtNhalf]
                  ring
                rw [← h3']
                exact mul_le_mul_of_nonneg_left hsum2 hsqrtQ_nonneg
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
        _ ≤ 38400 * (Real.log (N : ℝ)) ^ 2 * X := by
              have hNdiv_nonneg : 0 ≤ (N : ℝ) / Real.sqrt (Pnat : ℝ) := by positivity
              have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := by positivity
              have hsqrtprod_nonneg : 0 ≤ Real.sqrt ((N : ℝ) * (Qnat : ℝ)) :=
                Real.sqrt_nonneg _
              have hinside : (N : ℝ) / Real.sqrt (Pnat : ℝ) +
                  8 * (N : ℝ) ^ ((4 : ℝ) / 5) +
                  8 * Real.sqrt ((N : ℝ) * (Qnat : ℝ)) ≤ 8 * X := by
                dsimp [X]
                linarith
              have := mul_le_mul_of_nonneg_left hinside (by positivity :
                0 ≤ 4800 * (Real.log (N : ℝ)) ^ 2)
              linarith
    calc
      ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
          LeanLab.PNTPort.Vinogradov.S i α‖
          ≤ ∑ i ∈ Finset.Ioc m (N - 1),
              ‖(wt (i + 1) - wt i) * LeanLab.PNTPort.Vinogradov.S i α‖ := norm_sum_le _ _
      _ ≤ 38400 * (Real.log (N : ℝ)) ^ 2 * X := hsum_bound
  have hW0_le : ‖W0‖ ≤ 52800 * (Real.log (N : ℝ)) ^ 3 * X := by
    have hnorm_abel : ‖W0‖ ≤
        ‖wt N * LeanLab.PNTPort.Vinogradov.S N α‖ +
        ‖wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖ +
        ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
          LeanLab.PNTPort.Vinogradov.S i α‖ := by
      rw [hAbel]
      calc
        ‖wt N * LeanLab.PNTPort.Vinogradov.S N α -
            wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α -
            ∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
              LeanLab.PNTPort.Vinogradov.S i α‖
            ≤ ‖wt N * LeanLab.PNTPort.Vinogradov.S N α -
                wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖ +
              ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
                LeanLab.PNTPort.Vinogradov.S i α‖ := norm_sub_le _ _
        _ ≤ (‖wt N * LeanLab.PNTPort.Vinogradov.S N α‖ +
              ‖wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖) +
              ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
                LeanLab.PNTPort.Vinogradov.S i α‖ := by
              have := norm_sub_le (wt N * LeanLab.PNTPort.Vinogradov.S N α)
                (wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α)
              linarith
    have htail_le_pow : ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
          LeanLab.PNTPort.Vinogradov.S i α‖ ≤
        38400 * (Real.log (N : ℝ)) ^ 3 * X := by
      have hL2le : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by
        have hsq_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 := by positivity
        nlinarith
      have h := mul_le_mul_of_nonneg_left hL2le (by positivity :
        0 ≤ 38400 * X)
      nlinarith
    calc
      ‖W0‖ ≤ ‖wt N * LeanLab.PNTPort.Vinogradov.S N α‖ +
          ‖wt (m + 1) * LeanLab.PNTPort.Vinogradov.S m α‖ +
          ‖∑ i ∈ Finset.Ioc m (N - 1), (wt (i + 1) - wt i) *
            LeanLab.PNTPort.Vinogradov.S i α‖ := hnorm_abel
      _ ≤ 4800 * (Real.log (N : ℝ)) ^ 3 * X +
          9600 * (Real.log (N : ℝ)) ^ 3 * X +
          38400 * (Real.log (N : ℝ)) ^ 3 * X := by
          linarith [hterm1, hterm2, htail_le_pow]
      _ = 52800 * (Real.log (N : ℝ)) ^ 3 * X := by ring
  have hprime_diff := prime_sum_diff_weighted_x9m4 (N := N) (w := w) (α := α) (m := m)
    hN1 hw rfl hm_ge
  have hprime_count := primePower_count_le_x9m4 hN2
  have hprime_le : ‖Sp N w α - W0‖ ≤
      2 * Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
    have h1 : ‖Sp N w α - W0‖ ≤
        ∑ n ∈ Finset.Ioc 0 N,
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
      simpa [W0] using hprime_diff
    have h2 : ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n,
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Ioc 0 N,
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hpp : IsPrimePow n
      · simp [hpp]
      · simp [hpp]
    have h3 : ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n,
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) ≤
        (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ) := hprime_count
    have hK_bound : (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ) ≤
        2 * Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        norm_num at this ⊢
        linarith
      have hKle : (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have hfloor : (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) ≤
            Real.log (N : ℝ) / Real.log 2 :=
          Nat.floor_le (by positivity)
        have hdivle : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
          rw [div_le_iff₀ hlog2_pos]
          have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := le_of_lt hlogNpos
          nlinarith
        exact hfloor.trans hdivle
      have hprod : (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (N : ℝ) ≤
          Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
        have h1 := mul_le_mul_of_nonneg_left hlogrpow3
          (Real.rpow_nonneg hNpos.le ((1 : ℝ) / 2))
        calc
          (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (N : ℝ)
              ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log 2 * (N : ℝ) ^ ((3 : ℝ) / 10)) := h1
          _ = Real.log 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 10)) := by ring
          _ = Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_add hNpos]
            congr 2
            norm_num
      have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
      calc
        (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ)
            ≤ (2 * Real.log (N : ℝ)) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_right hKle (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
        _ = 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (N : ℝ)) := by rw [hsqrt_eq]
        _ ≤ 2 * (Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 2 * Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by ring
    calc
      ‖Sp N w α - W0‖
          ≤ ∑ n ∈ Finset.Ioc 0 N,
              (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := h1
      _ = ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n,
              (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := h2.symm
      _ ≤ (⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℝ) * Real.sqrt (N : ℝ) := h3
      _ ≤ 2 * Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := hK_bound
  have hPinv : (P N w) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (P N w) := by
    calc
      (P N w) ^ (-(1 / 2 : ℝ)) = ((P N w) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (le_of_lt hPpos) ((1 : ℝ) / 2)]
      _ = 1 / Real.sqrt (P N w) := by
        simp [Real.sqrt_eq_rpow, one_div]
  let T : ℝ := (N : ℝ) ^ ((4 : ℝ) / 5) + (N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    exact add_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hPpos) _))
  have hX_le_T : X ≤ 3 * T := by
    have hsqrtPnat_pos : 0 < Real.sqrt (Pnat : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Pnat by omega))
    have hsqrtPN_pos : 0 < Real.sqrt (P N w) := Real.sqrt_pos.mpr hPpos
    have hNdiv_le : (N : ℝ) / Real.sqrt (Pnat : ℝ) ≤
        Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
      have hsqrt_le : Real.sqrt (P N w) ≤ Real.sqrt (2 * (Pnat : ℝ)) :=
        Real.sqrt_le_sqrt hP_N_le_2Pnat
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt_le
      have hone_le : 1 / Real.sqrt (Pnat : ℝ) ≤
          Real.sqrt 2 / Real.sqrt (P N w) := by
        rw [div_le_div_iff₀ hsqrtPnat_pos hsqrtPN_pos]
        simpa using hsqrt_le
      calc
        (N : ℝ) / Real.sqrt (Pnat : ℝ)
            = (N : ℝ) * (1 / Real.sqrt (Pnat : ℝ)) := by ring
        _ ≤ (N : ℝ) * (Real.sqrt 2 / Real.sqrt (P N w)) :=
              mul_le_mul_of_nonneg_left hone_le (le_of_lt hNpos)
        _ = Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
              rw [hPinv]; ring
    have hsqrtNQ_le : Real.sqrt ((N : ℝ) * (Qnat : ℝ)) ≤
        Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
      have hNQ_le : (N : ℝ) * (Qnat : ℝ) ≤ 2 * (N : ℝ) ^ 2 / P N w := by
        calc
          (N : ℝ) * (Qnat : ℝ) ≤ (N : ℝ) * (2 * (N : ℝ) / P N w) :=
            mul_le_mul_of_nonneg_left hQ_le_2NP hNpos.le
          _ = 2 * (N : ℝ) ^ 2 / P N w := by ring
      have hsqrt_le := Real.sqrt_le_sqrt hNQ_le
      have hsqrt_rhs : Real.sqrt (2 * (N : ℝ) ^ 2 / P N w) =
          Real.sqrt 2 * ((N : ℝ) / Real.sqrt (P N w)) := by
        rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2) (P N w)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((N : ℝ) ^ 2)]
        rw [Real.sqrt_sq (le_of_lt hNpos)]
        ring
      rw [hsqrt_rhs] at hsqrt_le
      calc
        Real.sqrt ((N : ℝ) * (Qnat : ℝ))
            ≤ Real.sqrt 2 * ((N : ℝ) / Real.sqrt (P N w)) := hsqrt_le
        _ = Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
            rw [hPinv]; ring
    have hsqrt2_lt : Real.sqrt 2 ≤ 2 := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith
    have hpos_term : 0 ≤ (N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ)) := by
      have := Real.rpow_nonneg (le_of_lt hPpos) (-(1 / 2 : ℝ))
      positivity
    have hsqrt2_le_15 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith
    have hNdiv_le15 : (N : ℝ) / Real.sqrt (Pnat : ℝ) ≤
        (3 / 2 : ℝ) * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
      calc
        (N : ℝ) / Real.sqrt (Pnat : ℝ)
            ≤ Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := hNdiv_le
        _ ≤ (3 / 2 : ℝ) * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hsqrt2_le_15 hpos_term
    have hsqrtNQ_le15 : Real.sqrt ((N : ℝ) * (Qnat : ℝ)) ≤
        (3 / 2 : ℝ) * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
      calc
        Real.sqrt ((N : ℝ) * (Qnat : ℝ))
            ≤ Real.sqrt 2 * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := hsqrtNQ_le
        _ ≤ (3 / 2 : ℝ) * ((N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hsqrt2_le_15 hpos_term
    have hN45 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ T := by
      dsimp [T]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Real.rpow_nonneg (le_of_lt hPpos) (-(1 / 2 : ℝ))))
    dsimp [X, T]
    have hN45_nonneg : 0 ≤ (N : ℝ) ^ ((4 : ℝ) / 5) :=
      Real.rpow_nonneg (by positivity) _
    linarith [hNdiv_le15, hsqrtNQ_le15, hN45_nonneg]
  have hSp_le : ‖Sp N w α‖ ≤ ‖W0‖ + ‖Sp N w α - W0‖ := by
    calc
      ‖Sp N w α‖ = ‖W0 + (Sp N w α - W0)‖ := by congr 1; abel
      _ ≤ ‖W0‖ + ‖Sp N w α - W0‖ := norm_add_le _ _
  have hN45_le_L3T : (N : ℝ) ^ ((4 : ℝ) / 5) ≤
      (Real.log (N : ℝ)) ^ 3 * T := by
    have hL3 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := one_le_pow₀ hlogN_ge1
    have hT : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ T := by
      dsimp [T]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Real.rpow_nonneg (le_of_lt hPpos) (-(1 / 2 : ℝ))))
    calc
      (N : ℝ) ^ ((4 : ℝ) / 5) ≤ T := hT
      _ = 1 * T := by rw [one_mul]
      _ ≤ (Real.log (N : ℝ)) ^ 3 * T :=
          mul_le_mul_of_nonneg_right hL3 hT_nonneg
  calc
    ‖Sp N w α‖ ≤ ‖W0‖ + ‖Sp N w α - W0‖ := hSp_le
    _ ≤ 52800 * (Real.log (N : ℝ)) ^ 3 * X +
          2 * Real.log 2 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
        linarith [hW0_le, hprime_le]
    _ ≤ 52800 * (Real.log (N : ℝ)) ^ 3 * (3 * T) +
          2 * Real.log 2 * ((Real.log (N : ℝ)) ^ 3 * T) := by
        have hL3nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hX_le_T
          (by positivity : 0 ≤ 52800 * (Real.log (N : ℝ)) ^ 3)
        have hmul2 := mul_le_mul_of_nonneg_left hN45_le_L3T (by positivity : 0 ≤ 2 * Real.log 2)
        linarith
    _ ≤ 1000000 * (Real.log (N : ℝ)) ^ 3 * T := by
        have hL3nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
        have hLT : 0 ≤ (Real.log (N : ℝ)) ^ 3 * T := mul_nonneg hL3nonneg hT_nonneg
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          norm_num at this ⊢
          linarith
        have hcoef : (158400 : ℝ) + 2 * Real.log 2 ≤ 1000000 := by linarith
        have hEq : 52800 * (Real.log (N : ℝ)) ^ 3 * (3 * T) +
              2 * Real.log 2 * ((Real.log (N : ℝ)) ^ 3 * T) =
            (158400 + 2 * Real.log 2) * ((Real.log (N : ℝ)) ^ 3 * T) := by ring
        rw [hEq]
        have hEq2 : 1000000 * (Real.log (N : ℝ)) ^ 3 * T =
            1000000 * ((Real.log (N : ℝ)) ^ 3 * T) := by ring
        rw [hEq2]
        exact mul_le_mul_of_nonneg_right hcoef hLT
    _ = 1000000 * Real.log N ^ 3 *
          ((N : ℝ) ^ (4 / 5 : ℝ) + (N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ))) := by
        dsimp [T]


/-- P0012 page 27. Substitute the chosen P, compare the two powers,
and absorb the cubic logarithm. CONDITIONAL ON vaughan_minor_raw215. -/
theorem vaughan_minor_sup215 : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∃ B ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ α ∈ Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α‖ ≤ B * (N : ℝ) ^ (263 / 308 + 3 * w) := by
  obtain ⟨w0, hw0, hraw⟩ := vaughan_minor_raw215
  refine ⟨w0, hw0, ?_⟩
  intro w hw hww
  obtain ⟨B, hB, hrawB⟩ := hraw w hw hww
  have hlog := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hw).bound (by norm_num : (0 : ℝ) < 1)
  have hlogN : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ w‖ :=
    tendsto_natCast_atTop_atTop.eventually hlog
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hrawB, hlogN, eventually_ge_atTop 1] with N hN hlogN hN1
  intro α hα
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlog3 : Real.log N ^ 3 ≤ (N : ℝ) ^ w := by
    rw [← Real.rpow_natCast]
    exact (le_abs_self _).trans (by
      simpa only [Nat.cast_ofNat, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hn.le w), one_mul] using hlogN)
  have hP : (N : ℝ) * (P N w) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (263 / 308 + 2 * w) := by
    unfold P
    rw [← Real.rpow_mul hn.le, mul_comm, ← Real.rpow_add_one hn.ne']
    congr 1
    ring
  have hpow : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (263 / 308 + 2 * w) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
    linarith
  apply (hN α hα).trans
  rw [hP]
  calc
    _ ≤ B * (N : ℝ) ^ w *
        ((N : ℝ) ^ (263 / 308 + 2 * w) + (N : ℝ) ^ (263 / 308 + 2 * w)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog3 hB) (add_le_add hpow (le_refl ((N : ℝ) ^ (263 / 308 + 2 * w))))
        (by positivity) (by positivity)
    _ = (2 * B) * (N : ℝ) ^ (263 / 308 + 3 * w) := by
      rw [show B * (N : ℝ) ^ w *
        ((N : ℝ) ^ (263 / 308 + 2 * w) + (N : ℝ) ^ (263 / 308 + 2 * w)) =
          (2 * B) * ((N : ℝ) ^ w * (N : ℝ) ^ (263 / 308 + 2 * w)) by ring]
      rw [← Real.rpow_add hn]
      congr 2
      ring

/-- P0012 page 28. Off the exceptional set, remove eleven powers
of T and dominate the remaining integral by the minor arc mean square. -/
theorem mout_le_mean_square215 (N : ℕ) (w : ℝ) :
    |mout N w| ≤ ((863665 / 1000000 : ℝ) * Lpar N 13) ^ 11 *
      ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2 := by
  let s := Set.Icc (0 : ℝ) 1 \ majorArcs N w
  let t := s \ exceptional N
  let f := fun α => ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2
  let g := fun α => (integrand N w α).re
  let a : ℝ := ((863665 / 1000000 : ℝ) * Lpar N 13) ^ 11
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm : MeasurableSet (majorArcs N w) := by
    unfold majorArcs
    simp only [Set.ofPred_and, Set.ofPred_exists]
    refine measurableSet_Icc.inter (MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun q => ?_)
    measurability
  have he : MeasurableSet (exceptional N) := by
    unfold exceptional
    have hc : Continuous (fun α : ℝ => ‖Tp (Lpar N 13) α‖) := by unfold Tp ee; fun_prop
    exact measurableSet_Icc.inter (measurableSet_le measurable_const hc.measurable)
  have hs : MeasurableSet s := measurableSet_Icc.diff hm
  have ht : MeasurableSet t := hs.diff he
  have hsub : s ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have hts : t ⊆ s := Set.sdiff_subset
  have hfc : Continuous f := by dsimp [f]; unfold Sp Tp ee; fun_prop
  have hgc : Continuous g := by dsimp [g]; unfold integrand Sp Tp ee; fun_prop
  have hfi : IntegrableOn f s volume :=
    (hfc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hgi : IntegrableOn g t volume :=
    (hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hts.trans hsub)
  have hfit : IntegrableOn f t volume := hfi.mono_set hts
  have hp (α : ℝ) (hα : α ∈ t) : ‖g α‖ ≤ a * f α := by
    have hT : ‖Tp (Lpar N 13) α‖ ≤ (863665 / 1000000 : ℝ) * Lpar N 13 := by
      apply le_of_lt
      apply lt_of_not_ge
      intro hh
      exact hα.2 ⟨hα.1.1, hh⟩
    have hee : ‖ee (-(α * N))‖ = 1 := by simp [ee, Complex.norm_exp]
    have hn : ‖integrand N w α‖ =
        ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2 * ‖Tp (Lpar N 13) α‖ ^ 11 := by
      simp only [integrand, norm_mul, norm_pow, hee, mul_one, mul_pow]
      ring
    have hb := (Complex.abs_re_le_norm (integrand N w α)).trans_eq hn
    change |(integrand N w α).re| ≤ _ at hb
    change ‖(integrand N w α).re‖ ≤ a * f α
    rw [Real.norm_eq_abs]
    apply hb.trans
    simpa only [a, f, mul_comm] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT 11)
        (sq_nonneg ‖Sp N w α * Tp (Lpar N 13) α‖)
  have hmono : (∫ α in t, f α) ≤ ∫ α in s, f α :=
    setIntegral_mono_set hfi (Filter.Eventually.of_forall (fun α => sq_nonneg _))
      (Filter.Eventually.of_forall (fun α hα => hts hα))
  change |∫ α in t, g α| ≤ a * ∫ α in s, f α
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ α in t, ‖g α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in t, a * f α :=
      setIntegral_mono_on hgi.norm (hfit.const_mul a) ht hp
    _ = a * ∫ α in t, f α := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono ha

/-- LEAF. P0012 page 25, Lemma 9, the actual minor arc mean square.
The proof uses Chen's prime pair estimate on page 20 and the major arc
mean square lower bound on pages 22 through 25.
Source https://arxiv.org/abs/math/0201299 . -/
theorem minor_mean_square215 : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2) ≤
          (C0 * (78342 / 10000 - 2 + 2 * w) *
            LeanLab.HeathBrownPuchta.Lemma8Const.C2 / Real.log 2 ^ 2 +
            1 / Real.log 2 + ε) * N := by
  sorry

/-- P0012 page 27, a derived obstruction for the trivial prime sum envelope.
A linear envelope cannot imply the sublinear exponent at w equal to 10 to power negative 5. -/
theorem no_linear_minor_envelope215 :
    ¬ ∃ B : ℝ, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ≤ B * (N : ℝ) ^ (263 / 308 + 3 / 100000 : ℝ) := by
  rintro ⟨B, hB⟩
  have hs := small_of_rpow (C := B)
    (by norm_num : (263 / 308 + 3 / 100000 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN, hsN, hp⟩ := (hB.and (hs.and (eventually_gt_atTop 0))).exists
  have hn : (0 : ℝ) < N := by exact_mod_cast hp
  linarith

/-- P0012 page 20, the full mean square is the sum of its major
and minor arc parts. This is an exact integral partition. -/
theorem mean_square_split215 (N : ℕ) (w : ℝ) :
    Jint N w (Lpar N 13) =
      (∫ α in majorArcs N w, ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2) +
      ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2 := by
  let f := fun α => ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2
  have hc : Continuous f := by dsimp [f]; unfold Sp Tp ee; fun_prop
  have hi : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hm : MeasurableSet (majorArcs N w) := by
    unfold majorArcs
    simp only [Set.ofPred_and, Set.ofPred_exists]
    refine measurableSet_Icc.inter (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun q => ?_)
    measurability
  have hsub : majorArcs N w ⊆ Set.Icc (0 : ℝ) 1 := fun α hα => hα.1
  have hs := integral_inter_add_sdiff hm hi
  rw [Set.inter_eq_right.mpr hsub] at hs
  change (∫ α in (0 : ℝ)..1, f α) = _
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hs.symm

/-- P0012 page 25 display 40. The product over all integers above
a cutoff telescopes to this exact finite expression. -/
theorem telescoping_product215 (M n : ℕ) (hM : 2 ≤ M) (hMn : M ≤ n) :
    (∏ i ∈ Finset.Ico (M + 1) (n + 1), (1 - 1 / ((i : ℝ) - 1) ^ 2)) =
      ((M : ℝ) - 1) * n / ((M : ℝ) * ((n : ℝ) - 1)) := by
  induction n, hMn using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty]
    have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
    field_simp [show (M : ℝ) ≠ 0 by linarith, show (M : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  | succ n hMn ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih]
    have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hM hMn)
    push_cast
    field_simp [show (M : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith,
      show (n : ℝ) - 1 ≠ 0 by linarith]
    <;> ring

/-- P0012 page 25 display 40. The exact integer tail product
converges to one minus the reciprocal cutoff. -/
theorem telescoping_limit215 (M : ℕ) (hM : 2 ≤ M) :
    Filter.Tendsto (fun n : ℕ =>
      ∏ i ∈ Finset.Ico (M + 1) (n + 1), (1 - 1 / ((i : ℝ) - 1) ^ 2))
      Filter.atTop (nhds (1 - 1 / (M : ℝ))) := by
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop :=
    by simpa [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hnat
  have ht : Filter.Tendsto (fun n : ℕ =>
      (((M : ℝ) - 1) / M) * (1 + ((n : ℝ) - 1)⁻¹))
      Filter.atTop (nhds (((M : ℝ) - 1) / M)) := by
    simpa using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).add hi).const_mul (((M : ℝ) - 1) / M)
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have heq : (fun n : ℕ =>
      ∏ i ∈ Finset.Ico (M + 1) (n + 1), (1 - 1 / ((i : ℝ) - 1) ^ 2))
      =ᶠ[Filter.atTop] (fun n => (((M : ℝ) - 1) / M) * (1 + ((n : ℝ) - 1)⁻¹)) := by
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    rw [telescoping_product215 M n hM hn]
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hM hn)
    field_simp [show (M : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  have hc : ((M : ℝ) - 1) / M = 1 - 1 / (M : ℝ) := by
    field_simp [show (M : ℝ) ≠ 0 by linarith]
    <;> ring
  rw [← hc]
  exact ht.congr' heq.symm

/-- P0012 Lemma 1, pages 28 through 31. The finite moment
hypotheses give the exceptional set decay after rotation and exponent conversion. -/
theorem exceptional_decay_of_moment215
    (hF_given : 1 ≤ F (1181 / 1000) 16)
    (he0_given : 109 / 154 + 1 / 10 ^ 6 <
      (1181 / 1000 : ℝ) * (863665 / 1000000) / Real.log 2 -
        Real.log (F (1181 / 1000) 16) / (16 * Real.log 2)) : ∃ E : ℝ, 109 / 154 < E ∧
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      (volume (exceptional N)).toReal ≤ C * (N : ℝ) ^ (-E) := by
  let Emodel (ξ lam F0 : ℝ) (hh : ℕ) : ℝ :=
    ξ * lam / Real.log 2 - Real.log F0 / (hh * Real.log 2)
  let ξ : ℝ := 1181 / 1000
  let lam : ℝ := 863665 / 1000000
  let η : ℝ := 1 / 10 ^ 9
  let F0 : ℝ := F ξ 16
  let c : ℝ := ξ * (1 - η) * lam
  let A : ℝ := 1 + Real.log (2 * (13 : ℝ)) / Real.log 2
  let E : ℝ := c / Real.log 2 - Real.log F0 / (16 * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF : 1 ≤ F0 := hF_given
  have hc : 0 ≤ c := by norm_num [c, ξ, η, lam]
  have heq : E = Emodel ξ lam F0 16 - (ξ * lam / Real.log 2) * η := by
    dsimp [E, c, Emodel]
    ring
  have he0 := he0_given
  change 109 / 154 + 1 / 10 ^ 6 < Emodel ξ lam F0 16 at he0
  have hratio : ξ * lam / Real.log 2 < 10 := by
    rw [div_lt_iff₀ hlog]
    have hl := Real.log_two_gt_d9
    norm_num [ξ, lam]
    linarith
  have hE : 109 / 154 < E := by
    rw [heq]
    dsimp [η]
    nlinarith
  let D : ℝ := ((1 + ⌊2 * π / η⌋₊ : ℕ) : ℝ) *
    Real.exp (2 * ξ) * Real.exp (ξ * (16 : ℕ))
  refine ⟨E, hE, D * Real.exp (c * A), ?_, ?_⟩
  · dsimp [D]
    positivity
  · intro N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hb := large_Tp_measure215 (η := η) (ξ := ξ) (lam := lam) (by norm_num [η]) (by norm_num [η])
      (by norm_num [ξ]) (by norm_num [lam]) (by norm_num : 0 < 16) (Lpar N 13)
    change (volume (exceptional N)).toReal ≤
      D * (Real.exp (-(c * (Lpar N 13 : ℝ))) * F0 ^ (Lpar N 13 / 16)) at hb
    have hp := exponent_conversion hc hF (by norm_num : 0 < 16)
      (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      (Lpar_ge_log hN (by norm_num : 1 ≤ 13))
      (Lpar_le_log hN (by norm_num : 1 ≤ 13))
    change Real.exp (-(c * (Lpar N 13 : ℝ))) * F0 ^ (Lpar N 13 / 16) ≤
      Real.exp (c * A) * (N : ℝ) ^ (-E) at hp
    have hD : 0 ≤ D := by dsimp [D]; positivity
    exact hb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hD)

/-- P0012 pages 27 and 28. Combine exceptional set decay with
the Vaughan supremum conversion and absorb the logarithmic length. -/
theorem minor_in_from_decay215
    (hdecay : ∃ E : ℝ, 109 / 154 < E ∧
      ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
        (volume (exceptional N)).toReal ≤ C * (N : ℝ) ^ (-E)) : ∃ E : ℝ, 109 / 154 < E ∧
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
      ∀ δ > 0, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
        |minr N w| ≤ C * (N : ℝ) ^ (2 * (263 / 308 + 3 * w) - E + δ) := by
  obtain ⟨E, hE, A, hA, hmeas⟩ := hdecay
  obtain ⟨w0, hw0, hsup⟩ := vaughan_minor_sup215
  refine ⟨E, hE, w0, hw0, ?_⟩
  intro w hw hww δ hδ
  obtain ⟨B, hB, hsupB⟩ := hsup w hw hww
  refine ⟨B ^ 2 * A, ?_⟩
  filter_upwards [hsupB, length_subpower215 hδ, eventually_ge_atTop 1]
    with N hS hL hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi := minor_in_of_measure215 hS
  have hm := hmeas N hN
  apply hi.trans
  calc
    _ ≤ (B * (N : ℝ) ^ (263 / 308 + 3 * w)) ^ 2 *
        (N : ℝ) ^ δ * (A * (N : ℝ) ^ (-E)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (sq_nonneg _)) hm
        (ENNReal.toReal_nonneg) (by positivity)
    _ = (B ^ 2 * A) * (N : ℝ) ^ (2 * (263 / 308 + 3 * w) - E + δ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn.le]
      rw [show (263 / 308 + 3 * w) * (2 : ℕ) = 2 * (263 / 308 + 3 * w) by ring]
      rw [show B ^ 2 * (N : ℝ) ^ (2 * (263 / 308 + 3 * w)) * (N : ℝ) ^ δ *
        (A * (N : ℝ) ^ (-E)) = (B ^ 2 * A) *
          ((N : ℝ) ^ (2 * (263 / 308 + 3 * w)) * (N : ℝ) ^ δ * (N : ℝ) ^ (-E)) by ring]
      rw [← Real.rpow_add hn, ← Real.rpow_add hn]
      congr 2
      ring

/-- LEAF. Paper pages 25 and 26, displays 40 and 41.
The C2 bound uses Liu, Liu and Wang 1999, display 3.9, through the paper's proof.
The C0 bound uses the finite product and telescoping tail of display 40. -/
theorem constants : 66 / 100 ≤ C0 ∧
    LeanLab.HeathBrownPuchta.Lemma8Const.C2 ≤ 22141 / 10000 := by
  exact ⟨c0_bound215, c2_bound215⟩

/-- LEAF. Paper page 20, Lemma 7, used on page 28 at K equal to 13.
The proof uses Gallagher's major arc method and the density inputs of Section 3.
All sufficiently small positive w are allowed. -/
theorem major_estimate : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      Even N → (27895 / 10000 * (1 - 3 * w) - ε) * X N ≤ maj N w := by
  obtain ⟨w0, hw0, hmajor⟩ := major_remainder215
  refine ⟨w0, hw0, ?_⟩
  intro w hw hww
  obtain ⟨r, hr, hmain⟩ := hmajor w hw hww
  exact major_from_remainder215 hw.le r hr hmain

/-- LEAF. Paper page 28, outside the exceptional set, using Lemmas 8 to 10.
Chen's prime pair bound is cited on page 21 and remains an outside input here. -/
theorem minor_out_estimate : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 →
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      |mout N w| ≤ (C9 (78342 / 10000) LeanLab.HeathBrownPuchta.Lemma8Const.C2 C0 w *
        (863665 / 1000000) ^ (13 - 2) + ε) * X N := by
  have hc0 : 0 < C0 := by linarith [show (66 / 100 : ℝ) ≤ C0 from c0_bound215]
  obtain ⟨w0, hw0, hmean⟩ := minor_mean_square215
  refine ⟨w0, hw0, ?_⟩
  intro w hw hww
  simpa only [X] using
    (lemma9_out_of_J (K := 13) (lam := (863665 / 1000000 : ℝ))
      (C0 := C0) (C1 := (78342 / 10000 : ℝ))
      (C2 := LeanLab.HeathBrownPuchta.Lemma8Const.C2) (w := w)
      (mout := fun N => mout N w)
      (Jm := fun N => ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w,
        ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2)
      (L := fun N => Lpar N 13) hc0 (by norm_num)
      (Filter.Eventually.of_forall fun N => mout_le_mean_square215 N w)
      (hmean w hw hww))

/-- P0012 page 25 display 40. The odd prime product is multipliable,
independently of the finite numerical lower bound. -/
theorem c0_multipliable215 : Multipliable (fun p : ℕ =>
    if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let GG (n : ℕ) : ℝ :=
    if n.Prime ∧ 2 < n then 1 / ((n : ℝ) - 1) ^ 2 else 0

  have GG_nonneg (n : ℕ) : 0 ≤ GG n := by
    unfold GG
    split_ifs with h
    · have h3n : 3 ≤ n := by
        have := h.1.two_le
        omega
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3n
      exact div_nonneg zero_le_one (by nlinarith)
    · exact le_rfl

  /- `Σ (n+1)⁻²` converges, so `Σ GG` converges as well. -/
  have summable_GG : Summable GG := by
    rw [← summable_nat_add_iff 2]
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ 2) :=
        (summable_one_div_nat_pow (p := 2)).2 (by norm_num)
      have h3 := (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ)) ^ 2) 1).2 h2
      simpa only [Nat.cast_add, Nat.cast_one] using h3
    refine Summable.of_nonneg_of_le (fun n => GG_nonneg (n + 2)) (fun n => ?_) hbase
    unfold GG
    split_ifs with h
    · have e : (((n + 2 : ℕ)) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
      rw [e]
    · exact div_nonneg zero_le_one (sq_nonneg _)

  have hsum : Summable (fun n : ℕ => -GG n) := summable_GG.neg
  have hmult : Multipliable (fun n : ℕ => 1 - GG n) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum
  convert hmult using 1
  funext n
  dsimp [GG]
  split_ifs <;> ring

end LeanLab.HeathBrownPuchta.Decomp130
