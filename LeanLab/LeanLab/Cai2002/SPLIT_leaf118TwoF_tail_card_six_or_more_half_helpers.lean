import Mathlib

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

lemma six_Ioo_indicator (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a < x ∧ x < b then f x else 0) = ∫ x in a..b, f x := by
  have hfun : (fun x : ℝ => if a < x ∧ x < b then f x else 0) = (Set.Ioo a b).indicator f := by
    ext x
    by_cases h : a < x ∧ x < b <;> simp [Set.indicator, Set.mem_Ioo, h]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma six_integral_comb_Ioo {L U A : ℝ} (hL : 0 < L) (hLU : L < U) (hUA : U < A) :
    (∫ x : ℝ, if L < x ∧ x < U then (3 * (x * (A - x))⁻¹ - (x ^ 2)⁻¹) else 0) =
      (3 / A) * Real.log (U * (A - L) / (L * (A - U))) + U⁻¹ - L⁻¹ := by
  have hA : 0 < A := by linarith
  rw [six_Ioo_indicator L U (fun x : ℝ => 3 * (x * (A - x))⁻¹ - (x ^ 2)⁻¹) hLU.le]
  let F : ℝ → ℝ := fun y => (3 / A) * (Real.log y - Real.log (A - y)) + 1 / y
  have hderiv : ∀ x ∈ Set.uIcc L U, HasDerivAt F (3 * (x * (A - x))⁻¹ - (x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hLU.le] at hx
    have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
    have hAx : A - x ≠ 0 := by nlinarith [hx.2, hUA]
    have h1 : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log hx0
    have h2 : HasDerivAt (fun y : ℝ => Real.log (A - y)) (1 / (A - x) * (-1)) x := by
      have hsub : HasDerivAt (fun y : ℝ => A - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub A
      have := hsub.log hAx
      convert this using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => (1 : ℝ) / y) (-1 / x ^ 2) x := by
      have := (hasDerivAt_id x).inv hx0
      convert this using 1
      · ext y; simp [one_div]
      · simp [id_eq, hx0]
    have hF : HasDerivAt F (3 / (x * (A - x)) - 1 / x ^ 2) x := by
      have h := ((h1.sub h2).const_mul (3 / A)).add h3
      convert h using 1
      field_simp [hA.ne', hx0, hAx]
      ring
    convert hF using 1
    simp [div_eq_mul_inv]
  have hint : IntervalIntegrable (fun x : ℝ => 3 * (x * (A - x))⁻¹ - (x ^ 2)⁻¹) MeasureTheory.volume L U := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hLU.le]
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
      have hAx : A - x ≠ 0 := by nlinarith [hx.2, hUA]
      exact mul_ne_zero hx0 hAx
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
      exact pow_ne_zero 2 hx0
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp only [F]
  have hU0 : U ≠ 0 := by linarith
  have hL0 : L ≠ 0 := by linarith
  have hAU : A - U ≠ 0 := by linarith
  have hAL : A - L ≠ 0 := by linarith
  have hlogeq : Real.log U - Real.log (A - U) - Real.log L + Real.log (A - L)
      = Real.log (U * (A - L) / (L * (A - U))) := by
    have hpos1 : 0 < U / (A - U) := div_pos (by linarith) (by linarith)
    have hpos2 : 0 < L / (A - L) := div_pos (by linarith) (by linarith)
    have h1 : Real.log U - Real.log (A - U) = Real.log (U / (A - U)) :=
      (Real.log_div hU0 hAU).symm
    have h2 : Real.log L - Real.log (A - L) = Real.log (L / (A - L)) :=
      (Real.log_div hL0 hAL).symm
    have hre : Real.log (U / (A - U)) - Real.log L + Real.log (A - L)
        = Real.log (U / (A - U)) - (Real.log L - Real.log (A - L)) := by ring
    rw [h1, hre, h2, ← Real.log_div hpos1.ne' hpos2.ne']
    congr 1
    field_simp [hU0, hL0, hAU, hAL]
  have hmain : 3 / A * (Real.log U - Real.log (A - U)) + 1 / U -
        (3 / A * (Real.log L - Real.log (A - L)) + 1 / L) =
      (3 / A) * (Real.log U - Real.log (A - U) - Real.log L + Real.log (A - L))
        + (U⁻¹ - L⁻¹) := by ring
  rw [hmain, hlogeq]
  field_simp [hA.ne', hU0, hL0]
  ring

/-- The t6 integral (the second-innermost variable of the cardinality-six model integrand) in
closed form. -/
lemma six_inner_t6_eq (t1 t2 t3 t4 t5 : ℝ) :
    (∫ t6 : ℝ, if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0)
    = if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
        3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4) / 5 < t5 then
        (t1 * t2 * t3 * t4)⁻¹ *
          (3 / (t5 * (1 - t1 - t2 - t3 - t4 - t5)) *
              Real.log (3 * t5 / (1 - t1 - t2 - t3 - t4 - 2 * t5)) +
            1 / t5 ^ 2 - 4 / (t5 * (1 - t1 - t2 - t3 - t4 - t5))) else 0 := by
  by_cases hbase : 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1
  · obtain ⟨h50, h54, h43, h32, h21, h1h, h13, h123, h1234⟩ := hbase
    have h40 : 0 < t4 := by linarith
    have h30 : 0 < t3 := by linarith
    have h20 : 0 < t2 := by linarith
    have h10 : 0 < t1 := by linarith
    set P : ℝ := 1 - t1 - t2 - t3 - t4 with hPdef
    set A : ℝ := P - t5 with hAdef
    have hPpos : 0 < P := by rw [hPdef]; linarith
    have hApos : 0 < A := by rw [hAdef]; linarith
    have hA4 : 0 < A / 4 := by positivity
    have hAeq : ∀ f : ℝ, 1 - t1 - t2 - t3 - t4 - t5 - f = A - f := by
      intro f; rw [hAdef, hPdef]
    have hcond : ∀ f : ℝ, (0 < f ∧ f < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - f) / 3 < f) ↔ (A / 4 < f ∧ f < t5) := by
      intro f
      constructor
      · rintro ⟨_, hf5, _, _, _, _, _, _, _, _, hLf⟩
        refine ⟨?_, hf5⟩
        rw [hAeq f] at hLf
        linarith
      · rintro ⟨hAf, hf5⟩
        refine ⟨?_, hf5, h54, h43, h32, h21, h1h, h13, h123, h1234, ?_⟩
        · linarith
        · rw [hAeq f]
          linarith
    have hfun : (fun f : ℝ => if 0 < f ∧ f < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - f) / 3 < f then
          (t1 * t2 * t3 * t4 * t5 * f)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - f) / 3)⁻¹ - f⁻¹) else 0)
        = fun f : ℝ => if A / 4 < f ∧ f < t5 then
            (t1 * t2 * t3 * t4 * t5)⁻¹ * (3 * (f * (A - f))⁻¹ - (f ^ 2)⁻¹) else 0 := by
      funext f
      by_cases hf : A / 4 < f ∧ f < t5
      · rw [if_pos ((hcond f).mpr hf), if_pos hf]
        have hf0 : f ≠ 0 := by nlinarith [hf.1, hA4]
        have hAf : A - f ≠ 0 := by nlinarith [hf.2, hApos]
        have h1 : ((1 - t1 - t2 - t3 - t4 - t5 - f) / 3)⁻¹ = 3 * (A - f)⁻¹ := by
          rw [hAeq f]; field_simp [hAf]
          try ring
        have h2 : (t1 * t2 * t3 * t4 * t5 * f)⁻¹ = (t1 * t2 * t3 * t4 * t5)⁻¹ * f⁻¹ := by
          rw [mul_inv (t1 * t2 * t3 * t4 * t5) f]
        rw [h1, h2]
        field_simp [h10.ne', h20.ne', h30.ne', h40.ne', h50.ne', hf0, hAf]
        try ring
      · rw [if_neg (fun h => hf ((hcond f).mp h)), if_neg hf]
    rw [hfun]
    have hfactor : (∫ f : ℝ, if A / 4 < f ∧ f < t5 then
          (t1 * t2 * t3 * t4 * t5)⁻¹ * (3 * (f * (A - f))⁻¹ - (f ^ 2)⁻¹) else 0)
        = (t1 * t2 * t3 * t4 * t5)⁻¹ *
            (∫ f : ℝ, if A / 4 < f ∧ f < t5 then
              (3 * (f * (A - f))⁻¹ - (f ^ 2)⁻¹) else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with f
      by_cases hf : A / 4 < f ∧ f < t5 <;> simp [hf]
    rw [hfactor]
    by_cases hP5 : P / 5 < t5
    · have hA4t5 : A / 4 < t5 := by
        rw [hAdef]
        rw [hPdef] at hP5
        linarith
      have ht5A : t5 < A := by
        rw [hAdef, hPdef]
        linarith
      have hPA : 1 - t1 - t2 - t3 - t4 - t5 = A := by
        rw [hAdef, hPdef]
      have hPA2 : 1 - t1 - t2 - t3 - t4 - 2 * t5 = A - t5 := by
        rw [hAdef, hPdef]; ring
      have hP2 : P - 2 * t5 = A - t5 := by
        rw [hAdef]; ring
      have hcomb := six_integral_comb_Ioo hA4 hA4t5 ht5A
      rw [hcomb]
      have hlogarg : t5 * (A - A / 4) / (A / 4 * (A - t5)) =
          3 * t5 / (1 - t1 - t2 - t3 - t4 - 2 * t5) := by
        rw [hPA2]
        have hAt5ne : A - t5 ≠ 0 := by linarith
        field_simp [h50.ne', hApos.ne', hAt5ne]
        ring
      rw [hlogarg]
      rw [if_pos ⟨h50, h54, h43, h32, h21, h1h, h13, h123, h1234, hP5⟩]
      rw [hPA2]
      have hC : (t1 * t2 * t3 * t4 * t5)⁻¹ = (t1 * t2 * t3 * t4)⁻¹ * t5⁻¹ := by
        rw [mul_inv]
      rw [hC]
      have hA4inv : (A / 4)⁻¹ = 4 / A := by field_simp
      rw [hA4inv]
      have hAne : A ≠ 0 := hApos.ne'
      have hAt5 : A - t5 ≠ 0 := by linarith
      have h5ne : t5 ≠ 0 := h50.ne'
      field_simp [hAne, h5ne, hAt5]
    · have hout : ¬ (A / 4 < t5) := by
        intro h
        rw [hAdef] at h
        apply hP5
        linarith
      have hzero : (fun f : ℝ => if A / 4 < f ∧ f < t5 then
          (3 * (f * (A - f))⁻¹ - (f ^ 2)⁻¹) else 0) = fun _ : ℝ => 0 := by
        funext f
        rw [if_neg (fun h => hout (lt_trans h.1 h.2))]
      rw [hzero, MeasureTheory.integral_zero, mul_zero]
      rw [if_neg (fun h => hP5 h.2.2.2.2.2.2.2.2.2)]
  · have hzero : (fun f : ℝ => if 0 < f ∧ f < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - f) / 3 < f then
          (t1 * t2 * t3 * t4 * t5 * f)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - f) / 3)⁻¹ - f⁻¹) else 0) = fun _ : ℝ => 0 := by
      funext f
      rw [if_neg]
      intro h
      exact hbase ⟨by linarith [h.1, h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    exact hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

lemma six_h_le_P6 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z)) + 1 / (1 + z) ^ 2
        - 2 / ((2 - z) * (1 + z))
      ≤ 3 / 2 * z ^ 2 - 7 / 4 * z ^ 3 + 25 / 8 * z ^ 4 - 291 / 80 * z ^ 5
        + 781 / 160 * z ^ 6 := by
  have hzlt : z < 1 := by linarith
  have hlog0 := Real.log_div_le_sum_range_add hz0 hzlt 3
  have hsum : (∑ i ∈ Finset.range 3, z ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      z + z ^ 3 / 3 + z ^ 5 / 5 := by norm_num [Finset.sum_range_succ]
  rw [hsum] at hlog0
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  have hlog : Real.log ((1 + z) / (1 - z)) ≤
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (1 - z ^ 2)) := by linarith
  have hpos2 : 0 < 2 - z := by linarith
  have hpos1 : 0 < 1 + z := by linarith
  have hcoef : 0 ≤ 3 / (2 * (2 - z) * (1 + z)) := by positivity
  have hstep : 3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z)) ≤
      3 / (2 * (2 - z) * (1 + z)) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (1 - z ^ 2))) :=
    mul_le_mul_of_nonneg_left hlog hcoef
  have hQ : 0 ≤ 781 * z ^ 3 - 1363 * z ^ 2 - 1261 * z + 1363 := by
    nlinarith [sq_nonneg (z - 1 / 2), mul_nonneg hz0 (sq_nonneg (z - 1 / 2))]
  have hdiff : (3 / 2 * z ^ 2 - 7 / 4 * z ^ 3 + 25 / 8 * z ^ 4 - 291 / 80 * z ^ 5
        + 781 / 160 * z ^ 6) -
      (3 / (2 * (2 - z) * (1 + z)) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (1 - z ^ 2)))
        + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))) =
      7 * z ^ 7 * (781 * z ^ 3 - 1363 * z ^ 2 - 1261 * z + 1363) /
        (1120 * (2 - z) * (1 - z) * (1 + z) ^ 2) := by
    field_simp [hpos2.ne', hpos1.ne', hzlt.ne', h1z2.ne']
    ring
  have hposden : 0 ≤ 7 * z ^ 7 * (781 * z ^ 3 - 1363 * z ^ 2 - 1261 * z + 1363) /
        (1120 * (2 - z) * (1 - z) * (1 + z) ^ 2) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz0 7)) hQ
    · positivity
  have : 0 ≤ (3 / 2 * z ^ 2 - 7 / 4 * z ^ 3 + 25 / 8 * z ^ 4 - 291 / 80 * z ^ 5
        + 781 / 160 * z ^ 6) -
      (3 / (2 * (2 - z) * (1 + z)) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (1 - z ^ 2)))
        + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))) := by rw [hdiff]; exact hposden
  linarith

lemma six_J_le_P6 {P e : ℝ} (hP : 0 < P) (he0 : P / 5 ≤ e) (he1 : e ≤ P / 3) :
    3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
        - 4 / (e * (P - e))
      ≤ 36 / (P + e) ^ 2 *
        (3 / 2 * ((5 * e - P) / (P + e)) ^ 2 - 7 / 4 * ((5 * e - P) / (P + e)) ^ 3
          + 25 / 8 * ((5 * e - P) / (P + e)) ^ 4 - 291 / 80 * ((5 * e - P) / (P + e)) ^ 5
          + 781 / 160 * ((5 * e - P) / (P + e)) ^ 6) := by
  set z : ℝ := (5 * e - P) / (P + e) with hzdef
  have hepos : 0 < e := by linarith
  have hPme : 0 < P - e := by linarith
  have hP2e : 0 < P - 2 * e := by linarith
  have hPe : 0 < P + e := by linarith
  have hz0 : 0 ≤ z := by
    rw [hzdef]; apply div_nonneg <;> linarith
  have hz1 : z ≤ 1 / 2 := by
    rw [hzdef, div_le_iff₀ hPe]; linarith
  have h1pz : 1 + z = 6 * e / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have h1mz : 1 - z = 2 * (P - 2 * e) / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have h2mz : 2 - z = 3 * (P - e) / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have hzlog : (1 + z) / (1 - z) = 3 * e / (P - 2 * e) := by
    rw [h1pz, h1mz]
    field_simp [hPe.ne', hP2e.ne']
    ring
  have hJe : 3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
        - 4 / (e * (P - e)) =
      36 / (P + e) ^ 2 *
        (3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z)) + 1 / (1 + z) ^ 2
          - 2 / ((2 - z) * (1 + z))) := by
    rw [hzlog, h2mz, h1pz]
    field_simp [hP.ne', hepos.ne', hPme.ne', hP2e.ne', hPe.ne']
    ring
  rw [hJe]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact six_h_le_P6 hz0 hz1

lemma six_Q6_hasDerivAt (z : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 3 / 2 - 7 * y ^ 4 / 16 + 5 * y ^ 5 / 8 - 97 * y ^ 6 / 160
        + 781 * y ^ 7 / 1120)
      (3 / 2 * z ^ 2 - 7 / 4 * z ^ 3 + 25 / 8 * z ^ 4 - 291 / 80 * z ^ 5 + 781 / 160 * z ^ 6) z := by
  have h3 := (hasDerivAt_pow 3 z).div_const 2
  have h4 := ((hasDerivAt_pow 4 z).const_mul 7).div_const 16
  have h5 := ((hasDerivAt_pow 5 z).const_mul 5).div_const 8
  have h6 := ((hasDerivAt_pow 6 z).const_mul 97).div_const 160
  have h7 := ((hasDerivAt_pow 7 z).const_mul 781).div_const 1120
  convert ((h3.sub h4).add h5).sub h6 |>.add h7 using 1
  ring

lemma six_e_deriv {P : ℝ} (hP : 0 < P) {x : ℝ} (hx : P / 5 ≤ x) (hx2 : x ≤ P / 3) :
    HasDerivAt (fun e : ℝ => (6 / P) * (((5 * e - P) / (P + e)) ^ 3 / 2
        - 7 * ((5 * e - P) / (P + e)) ^ 4 / 16 + 5 * ((5 * e - P) / (P + e)) ^ 5 / 8
        - 97 * ((5 * e - P) / (P + e)) ^ 6 / 160
        + 781 * ((5 * e - P) / (P + e)) ^ 7 / 1120))
      (36 / (P + x) ^ 2 * (3 / 2 * ((5 * x - P) / (P + x)) ^ 2
        - 7 / 4 * ((5 * x - P) / (P + x)) ^ 3 + 25 / 8 * ((5 * x - P) / (P + x)) ^ 4
        - 291 / 80 * ((5 * x - P) / (P + x)) ^ 5
        + 781 / 160 * ((5 * x - P) / (P + x)) ^ 6)) x := by
  have hxpos : 0 < x := by linarith
  have hPx : P + x ≠ 0 := by linarith
  have hnum : HasDerivAt (fun e : ℝ => 5 * e - P) 5 x := by
    simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).sub_const P
  have hden : HasDerivAt (fun e : ℝ => P + e) 1 x := by
    simpa using (hasDerivAt_id x).const_add P
  have hz : HasDerivAt (fun e : ℝ => (5 * e - P) / (P + e)) (6 * P / (P + x) ^ 2) x := by
    have h := hnum.div hden hPx
    convert h using 1
    field_simp [hPx]
    ring
  have hQ := (six_Q6_hasDerivAt ((5 * x - P) / (P + x))).comp x hz
  have hmul := hQ.const_mul (6 / P)
  simp only [Function.comp] at hmul
  convert hmul using 1
  field_simp [hP.ne', hPx]
  ring

lemma six_e_integral_le {P u : ℝ} (hP : 0 < P) (hu0 : P / 5 ≤ u) (hu1 : u ≤ P / 3) :
    (∫ e : ℝ, if P / 5 < e ∧ e < u then
        3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
          - 4 / (e * (P - e)) else 0)
      ≤ (6 / P) * (((5 * u - P) / (P + u)) ^ 3 / 2 - 7 * ((5 * u - P) / (P + u)) ^ 4 / 16
          + 5 * ((5 * u - P) / (P + u)) ^ 5 / 8
          - 97 * ((5 * u - P) / (P + u)) ^ 6 / 160
          + 781 * ((5 * u - P) / (P + u)) ^ 7 / 1120) := by
  let J : ℝ → ℝ := fun e => 3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
    - 4 / (e * (P - e))
  let Q : ℝ → ℝ := fun e => (6 / P) * (((5 * e - P) / (P + e)) ^ 3 / 2
      - 7 * ((5 * e - P) / (P + e)) ^ 4 / 16 + 5 * ((5 * e - P) / (P + e)) ^ 5 / 8
      - 97 * ((5 * e - P) / (P + e)) ^ 6 / 160
      + 781 * ((5 * e - P) / (P + e)) ^ 7 / 1120)
  let D : ℝ → ℝ := fun x => 36 / (P + x) ^ 2 * (3 / 2 * ((5 * x - P) / (P + x)) ^ 2
        - 7 / 4 * ((5 * x - P) / (P + x)) ^ 3 + 25 / 8 * ((5 * x - P) / (P + x)) ^ 4
        - 291 / 80 * ((5 * x - P) / (P + x)) ^ 5 + 781 / 160 * ((5 * x - P) / (P + x)) ^ 6)
  have hrew : (∫ e : ℝ, if P / 5 < e ∧ e < u then J e else 0) = ∫ e in (P / 5)..u, J e := by
    rw [six_Ioo_indicator (P / 5) u J hu0]
  change (∫ e : ℝ, if P / 5 < e ∧ e < u then J e else 0) ≤ Q u
  rw [hrew]
  have hderiv : ∀ x ∈ Set.uIcc (P / 5) u, HasDerivAt Q (D x) x := by
    intro x hx
    rw [Set.uIcc_of_le hu0] at hx
    exact six_e_deriv hP hx.1 (le_trans hx.2 hu1)
  have hJcont : ContinuousOn J (Set.Icc (P / 5) u) := by
    simp only [J]
    apply ContinuousOn.sub
    · apply ContinuousOn.add
      · apply ContinuousOn.mul
        · apply ContinuousOn.div continuousOn_const (by fun_prop)
          intro x hx
          have hx0 : 0 < x := by linarith [hx.1]
          have hPx : P - x ≠ 0 := by linarith [hx.1, hx.2, hu0, hu1]
          exact mul_ne_zero hx0.ne' hPx
        · apply ContinuousOn.log
          · apply ContinuousOn.div (by fun_prop) (by fun_prop)
            intro x hx
            have hP2x : 0 < P - 2 * x := by linarith [hx.2, hu1]
            exact hP2x.ne'
          · intro x hx
            have hx0 : 0 < x := by linarith [hx.1]
            have hP2x : 0 < P - 2 * x := by linarith [hx.2, hu1]
            exact div_ne_zero (mul_ne_zero (by norm_num) hx0.ne') hP2x.ne'
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        exact pow_ne_zero 2 hx0.ne'
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hPx : P - x ≠ 0 := by linarith [hx.1, hx.2, hu0, hu1]
      exact mul_ne_zero hx0.ne' hPx
  have hDcont : ContinuousOn D (Set.Icc (P / 5) u) := by
    simp only [D]
    apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      have hPx : P + x ≠ 0 := by linarith [hx.1]
      exact pow_ne_zero 2 hPx
    · have hzc : ContinuousOn (fun x : ℝ => (5 * x - P) / (P + x)) (Set.Icc (P / 5) u) := by
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx
        linarith [hx.1]
      have h2 := hzc.pow 2
      have h3 := hzc.pow 3
      have h4 := hzc.pow 4
      have h5 := hzc.pow 5
      have h6 := hzc.pow 6
      exact ((((h2.const_mul (3 / 2)).sub (h3.const_mul (7 / 4))).add (h4.const_mul (25 / 8))).sub
        (h5.const_mul (291 / 80))).add (h6.const_mul (781 / 160))
  have hJcont' : ContinuousOn J (Set.uIcc (P / 5) u) := by
    rwa [Set.uIcc_of_le hu0]
  have hDcont' : ContinuousOn D (Set.uIcc (P / 5) u) := by
    rwa [Set.uIcc_of_le hu0]
  have hintJ : IntervalIntegrable J MeasureTheory.volume (P / 5) u := hJcont'.intervalIntegrable
  have hintD : IntervalIntegrable D MeasureTheory.volume (P / 5) u := hDcont'.intervalIntegrable
  have hmono : (∫ e in (P / 5)..u, J e) ≤ ∫ x in (P / 5)..u, D x := by
    apply intervalIntegral.integral_mono_on hu0 hintJ hintD
    intro x hx
    exact six_J_le_P6 hP hx.1 (le_trans hx.2 hu1)
  refine hmono.trans ?_
  have hftc : (∫ x in (P / 5)..u, D x) = Q u - Q (P / 5) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintD
  rw [hftc]
  have hQ0 : Q (P / 5) = 0 := by
    simp only [Q]
    have h5 : 5 * (P / 5) - P = 0 := by ring
    rw [h5]
    simp
  rw [hQ0, sub_zero]

lemma six_Q6_nonneg { z : ℝ } (hx0 : (0) ≤ z) (hx1 : z ≤ (1/2)) :
    0 ≤ 781*z^7/1120 - 97*z^6/160 + 5*z^5/8 - 7*z^4/16 + z^3/2 := by
  have hl : 0 ≤ z - (0) := by linarith
  have hu : 0 ≤ (1/2) - z := by linarith
  have hid : (781*z^7/1120 - 97*z^6/160 + 5*z^5/8 - 7*z^4/16 + z^3/2) = (8) * (z - (0))^(3) * ((1/2) - z)^(4) + (57/2) * (z - (0))^(4) * ((1/2) - z)^(3) + (40) * (z - (0))^(5) * ((1/2) - z)^(2) + (2023/80) * (z - (0))^(6) * ((1/2) - z)^(1) + (7263/1120) * (z - (0))^(7) * ((1/2) - z)^(0) := by ring
  rw [hid]
  positivity

lemma six_R_nonneg { z : ℝ } (hx0 : (0) ≤ z) (hx1 : z ≤ (1/2)) :
    0 ≤ 21087*z^10/112000 - 348203*z^9/604800 + 657887*z^8/537600 - 2617*z^7/2100 + 7751*z^6/5760 - 683*z^5/600 + 9*z^4/10 := by
  have hl : 0 ≤ z - (0) := by linarith
  have hu : 0 ≤ (1/2) - z := by linarith
  have hid : (21087*z^10/112000 - 348203*z^9/604800 + 657887*z^8/537600 - 2617*z^7/2100 + 7751*z^6/5760 - 683*z^5/600 + 9*z^4/10) = (288/5) * (z - (0))^(4) * ((1/2) - z)^(6) + (23188/75) * (z - (0))^(5) * ((1/2) - z)^(5) + (253223/360) * (z - (0))^(6) * ((1/2) - z)^(4) + (2721241/3150) * (z - (0))^(7) * ((1/2) - z)^(3) + (3246583/5376) * (z - (0))^(8) * ((1/2) - z)^(2) + (138087233/604800) * (z - (0))^(9) * ((1/2) - z)^(1) + (221756993/6048000) * (z - (0))^(10) * ((1/2) - z)^(0) := by ring
  rw [hid]
  positivity

lemma six_D2_valid { z : ℝ } (hx0 : (0) ≤ z) (hx1 : z ≤ (1/2)) :
    0 ≤ -3*z^4/40 + 953*z^3/2160 - 421*z^2/1080 + 203*z/2160 := by
  have hl : 0 ≤ z - (0) := by linarith
  have hu : 0 ≤ (1/2) - z := by linarith
  have hid : (-3*z^4/40 + 953*z^3/2160 - 421*z^2/1080 + 203*z/2160) = (203/270) * (z - (0))^(1) * ((1/2) - z)^(3) + (94/135) * (z - (0))^(2) * ((1/2) - z)^(2) + (7/360) * (z - (0))^(3) * ((1/2) - z)^(1) := by ring
  rw [hid]
  positivity

lemma six_PJA_nonneg { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1/4)) :
    0 ≤ 44093*q^3/10000 - 4079*q^2/10000 + 87*q/5000 + 1/5000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1/4) - q := by linarith
  have hid : (44093*q^3/10000 - 4079*q^2/10000 + 87*q/5000 + 1/5000) = (2048/625) * (q - (0))^(0) * ((1/4) - q)^(7) + (11776/125) * (q - (0))^(1) * ((1/4) - q)^(6) + (49216/625) * (q - (0))^(2) * ((1/4) - q)^(5) + (140048/625) * (q - (0))^(3) * ((1/4) - q)^(4) + (1173952/625) * (q - (0))^(4) * ((1/4) - q)^(3) + (2333536/625) * (q - (0))^(5) * ((1/4) - q)^(2) + (1798272/625) * (q - (0))^(6) * ((1/4) - q)^(1) + (491024/625) * (q - (0))^(7) * ((1/4) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_PJB_nonneg { q : ℝ } (hx0 : (1/4) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ -1913*q^4/5000 + 13019*q^3/10000 - 1126*q^2/625 + 6583*q/5000 - 1867/10000 := by
  have hl : 0 ≤ q - (1/4) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (-1913*q^4/5000 + 13019*q^3/10000 - 1126*q^2/625 + 6583*q/5000 - 1867/10000) = (62333/405000) * (q - (1/4))^(0) * ((1) - q)^(4) + (429943/202500) * (q - (1/4))^(1) * ((1) - q)^(3) + (62843/16875) * (q - (1/4))^(2) * ((1) - q)^(2) + (29564/10125) * (q - (1/4))^(3) * ((1) - q)^(1) + (39616/50625) * (q - (1/4))^(4) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_Dk_pos { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ 1219*q^4/10000 - 3571*q^3/10000 + 4313*q^2/10000 - 188*q/625 + 1431/10000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (1219*q^4/10000 - 3571*q^3/10000 + 4313*q^2/10000 - 188*q/625 + 1431/10000) = (1431/10000) * (q - (0))^(0) * ((1) - q)^(4) + (679/2500) * (q - (0))^(1) * ((1) - q)^(3) + (31/80) * (q - (0))^(2) * ((1) - q)^(2) + (351/2000) * (q - (0))^(3) * ((1) - q)^(1) + (24/625) * (q - (0))^(4) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_PJA_ineq { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1/4)) :
    0 ≤ -337392*q^10/875 + 2785624*q^9/4725 - 657887*q^8/1050 + 167488*q^7/525 - 7751*q^6/45 + 5464*q^5/75 - 99907*q^4/5000 + 7187*q^3/2000 - 3731*q^2/10000 + 89*q/5000 + 1/5000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1/4) - q := by linarith
  have hid : (-337392*q^10/875 + 2785624*q^9/4725 - 657887*q^8/1050 + 167488*q^7/525 - 7751*q^6/45 + 5464*q^5/75 - 99907*q^4/5000 + 7187*q^3/2000 - 3731*q^2/10000 + 89*q/5000 + 1/5000) = (131072/625) * (q - (0))^(0) * ((1/4) - q)^(10) + (4227072/625) * (q - (0))^(1) * ((1/4) - q)^(9) + (16863232/625) * (q - (0))^(2) * ((1/4) - q)^(8) + (35257344/625) * (q - (0))^(3) * ((1/4) - q)^(7) + (51027456/625) * (q - (0))^(4) * ((1/4) - q)^(6) + (171440128/1875) * (q - (0))^(5) * ((1/4) - q)^(5) + (462864128/5625) * (q - (0))^(6) * ((1/4) - q)^(4) + (2428583936/39375) * (q - (0))^(7) * ((1/4) - q)^(3) + (448780744/13125) * (q - (0))^(8) * ((1/4) - q)^(2) + (1150659184/118125) * (q - (0))^(9) * ((1/4) - q)^(1) + (38859736/118125) * (q - (0))^(10) * ((1/4) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_PJB_ineq { q : ℝ } (hx0 : (1/4) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ -53564*q^8/125 - 6636*q^7/5 + 25809*q^6/25 + 528962*q^5/125 - 273924*q^4/125 - 1027486718947*q^3/193536000 + 37267396441*q^2/6451200 - 32541266719*q/16128000 + 11598970921/48384000 := by
  have hl : 0 ≤ q - (1/4) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (-53564*q^8/125 - 6636*q^7/5 + 25809*q^6/25 + 528962*q^5/125 - 273924*q^4/125 - 1027486718947*q^3/193536000 + 37267396441*q^2/6451200 - 32541266719*q/16128000 + 11598970921/48384000) = (45434853376/66430125) * (q - (1/4))^(0) * ((1) - q)^(15) + (5471240192/13286025) * (q - (1/4))^(1) * ((1) - q)^(14) + (802532429824/199290375) * (q - (1/4))^(2) * ((1) - q)^(13) + (88641258053632/502211745) * (q - (1/4))^(3) * ((1) - q)^(12) + (4589116432635904/4185097875) * (q - (1/4))^(4) * ((1) - q)^(11) + (13690460285968384/4185097875) * (q - (1/4))^(5) * ((1) - q)^(10) + (71917413864349696/12555293625) * (q - (1/4))^(6) * ((1) - q)^(9) + (8694436745887744/1395032625) * (q - (1/4))^(7) * ((1) - q)^(8) + (5899489379141632/1395032625) * (q - (1/4))^(8) * ((1) - q)^(7) + (1136068635803648/597871125) * (q - (1/4))^(9) * ((1) - q)^(6) + (1400685303525376/1395032625) * (q - (1/4))^(10) * ((1) - q)^(5) + (1289242354540544/1395032625) * (q - (1/4))^(11) * ((1) - q)^(4) + (8088861129570304/12555293625) * (q - (1/4))^(12) * ((1) - q)^(3) + (996227269697536/4185097875) * (q - (1/4))^(13) * ((1) - q)^(2) + (154616946982912/4185097875) * (q - (1/4))^(14) * ((1) - q)^(1) + (6376311095296/12555293625) * (q - (1/4))^(15) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_Dk_ineq { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ 1219*q^6/2500 + 261*q^5/500 - 31351*q^4/10000 + 31979*q^3/10000 - 12213*q^2/10000 + 23*q/125 + 17/10000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (1219*q^6/2500 + 261*q^5/500 - 31351*q^4/10000 + 31979*q^3/10000 - 12213*q^2/10000 + 23*q/125 + 17/10000) = (17/10000) * (q - (0))^(0) * ((1) - q)^(10) + (201/1000) * (q - (0))^(1) * ((1) - q)^(9) + (639/1250) * (q - (0))^(2) * ((1) - q)^(8) + (511/2000) * (q - (0))^(3) * ((1) - q)^(7) + (2167/2500) * (q - (0))^(4) * ((1) - q)^(6) + (40869/10000) * (q - (0))^(5) * ((1) - q)^(5) + (15119/2500) * (q - (0))^(6) * ((1) - q)^(4) + (36621/10000) * (q - (0))^(7) * ((1) - q)^(3) + (7791/10000) * (q - (0))^(8) * ((1) - q)^(2) + (377/10000) * (q - (0))^(9) * ((1) - q)^(1) + (23/625) * (q - (0))^(10) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_KA_le { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1/4)) :
    0 ≤ -53749367*q^9/300000000 + 492257513*q^8/800000000 - 90008057*q^7/100000000 + 29497813*q^6/37500000 - 48557369*q^5/100000000 + 6596259*q^4/100000000 - 118481*q^3/25000000 + 28902660849493*q^2/1146880000000000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1/4) - q := by linarith
  have hid : (-53749367*q^9/300000000 + 492257513*q^8/800000000 - 90008057*q^7/100000000 + 29497813*q^6/37500000 - 48557369*q^5/100000000 + 6596259*q^4/100000000 - 118481*q^3/25000000 + 28902660849493*q^2/1146880000000000) = (28902660849493/70000000000) * (q - (0))^(2) * ((1/4) - q)^(7) + (28708541579093/10000000000) * (q - (0))^(3) * ((1/4) - q)^(6) + (86218723847679/10000000000) * (q - (0))^(4) * ((1/4) - q)^(5) + (28747146230613/2000000000) * (q - (0))^(5) * ((1/4) - q)^(4) + (85749985687039/6000000000) * (q - (0))^(6) * ((1/4) - q)^(3) + (84458625964479/10000000000) * (q - (0))^(7) * ((1/4) - q)^(2) + (27389830368343/10000000000) * (q - (0))^(8) * ((1/4) - q)^(1) + (26246207648343/70000000000) * (q - (0))^(9) * ((1/4) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_KB_le { q : ℝ } (hx0 : (1/4) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ 6995841*q^10/625000000 - 134001389*q^9/1500000000 + 1334611271*q^8/4000000000 - 2748550841*q^7/3500000000 + 234637717*q^6/187500000 - 222651561323*q^5/160000000000 + 142220687707*q^4/128000000000 - 60470625041*q^3/96000000000 + 247084170461013*q^2/1146880000000000 - 906305247*q/32000000000 + 5657782702849/3440640000000000 := by
  have hl : 0 ≤ q - (1/4) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (6995841*q^10/625000000 - 134001389*q^9/1500000000 + 1334611271*q^8/4000000000 - 2748550841*q^7/3500000000 + 234637717*q^6/187500000 - 222651561323*q^5/160000000000 + 142220687707*q^4/128000000000 - 60470625041*q^3/96000000000 + 247084170461013*q^2/1146880000000000 - 906305247*q/32000000000 + 5657782702849/3440640000000000) = (8748735882781/344452500000000) * (q - (1/4))^(0) * ((1) - q)^(10) + (2749466980927/7176093750000) * (q - (1/4))^(1) * ((1) - q)^(9) + (133237382878883/57408750000000) * (q - (1/4))^(2) * ((1) - q)^(8) + (102758321057627/14352187500000) * (q - (1/4))^(3) * ((1) - q)^(7) + (107328697442113/8201250000000) * (q - (1/4))^(4) * ((1) - q)^(6) + (30791132437069/2050312500000) * (q - (1/4))^(5) * ((1) - q)^(5) + (45006391616569/4100625000000) * (q - (1/4))^(6) * ((1) - q)^(4) + (71691700613657/14352187500000) * (q - (1/4))^(7) * ((1) - q)^(3) + (151603791962461/114817500000000) * (q - (1/4))^(8) * ((1) - q)^(2) + (6973229613227/43056562500000) * (q - (1/4))^(9) * ((1) - q)^(1) := by ring
  rw [hid]
  positivity

lemma six_JA_nonneg { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1/4)) :
    0 ≤ 44093*q^4/40000 - 4079*q^3/30000 + 87*q^2/10000 + q/5000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1/4) - q := by linarith
  have hid : (44093*q^4/40000 - 4079*q^3/30000 + 87*q^2/10000 + q/5000) = (128/625) * (q - (0))^(1) * ((1/4) - q)^(5) + (2032/625) * (q - (0))^(2) * ((1/4) - q)^(4) + (4228/1875) * (q - (0))^(3) * ((1/4) - q)^(3) + (17357/2500) * (q - (0))^(4) * ((1/4) - q)^(2) + (23877/1250) * (q - (0))^(5) * ((1/4) - q)^(1) + (17051/1500) * (q - (0))^(6) * ((1/4) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_JB_nonneg { q : ℝ } (hx0 : (1/4) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ -1913*q^5/25000 + 13019*q^4/40000 - 1126*q^3/1875 + 6583*q^2/10000 - 1867*q/10000 + 633337/38400000 := by
  have hl : 0 ≤ q - (1/4) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (-1913*q^5/25000 + 13019*q^4/40000 - 1126*q^3/1875 + 6583*q^2/10000 - 1867*q/10000 + 633337/38400000) = (17051/1458000) * (q - (1/4))^(0) * ((1) - q)^(5) + (1548269/7290000) * (q - (1/4))^(1) * ((1) - q)^(4) + (1354439/911250) * (q - (1/4))^(2) * ((1) - q)^(3) + (2485613/911250) * (q - (1/4))^(3) * ((1) - q)^(2) + (3815993/1822500) * (q - (1/4))^(4) * ((1) - q)^(1) + (5242169/9112500) * (q - (1/4))^(5) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_PA0_ineq { a : ℝ } (hx0 : (1/9) ≤ a) (hx1 : a ≤ (1/5)) :
    0 ≤ -3130665381*a^8/1250 + 2721501129*a^7/500 - 10808833147*a^6/2500 + 862411017*a^5/500 - 965505881*a^4/2500 + 12450241*a^3/250 - 4422571*a^2/1250 + 73573*a/625 - 1 := by
  have hl : 0 ≤ a - (1/9) := by linarith
  have hu : 0 ≤ (1/5) - a := by linarith
  have hid : (-3130665381*a^8/1250 + 2721501129*a^7/500 - 10808833147*a^6/2500 + 862411017*a^5/500 - 965505881*a^4/2500 + 12450241*a^3/250 - 4422571*a^2/1250 + 73573*a/625 - 1) = (21326405203125/131072) * (a - (1/9))^(0) * ((1/5) - a)^(10) + (63892491946875/262144) * (a - (1/9))^(1) * ((1/5) - a)^(9) + (939015828050625/262144) * (a - (1/9))^(2) * ((1/5) - a)^(8) + (649913996962125/32768) * (a - (1/9))^(3) * ((1/5) - a)^(7) + (2422728907265025/65536) * (a - (1/9))^(4) * ((1/5) - a)^(6) + (3567509067471435/131072) * (a - (1/9))^(5) * ((1/5) - a)^(5) + (817936666505181/131072) * (a - (1/9))^(6) * ((1/5) - a)^(4) + (178939283532471/81920) * (a - (1/9))^(7) * ((1/5) - a)^(3) + (13497390155084589/3276800) * (a - (1/9))^(8) * ((1/5) - a)^(2) + (10602505141403391/6553600) * (a - (1/9))^(9) * ((1/5) - a)^(1) + (166992565317093/6553600) * (a - (1/9))^(10) * ((1/5) - a)^(0) := by ring
  rw [hid]
  positivity

lemma six_PA3_ineq { a : ℝ } (hx0 : (1/5) ≤ a) (hx1 : a ≤ (1/3)) :
    0 ≤ 87509793*a^9/100 + 149118207*a^8/250 - 867364323*a^7/500 - 186277791*a^6/250 + 582318009*a^5/500 + 8566131*a^4/250 - 169796069*a^3/500 + 33209703*a^2/250 - 5178291*a/250 + 1187 := by
  have hl : 0 ≤ a - (1/5) := by linarith
  have hu : 0 ≤ (1/3) - a := by linarith
  have hid : (87509793*a^9/100 + 149118207*a^8/250 - 867364323*a^7/500 - 186277791*a^6/250 + 582318009*a^5/500 + 8566131*a^4/250 - 169796069*a^3/500 + 33209703*a^2/250 - 5178291*a/250 + 1187) = (46415525499/800) * (a - (1/5))^(0) * ((1/3) - a)^(9) + (167948287731/1600) * (a - (1/5))^(1) * ((1/3) - a)^(8) + (629751345489/320) * (a - (1/5))^(2) * ((1/3) - a)^(7) + (466738166871/64) * (a - (1/5))^(3) * ((1/3) - a)^(6) + (77876354475/8) * (a - (1/5))^(4) * ((1/3) - a)^(5) + (92347709175/16) * (a - (1/5))^(5) * ((1/3) - a)^(4) + (186475111875/64) * (a - (1/5))^(6) * ((1/3) - a)^(3) + (164373620625/64) * (a - (1/5))^(7) * ((1/3) - a)^(2) + (35987428125/32) * (a - (1/5))^(8) * ((1/3) - a)^(1) + (3959765625/64) * (a - (1/5))^(9) * ((1/3) - a)^(0) := by ring
  rw [hid]
  positivity

lemma six_log_le_poly {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * z + (347 / 420) * z ^ 3 := by
  have hzlt : z < 1 := by linarith
  have h := Real.log_div_le_sum_range_add (x := z) hz0 hzlt 4
  have hsum : (∑ i ∈ Finset.range 4, z ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h' := h
  norm_num at h'
  have h2 : Real.log ((1 + z) / (1 - z)) ≤
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / (1 - z ^ 2)) := by
    linarith
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have hden : 0 < 1 - z ^ 2 := by nlinarith
  have h5 : z ^ 5 ≤ z ^ 3 / 4 := by nlinarith [sq_nonneg z, pow_nonneg hz0 3, hz2]
  have h7 : z ^ 7 ≤ z ^ 3 / 16 := by nlinarith [sq_nonneg z, pow_nonneg hz0 3, hz2]
  have h9 : 2 * z ^ 9 / (1 - z ^ 2) ≤ z ^ 3 / 24 := by
    rw [div_le_iff₀ hden]
    have h6 : z ^ 6 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ (show 0 ≤ z ^ 2 by positivity) hz2 3
      norm_num at this ⊢
      nlinarith [this]
    have hz9 : z ^ 9 ≤ z ^ 3 / 64 := by nlinarith [pow_nonneg hz0 3, h6]
    nlinarith [hz9, hz2, pow_nonneg hz0 3]
  have hp5 : 2 * z ^ 5 / 5 ≤ z ^ 3 / 10 := by linarith [h5]
  have hp7 : 2 * z ^ 7 / 7 ≤ z ^ 3 / 56 := by linarith [h7]
  have hcomb : 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / (1 - z ^ 2)) ≤
      2 * z + (347 / 420) * z ^ 3 := by
    have hexp : 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / (1 - z ^ 2)) =
        2 * z + 2 * z ^ 3 / 3 + 2 * z ^ 5 / 5 + 2 * z ^ 7 / 7 + 2 * z ^ 9 / (1 - z ^ 2) := by
      ring
    rw [hexp]
    linarith [hp5, hp7, h9]
  exact h2.trans hcomb

lemma six_h_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    0 ≤ 3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z))
      + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z)) := by
  have hzlt : z < 1 := by linarith
  have hL : 2 * z ≤ Real.log ((1 + z) / (1 - z)) := by
    have h := Real.sum_range_le_log_div (x := z) hz0 hzlt 1
    simp only [Finset.sum_range_one] at h
    norm_num at h
    linarith
  have hD1 : 0 < 2 - z := by linarith
  have hD2 : 0 < 1 + z := by linarith
  have hid : 3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z))
      + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))
      = 3 * ((1 + z) * Real.log ((1 + z) / (1 - z)) / 2 - z) / ((2 - z) * (1 + z) ^ 2) := by
    field_simp [hD1.ne', hD2.ne']
    ring
  rw [hid]
  apply div_nonneg _ (by positivity)
  nlinarith [sq_nonneg z]

lemma six_R_hasDerivAt (z : ℝ) :
    HasDerivAt (fun y : ℝ => (9/10) * y ^ 4 + (-683/600) * y ^ 5 + (7751/5760) * y ^ 6 + (-2617/2100) * y ^ 7 + (657887/537600) * y ^ 8 + (-348203/604800) * y ^ 9 + (21087/112000) * y ^ 10)
      (36 * (z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8 - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120)
        * (3 * z ^ 2 / 40 - 61 * z / 432 + 1 / 5)) z := by
  have h10 := ((hasDerivAt_pow 10 z).const_mul ((21087 : ℝ) / 112000))
  have h9 := ((hasDerivAt_pow 9 z).const_mul ((-348203 : ℝ) / 604800))
  have h8 := ((hasDerivAt_pow 8 z).const_mul ((657887 : ℝ) / 537600))
  have h7 := ((hasDerivAt_pow 7 z).const_mul ((-2617 : ℝ) / 2100))
  have h6 := ((hasDerivAt_pow 6 z).const_mul ((7751 : ℝ) / 5760))
  have h5 := ((hasDerivAt_pow 5 z).const_mul ((-683 : ℝ) / 600))
  have h4 := ((hasDerivAt_pow 4 z).const_mul ((9 : ℝ) / 10))
  convert ((((((h10.add h9).add h8).add h7).add h6).add h5).add h4) using 1
  · funext y; simp only [Pi.add_apply]; ring
  · norm_num
    ring

lemma six_R_zero : (0 : ℝ) ^ 10 * (21087 / 112000) - 0 ^ 9 * (348203 / 604800) = 0 := by norm_num

lemma six_e_outer_le (a b c d : ℝ) :
    (∫ e : ℝ, if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧
        (1 - a - b - c - d) / 5 < e then
          (a * b * c * d)⁻¹ *
            (3 / (e * (1 - a - b - c - d - e)) *
                Real.log (3 * e / (1 - a - b - c - d - 2 * e)) +
              1 / e ^ 2 - 4 / (e * (1 - a - b - c - d - e))) else 0)
      ≤ if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          (1 - a - b - c) / 6 < d then
          (1 / (a * b * c * d)) * (6 / (1 - a - b - c - d)) *
            (((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)) else 0 := by
  by_cases hbase : 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1
  · by_cases hQ6 : 1 - a - b - c < 6 * d
    · have hd0 : 0 < d := hbase.1
      have hdc : d < c := hbase.2.1
      have hcb : c < b := hbase.2.2.1
      have hba : b < a := hbase.2.2.2.1
      have ha2 : a < 1 / 2 := hbase.2.2.2.2.1
      have ha3 : 3 * a < 1 := hbase.2.2.2.2.2.1
      have habc : a + b + 3 * c < 1 := hbase.2.2.2.2.2.2
      have hc0 : 0 < c := by linarith
      have hb0 : 0 < b := by linarith
      have ha0 : 0 < a := by linarith
      have hQ0 : 0 < 1 - a - b - c := by linarith
      set Q0 : ℝ := 1 - a - b - c with hQ0def
      set P : ℝ := Q0 - d with hPdef
      have hPeq : P = 1 - a - b - c - d := by rw [hPdef, hQ0def]
      have hPpos : 0 < P := by rw [hPeq]; linarith
      have hP5d : P / 5 < d := by rw [hPeq]; linarith
      have hcond : ∀ e : ℝ, (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
          3 * a < 1 ∧ a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧
          (1 - a - b - c - d) / 5 < e) ↔ (P / 5 < e ∧ e < min d (P / 3)) := by
        intro e
        constructor
        · rintro ⟨he0, hed, hdc', hcb', hba', ha2', ha3', habc', hsum, hlow⟩
          refine ⟨?_, lt_min hed ?_⟩
          · rw [hPeq]; exact hlow
          · rw [hPeq]; linarith
        · rintro ⟨hlow, hlt⟩
          have hed : e < d := lt_of_lt_of_le hlt (min_le_left _ _)
          have hP3 : e < P / 3 := lt_of_lt_of_le hlt (min_le_right _ _)
          refine ⟨?_, hed, hdc, hcb, hba, ha2, ha3, habc, ?_, ?_⟩
          · rw [hPeq] at hlow; linarith
          · rw [hPeq] at hP3; linarith
          · rw [hPeq] at hlow; exact hlow
      have hrew : (∫ e : ℝ, if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
            3 * a < 1 ∧ a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧
            (1 - a - b - c - d) / 5 < e then
              (a * b * c * d)⁻¹ *
                (3 / (e * (1 - a - b - c - d - e)) *
                    Real.log (3 * e / (1 - a - b - c - d - 2 * e)) +
                  1 / e ^ 2 - 4 / (e * (1 - a - b - c - d - e))) else 0)
          = (a * b * c * d)⁻¹ *
            (∫ e : ℝ, if P / 5 < e ∧ e < min d (P / 3) then
              3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
                - 4 / (e * (P - e)) else 0) := by
        rw [← MeasureTheory.integral_const_mul]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with e
        by_cases he : P / 5 < e ∧ e < min d (P / 3)
        · rw [if_pos ((hcond e).mpr he), if_pos he]
        · rw [if_neg (fun h => he ((hcond e).mp h)), if_neg he]
          ring
      rw [hrew]
      have hu0 : P / 5 ≤ min d (P / 3) := le_of_lt (lt_min (by linarith) (by linarith [hPpos]))
      have hu1 : min d (P / 3) ≤ P / 3 := min_le_right _ _
      have hbound := six_e_integral_le hPpos hu0 hu1
      have hconst_nonneg : 0 ≤ (a * b * c * d)⁻¹ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbound hconst_nonneg
      refine hmul.trans_eq ?_
      rw [if_pos ⟨hd0, hdc, hcb, hba, ha2, ha3, habc, by linarith [hQ6]⟩]
      have hzmin : (5 * min d (P / 3) - P) / (P + min d (P / 3)) =
          min (6 * d / (1 - a - b - c) - 1) (1 / 2) := by
        by_cases hdP : d ≤ P / 3
        · have hmin : min d (P / 3) = d := min_eq_left hdP
          have h4d : 4 * d ≤ Q0 := by rw [hPdef] at hdP; linarith
          have hle : 6 * d / Q0 - 1 ≤ 1 / 2 := by
            rw [sub_le_iff_le_add, div_le_iff₀ hQ0]
            linarith
          have hR : min (6 * d / (1 - a - b - c) - 1) (1 / 2) = 6 * d / Q0 - 1 := by
            rw [← hQ0def]
            exact min_eq_left hle
          have hden : P + d = Q0 := by rw [hPdef]; ring
          have hnum : 5 * d - P = 6 * d - Q0 := by rw [hPdef]; ring
          rw [hmin, hR, hden, hnum]
          field_simp [hQ0.ne']
        · have hdP' : P / 3 < d := lt_of_not_ge hdP
          have hmin : min d (P / 3) = P / 3 := min_eq_right (le_of_lt hdP')
          have h4d : Q0 ≤ 4 * d := by rw [hPdef] at hdP'; linarith
          have hle : 1 / 2 ≤ 6 * d / Q0 - 1 := by
            rw [le_sub_iff_add_le, le_div_iff₀ hQ0]
            linarith
          have hR : min (6 * d / (1 - a - b - c) - 1) (1 / 2) = 1 / 2 := by
            rw [← hQ0def]
            exact min_eq_right hle
          rw [hmin, hR]
          have hP3 : (5 * (P / 3) - P) / (P + P / 3) = 1 / 2 := by
            field_simp [hPpos.ne']
            ring
          exact hP3
      rw [← hzmin]
      rw [hPeq]
      ring
    · have hzero : (fun e : ℝ => if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
          3 * a < 1 ∧ a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧
          (1 - a - b - c - d) / 5 < e then
            (a * b * c * d)⁻¹ *
              (3 / (e * (1 - a - b - c - d - e)) *
                  Real.log (3 * e / (1 - a - b - c - d - 2 * e)) +
                1 / e ^ 2 - 4 / (e * (1 - a - b - c - d - e))) else 0) = fun _ => 0 := by
        funext e
        rw [if_neg]
        rintro ⟨he0, hed, hdc', hcb', hba', ha2', ha3', habc', hsum, hlow⟩
        apply hQ6
        have hsum' : a + b + c + d + 3 * e < 1 := hsum
        have hlow' : (1 - a - b - c - d) / 5 < e := hlow
        linarith
      rw [hzero, MeasureTheory.integral_zero, if_neg]
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact hQ6 (by linarith [h8])
  · have hzero : (fun e : ℝ => if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧
        (1 - a - b - c - d) / 5 < e then
          (a * b * c * d)⁻¹ *
            (3 / (e * (1 - a - b - c - d - e)) *
                Real.log (3 * e / (1 - a - b - c - d - 2 * e)) +
              1 / e ^ 2 - 4 / (e * (1 - a - b - c - d - e))) else 0) = fun _ => 0 := by
      funext e
      rw [if_neg]
      rintro ⟨he0, hed, hdc', hcb', hba', ha2', ha3', habc', hsum, hlow⟩
      exact hbase ⟨by linarith, hdc', hcb', hba', ha2', ha3', habc'⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact hbase ⟨h1, h2, h3, h4, h5, h6, h7⟩

lemma six_Q6_cont {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x : ℝ => f x ^ 3 / 2 - 7 * f x ^ 4 / 16 + 5 * f x ^ 5 / 8
      - 97 * f x ^ 6 / 160 + 781 * f x ^ 7 / 1120) s := by
  have h3 := (hf.pow 3).div_const 2
  have h4 := ((hf.pow 4).const_mul 7).div_const 16
  have h5 := ((hf.pow 5).const_mul 5).div_const 8
  have h6 := ((hf.pow 6).const_mul 97).div_const 160
  have h7 := ((hf.pow 7).const_mul 781).div_const 1120
  have h := ((((h3.sub h4).add h5).sub h6).add h7)
  convert h using 1

lemma six_P6_cont {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x : ℝ => 3 / 2 * f x ^ 2 - 7 / 4 * f x ^ 3 + 25 / 8 * f x ^ 4
      - 291 / 80 * f x ^ 5 + 781 / 160 * f x ^ 6) s := by
  have h2 := ((hf.pow 2).const_mul (3 / 2))
  have h3 := ((hf.pow 3).const_mul (7 / 4))
  have h4 := ((hf.pow 4).const_mul (25 / 8))
  have h5 := ((hf.pow 5).const_mul (291 / 80))
  have h6 := ((hf.pow 6).const_mul (781 / 160))
  have h := ((((h2.sub h3).add h4).sub h5).add h6)
  convert h using 1

lemma six_interval_le_antideriv {L U : ℝ} (hLU : L ≤ U) {f g F : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc L U)) (hg : ContinuousOn g (Set.Icc L U))
    (hle : ∀ x ∈ Set.Icc L U, f x ≤ g x)
    (hF : ∀ x ∈ Set.Icc L U, HasDerivAt F (g x) x) :
    (∫ x : ℝ, if L < x ∧ x < U then f x else 0) ≤ F U - F L := by
  rw [six_Ioo_indicator L U f hLU]
  have hf' : ContinuousOn f (Set.uIcc L U) := by rwa [Set.uIcc_of_le hLU]
  have hg' : ContinuousOn g (Set.uIcc L U) := by rwa [Set.uIcc_of_le hLU]
  have hintf : IntervalIntegrable f MeasureTheory.volume L U := hf'.intervalIntegrable
  have hintg : IntervalIntegrable g MeasureTheory.volume L U := hg'.intervalIntegrable
  have hmono : (∫ x in L..U, f x) ≤ ∫ x in L..U, g x :=
    intervalIntegral.integral_mono_on hLU hintf hintg hle
  have hftc : (∫ x in L..U, g x) = F U - F L := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hLU] at hx
      exact hF x hx
    · exact hintg
  exact hmono.trans_eq hftc

lemma six_integrable_Ioo {L U : ℝ} (hLU : L ≤ U) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc L U)) :
    MeasureTheory.Integrable (fun x : ℝ => if L < x ∧ x < U then f x else 0) MeasureTheory.volume := by
  have hOn : MeasureTheory.IntegrableOn f (Set.Icc L U) MeasureTheory.volume :=
    hf.integrableOn_compact isCompact_Icc
  have hOo : MeasureTheory.IntegrableOn f (Set.Ioo L U) MeasureTheory.volume :=
    hOn.mono_set Set.Ioo_subset_Icc_self
  have hind : MeasureTheory.Integrable ((Set.Ioo L U).indicator f) MeasureTheory.volume :=
    hOo.integrable_indicator measurableSet_Ioo
  convert hind using 1
  funext x
  by_cases h : L < x ∧ x < U <;> simp [Set.indicator, Set.mem_Ioo, h]

lemma six_D2_cont {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x : ℝ => 3 * f x ^ 2 / 40 - 61 * f x / 432 + 1 / 5) s := by
  have h2 := ((hf.pow 2).const_mul (3 / 40))
  have h1 := (hf.const_mul (61 / 432))
  have hc : ContinuousOn (fun _ : ℝ => (1 / 5 : ℝ)) s := continuousOn_const
  have h := ((h2.sub h1).add hc)
  convert h using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  ring

lemma six_R_comp_deriv {Q0 d : ℝ} (hQ0 : Q0 ≠ 0) :
    HasDerivAt (fun x : ℝ => (21087 * (6 * x / Q0 - 1) ^ 10 / 112000
        - 348203 * (6 * x / Q0 - 1) ^ 9 / 604800
        + 657887 * (6 * x / Q0 - 1) ^ 8 / 537600
        - 2617 * (6 * x / Q0 - 1) ^ 7 / 2100
        + 7751 * (6 * x / Q0 - 1) ^ 6 / 5760
        - 683 * (6 * x / Q0 - 1) ^ 5 / 600
        + 9 * (6 * x / Q0 - 1) ^ 4 / 10))
      (6 / Q0 * (36 * ((6 * d / Q0 - 1) ^ 3 / 2 - 7 * (6 * d / Q0 - 1) ^ 4 / 16
        + 5 * (6 * d / Q0 - 1) ^ 5 / 8 - 97 * (6 * d / Q0 - 1) ^ 6 / 160
        + 781 * (6 * d / Q0 - 1) ^ 7 / 1120)
        * (3 * (6 * d / Q0 - 1) ^ 2 / 40 - 61 * (6 * d / Q0 - 1) / 432 + 1 / 5))) d := by
  have hz : HasDerivAt (fun x : ℝ => 6 * x / Q0 - 1) (6 / Q0) d := by
    have h1 : HasDerivAt (fun x : ℝ => 6 * x / Q0) (6 / Q0) d := by
      have h := ((hasDerivAt_id d).const_mul (6 : ℝ)).div_const Q0
      simpa using h
    simpa using h1.sub_const 1
  have hR := (six_R_hasDerivAt (6 * d / Q0 - 1)).comp d hz
  convert hR using 1
  · funext x
    simp only [Function.comp]
    ring
  · ring

lemma six_alg_ratio {a b c Q0 d z w : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hQ0 : Q0 ≠ 0) (hd0 : d ≠ 0) (hQd : Q0 - d ≠ 0)
    (hz : z = 6 * d / Q0 - 1) :
    6 * w / (a * b * c * d * (Q0 - d)) =
      216 * w / (a * b * c * Q0 ^ 2 * ((z + 1) * (5 - z))) := by
  subst hz
  have h1 : 6 * d / Q0 - 1 + 1 = 6 * d / Q0 := by ring
  have h5 : 5 - (6 * d / Q0 - 1) = 6 * (Q0 - d) / Q0 := by
    field_simp [hQ0]; ring
  rw [h1, h5]
  field_simp [ha, hb, hc, hQ0, hd0, hQd]
  ring

lemma six_alg_point {a b c Q0 w z D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hQ0 : 0 < Q0) (hw : 0 ≤ w) (hD2 : 1 / ((z + 1) * (5 - z)) ≤ D) :
    216 * w / (a * b * c * Q0 ^ 2 * ((z + 1) * (5 - z))) ≤ 216 * w * D / (a * b * c * Q0 ^ 2) := by
  have hfac : 0 ≤ 216 * w / (a * b * c * Q0 ^ 2) := by
    apply div_nonneg
    · exact mul_nonneg (by norm_num) hw
    · positivity
  calc 216 * w / (a * b * c * Q0 ^ 2 * ((z + 1) * (5 - z)))
      = (216 * w / (a * b * c * Q0 ^ 2)) * (1 / ((z + 1) * (5 - z))) := by
        field_simp [ha.ne', hb.ne', hc.ne', hQ0.ne']
    _ ≤ (216 * w / (a * b * c * Q0 ^ 2)) * D := mul_le_mul_of_nonneg_left hD2 hfac
    _ = 216 * w * D / (a * b * c * Q0 ^ 2) := by ring

lemma six_alg_gd {a b c Q0 z w v : ℝ} (hQ0 : Q0 ≠ 0) :
    216 * w * v / (a * b * c * Q0 ^ 2) =
      (1 / (a * b * c * Q0)) * (6 / Q0 * (36 * w * v)) := by
  field_simp [hQ0]
  ring

set_option maxHeartbeats 1000000 in
lemma six_d_outer_le (a b c : ℝ) :
    let Q0 : ℝ := 1 - a - b - c
    let Q6 : ℝ → ℝ := fun z : ℝ => z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8
      - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120
    let R : ℝ → ℝ := fun z : ℝ => 21087 * z ^ 10 / 112000 - 348203 * z ^ 9 / 604800
      + 657887 * z ^ 8 / 537600 - 2617 * z ^ 7 / 2100 + 7751 * z ^ 6 / 5760
      - 683 * z ^ 5 / 600 + 9 * z ^ 4 / 10
    let q : ℝ := 3 * (c / Q0) - 1 / 2
    let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
    (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ Q0 / 6 < d then
          6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0)
      ≤ if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          Q0 / 6 < c then
          1 / (a * b * c * Q0) *
            (if c / Q0 ≤ 1 / 4 then R (2 * q)
             else R (1 / 2) + 6 * Q6 (1 / 2) * (2 * zl + (347 / 420) * zl ^ 3)) else 0 := by
  intro Q0 Q6 R q zl
  have hQ0def : Q0 = 1 - a - b - c := rfl
  have hQ6def : Q6 = fun z : ℝ => z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8
      - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120 := rfl
  have hRdef : R = fun z : ℝ => 21087 * z ^ 10 / 112000 - 348203 * z ^ 9 / 604800
      + 657887 * z ^ 8 / 537600 - 2617 * z ^ 7 / 2100 + 7751 * z ^ 6 / 5760
      - 683 * z ^ 5 / 600 + 9 * z ^ 4 / 10 := rfl
  have hzldef : zl = (4 * q - 1) / (2 * (q + 2)) := rfl
  by_cases hbase : 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1
  · have hc0 : 0 < c := hbase.1
    have hcb : c < b := hbase.2.1
    have hba : b < a := hbase.2.2.1
    have ha2 : a < 1 / 2 := hbase.2.2.2.1
    have ha3 : 3 * a < 1 := hbase.2.2.2.2.1
    have habc : a + b + 3 * c < 1 := hbase.2.2.2.2.2
    have hb0 : 0 < b := by linarith
    have ha0 : 0 < a := by linarith
    have hQ0pos : 0 < Q0 := by rw [hQ0def]; linarith
    have hQ0ne : Q0 ≠ 0 := hQ0pos.ne'
    have hcQ0lt : c / Q0 < 1 / 2 := by
      rw [div_lt_iff₀ hQ0pos]; rw [hQ0def]; linarith
    have hQ0c : Q0 - c ≠ 0 := by rw [hQ0def]; linarith
    by_cases hQ6c : Q0 / 6 < c
    · rw [if_pos ⟨hc0, hcb, hba, ha2, ha3, habc, hQ6c⟩]
      by_cases hcase : c / Q0 ≤ 1 / 4
      · rw [if_pos hcase]
        have h4c : 4 * c ≤ Q0 := by
          have := (div_le_iff₀ hQ0pos).mp hcase; linarith
        have hle : Q0 / 6 ≤ c := le_of_lt hQ6c
        let zd : ℝ → ℝ := fun d => 6 * d / Q0 - 1
        let fd : ℝ → ℝ := fun d => 6 * Q6 (zd d) / (a * b * c * d * (Q0 - d))
        let gd : ℝ → ℝ := fun d => 216 * Q6 (zd d) *
          (3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5) / (a * b * c * Q0 ^ 2)
        let Hd : ℝ → ℝ := fun d => R (zd d) / (a * b * c * Q0)
        have hrew : (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
            a + b + 3 * c < 1 ∧ Q0 / 6 < d then
              6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0)
            = ∫ d : ℝ, if Q0 / 6 < d ∧ d < c then fd d else 0 := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with d
          by_cases hd : Q0 / 6 < d ∧ d < c
          · have hmin : min (6 * d / Q0 - 1) (1 / 2) = zd d := by
              have hle' : 6 * d / Q0 - 1 ≤ 1 / 2 := by
                rw [sub_le_iff_le_add, div_le_iff₀ hQ0pos]; linarith [hd.2, h4c]
              rw [min_eq_left hle']
            rw [if_pos ⟨by linarith [hd.1, hQ0pos], hd.2, hcb, hba, ha2, ha3, habc, hd.1⟩,
              if_pos hd]
            simp only [fd, hmin, zd]
          · rw [if_neg (fun h => hd ⟨h.2.2.2.2.2.2.2, h.2.1⟩), if_neg hd]
        have hzdcont : ContinuousOn zd (Set.Icc (Q0 / 6) c) := by
          apply ContinuousOn.sub
          · apply ContinuousOn.div (by fun_prop) continuousOn_const
            intro d hd; exact hQ0ne
          · exact continuousOn_const
        have hfdcont : ContinuousOn fd (Set.Icc (Q0 / 6) c) := by
          apply ContinuousOn.div
          · exact (six_Q6_cont hzdcont).const_mul 6
          · exact (by fun_prop : ContinuousOn (fun d : ℝ => a * b * c * d * (Q0 - d)) (Set.Icc (Q0 / 6) c))
          · intro d hd
            have hd0 : 0 < d := by linarith [hd.1, hQ0pos]
            have hQd : 0 < Q0 - d := by linarith [hd.2, h4c, hc0]
            have : 0 < a * b * c * d * (Q0 - d) := by positivity
            exact this.ne'
        have hgdcont : ContinuousOn gd (Set.Icc (Q0 / 6) c) := by
          have hnum : ContinuousOn (fun d : ℝ => 216 * Q6 (zd d) *
              (3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5)) (Set.Icc (Q0 / 6) c) :=
            ((six_Q6_cont hzdcont).const_mul 216).mul (six_D2_cont hzdcont)
          apply ContinuousOn.div hnum continuousOn_const
          intro d hd
          have : 0 < a * b * c * Q0 ^ 2 := by positivity
          exact this.ne'
        have hHderiv : ∀ d ∈ Set.Icc (Q0 / 6) c, HasDerivAt Hd (gd d) d := by
          intro d hd
          have hR := six_R_comp_deriv (Q0 := Q0) hQ0ne (d := d)
          have hmul := hR.const_mul (1 / (a * b * c * Q0))
          have hfun_eq : (fun x : ℝ => (1 / (a * b * c * Q0)) *
              (21087 * (6 * x / Q0 - 1) ^ 10 / 112000
                - 348203 * (6 * x / Q0 - 1) ^ 9 / 604800
                + 657887 * (6 * x / Q0 - 1) ^ 8 / 537600
                - 2617 * (6 * x / Q0 - 1) ^ 7 / 2100
                + 7751 * (6 * x / Q0 - 1) ^ 6 / 5760
                - 683 * (6 * x / Q0 - 1) ^ 5 / 600
                + 9 * (6 * x / Q0 - 1) ^ 4 / 10)) = Hd := by
            funext x
            simp only [Hd, zd, hRdef]
            ring
          rw [hfun_eq] at hmul
          convert hmul using 1
          have hdg := six_alg_gd (a := a) (b := b) (c := c) (Q0 := Q0)
            (z := zd d) (w := Q6 (zd d))
            (v := 3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5) hQ0ne
          simpa only [gd, zd, hQ6def] using hdg
        have hpoint : ∀ d ∈ Set.Icc (Q0 / 6) c, fd d ≤ gd d := by
          intro d hd
          have hzd0 : 0 ≤ zd d := by
            simp only [zd]; rw [sub_nonneg, le_div_iff₀ hQ0pos]; linarith [hd.1]
          have hzd1 : zd d ≤ 1 / 2 := by
            simp only [zd]; rw [sub_le_iff_le_add, div_le_iff₀ hQ0pos]
            linarith [hd.2, h4c]
          have hQ6pos0 := six_Q6_nonneg hzd0 hzd1
          have hQ6pos : 0 ≤ Q6 (zd d) := by
            rw [hQ6def]
            have heq := hQ6pos0
            rw [show 781 * zd d ^ 7 / 1120 - 97 * zd d ^ 6 / 160 + 5 * zd d ^ 5 / 8
                - 7 * zd d ^ 4 / 16 + zd d ^ 3 / 2
              = zd d ^ 3 / 2 - 7 * zd d ^ 4 / 16 + 5 * zd d ^ 5 / 8
                - 97 * zd d ^ 6 / 160 + 781 * zd d ^ 7 / 1120 by ring] at heq
            exact heq
          have hD2 := six_D2_valid hzd0 hzd1
          have hzd1pos : 0 < zd d + 1 := by linarith
          have h5z : 0 < 5 - zd d := by linarith
          have hD2' : 1 / ((zd d + 1) * (5 - zd d)) ≤
              3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hQd : 0 < Q0 - d := by linarith [hd.2, h4c, hc0]
          have hfd_eq : fd d = 216 * Q6 (zd d) /
              (a * b * c * Q0 ^ 2 * ((zd d + 1) * (5 - zd d))) := by
            have h := six_alg_ratio (a := a) (b := b) (c := c) (Q0 := Q0) (d := d)
              (z := zd d) (w := Q6 (zd d)) ha0.ne' hb0.ne' hc0.ne' hQ0ne
              (by linarith [hd.1, hQ0pos]) hQd.ne' (by simp [zd])
            simpa [fd] using h
          rw [hfd_eq]
          have hp := six_alg_point (a := a) (b := b) (c := c) (Q0 := Q0)
            (w := Q6 (zd d)) (z := zd d) (D := 3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5)
            ha0 hb0 hc0 hQ0pos hQ6pos hD2'
          simpa only [gd] using hp
        have hbound := six_interval_le_antideriv hle hfdcont hgdcont hpoint hHderiv
        have hHc : Hd c = (1 / (a * b * c * Q0)) * R (2 * q) := by
          simp only [Hd, zd, q]
          have : 6 * c / Q0 - 1 = 2 * (3 * (c / Q0) - 1 / 2) := by ring
          rw [this]
          ring
        have hH0 : Hd (Q0 / 6) = 0 := by
          simp only [Hd, zd]
          have h0 : 6 * (Q0 / 6) / Q0 - 1 = 0 := by field_simp [hQ0ne]; ring
          rw [h0]
          simp only [hRdef]
          norm_num
        rw [hrew]
        refine hbound.trans_eq ?_
        rw [hHc, hH0, sub_zero]
      · -- case B
        rw [if_neg hcase]
        have hcQ0ge : 1 / 4 < c / Q0 := lt_of_not_ge hcase
        have h4c : Q0 < 4 * c := by
          have := (lt_div_iff₀ hQ0pos).mp hcQ0ge; linarith
        have hQ04le : Q0 / 4 ≤ c := by linarith
        have hle1 : Q0 / 6 ≤ Q0 / 4 := by linarith [hQ0pos]
        have hle2 : Q0 / 4 ≤ c := hQ04le
        let zd : ℝ → ℝ := fun d => 6 * d / Q0 - 1
        let fd1 : ℝ → ℝ := fun d => 6 * Q6 (zd d) / (a * b * c * d * (Q0 - d))
        let gd1 : ℝ → ℝ := fun d => 216 * Q6 (zd d) *
          (3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5) / (a * b * c * Q0 ^ 2)
        let Hd1 : ℝ → ℝ := fun d => R (zd d) / (a * b * c * Q0)
        let fd2 : ℝ → ℝ := fun d => 6 * Q6 (1 / 2) / (a * b * c * d * (Q0 - d))
        let Glog : ℝ → ℝ := fun d => 6 * Q6 (1 / 2) / (a * b * c * Q0) *
          (Real.log d - Real.log (Q0 - d))
        have hzdcont1 : ContinuousOn zd (Set.Icc (Q0 / 6) (Q0 / 4)) := by
          apply ContinuousOn.sub
          · apply ContinuousOn.div (by fun_prop) continuousOn_const
            intro d hd; exact hQ0ne
          · exact continuousOn_const
        have hfdcont1 : ContinuousOn fd1 (Set.Icc (Q0 / 6) (Q0 / 4)) := by
          apply ContinuousOn.div
          · exact (six_Q6_cont hzdcont1).const_mul 6
          · exact (by fun_prop : ContinuousOn (fun d : ℝ => a * b * c * d * (Q0 - d)) (Set.Icc (Q0 / 6) (Q0 / 4)))
          · intro d hd
            have hd0 : 0 < d := by linarith [hd.1, hQ0pos]
            have hQd : 0 < Q0 - d := by linarith [hd.2, hQ0pos]
            have : 0 < a * b * c * d * (Q0 - d) := by positivity
            exact this.ne'
        have hgdcont1 : ContinuousOn gd1 (Set.Icc (Q0 / 6) (Q0 / 4)) := by
          have hnum : ContinuousOn (fun d : ℝ => 216 * Q6 (zd d) *
              (3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5)) (Set.Icc (Q0 / 6) (Q0 / 4)) :=
            ((six_Q6_cont hzdcont1).const_mul 216).mul (six_D2_cont hzdcont1)
          apply ContinuousOn.div hnum continuousOn_const
          intro d hd
          have : 0 < a * b * c * Q0 ^ 2 := by positivity
          exact this.ne'
        have hHderiv1 : ∀ d ∈ Set.Icc (Q0 / 6) (Q0 / 4), HasDerivAt Hd1 (gd1 d) d := by
          intro d hd
          have hR := six_R_comp_deriv (Q0 := Q0) hQ0ne (d := d)
          have hmul := hR.const_mul (1 / (a * b * c * Q0))
          have hfun_eq : (fun x : ℝ => (1 / (a * b * c * Q0)) *
              (21087 * (6 * x / Q0 - 1) ^ 10 / 112000
                - 348203 * (6 * x / Q0 - 1) ^ 9 / 604800
                + 657887 * (6 * x / Q0 - 1) ^ 8 / 537600
                - 2617 * (6 * x / Q0 - 1) ^ 7 / 2100
                + 7751 * (6 * x / Q0 - 1) ^ 6 / 5760
                - 683 * (6 * x / Q0 - 1) ^ 5 / 600
                + 9 * (6 * x / Q0 - 1) ^ 4 / 10)) = Hd1 := by
            funext x; simp only [Hd1, zd, hRdef]; ring
          rw [hfun_eq] at hmul
          convert hmul using 1
          have hdg := six_alg_gd (a := a) (b := b) (c := c) (Q0 := Q0)
            (z := zd d) (w := Q6 (zd d))
            (v := 3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5) hQ0ne
          simpa only [gd1, zd, hQ6def] using hdg
        have hpoint1 : ∀ d ∈ Set.Icc (Q0 / 6) (Q0 / 4), fd1 d ≤ gd1 d := by
          intro d hd
          have hzd0 : 0 ≤ zd d := by
            simp only [zd]; rw [sub_nonneg, le_div_iff₀ hQ0pos]; linarith [hd.1]
          have hzd1 : zd d ≤ 1 / 2 := by
            simp only [zd]; rw [sub_le_iff_le_add, div_le_iff₀ hQ0pos]; linarith [hd.2]
          have hQ6pos0 := six_Q6_nonneg hzd0 hzd1
          have hQ6pos : 0 ≤ Q6 (zd d) := by
            rw [hQ6def]
            have heq := hQ6pos0
            rw [show 781 * zd d ^ 7 / 1120 - 97 * zd d ^ 6 / 160 + 5 * zd d ^ 5 / 8
                - 7 * zd d ^ 4 / 16 + zd d ^ 3 / 2
              = zd d ^ 3 / 2 - 7 * zd d ^ 4 / 16 + 5 * zd d ^ 5 / 8
                - 97 * zd d ^ 6 / 160 + 781 * zd d ^ 7 / 1120 by ring] at heq
            exact heq
          have hD2 := six_D2_valid hzd0 hzd1
          have hzd1pos : 0 < zd d + 1 := by linarith
          have h5z : 0 < 5 - zd d := by linarith
          have hD2' : 1 / ((zd d + 1) * (5 - zd d)) ≤
              3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hQd : 0 < Q0 - d := by linarith [hd.2, hQ0pos]
          have hfd_eq : fd1 d = 216 * Q6 (zd d) /
              (a * b * c * Q0 ^ 2 * ((zd d + 1) * (5 - zd d))) := by
            have h := six_alg_ratio (a := a) (b := b) (c := c) (Q0 := Q0) (d := d)
              (z := zd d) (w := Q6 (zd d)) ha0.ne' hb0.ne' hc0.ne' hQ0ne
              (by linarith [hd.1, hQ0pos]) hQd.ne' (by simp [zd])
            simpa [fd1] using h
          rw [hfd_eq]
          have hp := six_alg_point (a := a) (b := b) (c := c) (Q0 := Q0)
            (w := Q6 (zd d)) (z := zd d) (D := 3 * (zd d) ^ 2 / 40 - 61 * (zd d) / 432 + 1 / 5)
            ha0 hb0 hc0 hQ0pos hQ6pos hD2'
          simpa only [gd1] using hp
        have hbound1 := six_interval_le_antideriv hle1 hfdcont1 hgdcont1 hpoint1 hHderiv1
        have hHc1 : Hd1 (Q0 / 4) = R (1 / 2) / (a * b * c * Q0) := by
          simp only [Hd1, zd]
          have h0 : 6 * (Q0 / 4) / Q0 - 1 = 1 / 2 := by field_simp [hQ0ne]; ring
          rw [h0]
        have hH01 : Hd1 (Q0 / 6) = 0 := by
          simp only [Hd1, zd]
          have h0 : 6 * (Q0 / 6) / Q0 - 1 = 0 := by field_simp [hQ0ne]; ring
          rw [h0]; simp only [hRdef]; norm_num
        have hpart1 : (∫ d : ℝ, if Q0 / 6 < d ∧ d < Q0 / 4 then fd1 d else 0)
            ≤ R (1 / 2) / (a * b * c * Q0) := by
          have hb := hbound1
          rw [hHc1, hH01, sub_zero] at hb
          exact hb
        have hfd2cont : ContinuousOn fd2 (Set.Icc (Q0 / 4) c) := by
          apply ContinuousOn.div
          · exact continuousOn_const
          · exact (by fun_prop : ContinuousOn (fun d : ℝ => a * b * c * d * (Q0 - d)) (Set.Icc (Q0 / 4) c))
          · intro d hd
            have hd0 : 0 < d := by linarith [hd.1, hQ0pos]
            have hQd : 0 < Q0 - d := by linarith [hd.2, hc0, hQ0pos]
            have : 0 < a * b * c * d * (Q0 - d) := by positivity
            exact this.ne'
        have hGlogderiv : ∀ d ∈ Set.Icc (Q0 / 4) c, HasDerivAt Glog (fd2 d) d := by
          intro d hd
          have hd0 : 0 < d := by linarith [hd.1, hQ0pos]
          have hQd : 0 < Q0 - d := by linarith [hd.2, hc0, hQ0pos]
          have hl1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / d) d := by
            simpa [one_div] using Real.hasDerivAt_log hd0.ne'
          have hl2 : HasDerivAt (fun x : ℝ => Real.log (Q0 - x)) (1 / (Q0 - d) * (-1)) d := by
            have hsub : HasDerivAt (fun x : ℝ => Q0 - x) (-1) d := by
              simpa using (hasDerivAt_id d).const_sub Q0
            convert hsub.log hQd.ne' using 1
            ring
          have h := (hl1.sub hl2).const_mul (6 * Q6 (1 / 2) / (a * b * c * Q0))
          convert h using 1
          simp only [fd2]
          field_simp [hQ0ne, hd0.ne', hQd.ne']
          ring
        have hfd2int : IntervalIntegrable fd2 MeasureTheory.volume (Q0 / 4) c := by
          have hcont' : ContinuousOn fd2 (Set.uIcc (Q0 / 4) c) := by
            rwa [Set.uIcc_of_le hle2]
          exact hcont'.intervalIntegrable
        have hftc2 : (∫ d in (Q0 / 4)..c, fd2 d) = Glog c - Glog (Q0 / 4) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro x hx; rw [Set.uIcc_of_le hle2] at hx; exact hGlogderiv x hx
          · exact hfd2int
        have hrew2 : (∫ d : ℝ, if Q0 / 4 < d ∧ d < c then fd2 d else 0) = ∫ d in (Q0 / 4)..c, fd2 d :=
          six_Ioo_indicator (Q0 / 4) c fd2 hle2
        have hGlogdiff : Glog c - Glog (Q0 / 4) = 6 * Q6 (1 / 2) / (a * b * c * Q0) *
            Real.log (3 * c / (Q0 - c)) := by
          simp only [Glog]
          have hQc : 0 < Q0 - c := by rw [hQ0def]; linarith [habc]
          have hQ4 : Q0 - Q0 / 4 = 3 * (Q0 / 4) := by ring
          have hpos : 0 < Q0 / 4 := by positivity
          have hlogeq : Real.log c - Real.log (Q0 - c) - (Real.log (Q0 / 4) - Real.log (Q0 - Q0 / 4))
              = Real.log (3 * c / (Q0 - c)) := by
            rw [hQ4, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hpos.ne',
              Real.log_div (by positivity) hQc.ne',
              Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hc0.ne']
            ring
          have hfac : 6 * Q6 (1 / 2) / (a * b * c * Q0) * (Real.log c - Real.log (Q0 - c))
              - 6 * Q6 (1 / 2) / (a * b * c * Q0) * (Real.log (Q0 / 4) - Real.log (Q0 - Q0 / 4))
              = 6 * Q6 (1 / 2) / (a * b * c * Q0) *
                (Real.log c - Real.log (Q0 - c) - (Real.log (Q0 / 4) - Real.log (Q0 - Q0 / 4))) := by
            ring
          rw [hfac, hlogeq]
        have hlogbound : Real.log (3 * c / (Q0 - c)) ≤ 2 * zl + (347 / 420) * zl ^ 3 := by
          have hqdef : q = 3 * (c / Q0) - 1 / 2 := rfl
          have hzl0 : 0 ≤ zl := by
            rw [hzldef, hqdef]; apply div_nonneg <;> linarith [hcQ0ge]
          have hzl1 : zl ≤ 1 / 2 := by
            rw [hzldef, hqdef, div_le_iff₀]
            · linarith [hcQ0lt]
            · linarith [hcQ0ge]
          have hratio : (1 + zl) / (1 - zl) = 3 * c / (Q0 - c) := by
            have hq2 : q + 2 ≠ 0 := by
              rw [hqdef]
              intro h
              field_simp [hQ0ne] at h
              linarith [hc0, hQ0pos]
            have hA : 1 + zl = 3 * (2 * q + 1) / (2 * (q + 2)) := by
              rw [hzldef]; field_simp [hq2]; ring
            have hB : 1 - zl = (5 - 2 * q) / (2 * (q + 2)) := by
              rw [hzldef]; field_simp [hq2]; ring
            have hnum1 : 2 * q + 1 = 6 * c / Q0 := by rw [hqdef]; ring
            have hnum2 : 5 - 2 * q = 6 * (Q0 - c) / Q0 := by
              rw [hqdef]; field_simp [hQ0ne]; ring
            rw [hA, hB, hnum1, hnum2, hqdef]
            field_simp [hQ0ne, hQ0c, hc0.ne']
            have hden' : 3 * c * 2 - Q0 + Q0 * 2 ^ 2 ≠ 0 := by linarith [hc0, hQ0pos]
            exact div_self hden'
          rw [← hratio]
          exact six_log_le_poly hzl0 hzl1
        have hpart2 : (∫ d : ℝ, if Q0 / 4 < d ∧ d < c then fd2 d else 0)
            ≤ 6 * Q6 (1 / 2) * (2 * zl + (347 / 420) * zl ^ 3) / (a * b * c * Q0) := by
          rw [hrew2, hftc2, hGlogdiff]
          have hqpos := six_Q6_nonneg (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
          have hposfac : 0 ≤ 6 * Q6 (1 / 2) / (a * b * c * Q0) := by
            apply div_nonneg
            · have hq6 : 0 ≤ Q6 (1 / 2) := by
                rw [hQ6def]
                have := six_Q6_nonneg (z := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
                linarith [this]
              exact mul_nonneg (by norm_num) hq6
            · positivity
          have hmul := mul_le_mul_of_nonneg_left hlogbound hposfac
          calc 6 * Q6 (1 / 2) / (a * b * c * Q0) * Real.log (3 * c / (Q0 - c))
              ≤ 6 * Q6 (1 / 2) / (a * b * c * Q0) * (2 * zl + (347 / 420) * zl ^ 3) := hmul
            _ = 6 * Q6 (1 / 2) * (2 * zl + (347 / 420) * zl ^ 3) / (a * b * c * Q0) := by ring
        -- split the LHS integral
        have hsplit : (∫ d : ℝ, if Q0 / 6 < d ∧ d < c then
            6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0)
            = (∫ d : ℝ, if Q0 / 6 < d ∧ d < Q0 / 4 then fd1 d else 0)
              + (∫ d : ℝ, if Q0 / 4 < d ∧ d < c then fd2 d else 0) := by
          rw [← MeasureTheory.integral_add (six_integrable_Ioo hle1 hfdcont1) (six_integrable_Ioo hle2 hfd2cont)]
          apply MeasureTheory.integral_congr_ae
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (Q0 / 4)] with d hne
          by_cases hd1 : Q0 / 6 < d ∧ d < Q0 / 4
          · have hltc : d < c := lt_of_lt_of_le hd1.2 hQ04le
            have hmin : min (6 * d / Q0 - 1) (1 / 2) = zd d := by
              have hle' : 6 * d / Q0 - 1 ≤ 1 / 2 := by
                rw [sub_le_iff_le_add, div_le_iff₀ hQ0pos]; linarith [hd1.2]
              rw [min_eq_left hle']
            rw [if_pos ⟨hd1.1, hltc⟩, if_pos hd1, if_neg (fun h : Q0 / 4 < d ∧ d < c => by linarith [h.1, hd1.2])]
            simp only [fd1, hmin, zd]
            ring
          · by_cases hd2 : Q0 / 4 < d ∧ d < c
            · have hmin : min (6 * d / Q0 - 1) (1 / 2) = 1 / 2 := by
                have hle' : 1 / 2 ≤ 6 * d / Q0 - 1 := by
                  rw [le_sub_iff_add_le, le_div_iff₀ hQ0pos]; linarith [hd2.1]
                rw [min_eq_right hle']
              rw [if_pos ⟨by linarith [hd2.1, hQ0pos], hd2.2⟩, if_neg hd1, if_pos hd2]
              simp only [fd2, hmin]
              ring
            · rw [if_neg (fun h : Q0 / 6 < d ∧ d < c => by
                  have hge : Q0 / 4 ≤ d := by
                    by_contra hlt
                    exact hd1 ⟨h.1, by linarith⟩
                  have hle : d ≤ Q0 / 4 := by
                    by_contra hlt
                    exact hd2 ⟨by linarith, h.2⟩
                  exact hne (le_antisymm hle hge)), if_neg hd1, if_neg hd2]
              ring
        have hcombine := add_le_add hpart1 hpart2
        have hmain : (∫ d : ℝ, if Q0 / 6 < d ∧ d < c then
            6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0)
            = (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
                a + b + 3 * c < 1 ∧ Q0 / 6 < d then
                  6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with d
          by_cases hd : Q0 / 6 < d ∧ d < c
          · rw [if_pos hd, if_pos ⟨by linarith [hd.1, hQ0pos], hd.2, hcb, hba, ha2, ha3, habc, hd.1⟩]
          · rw [if_neg hd, if_neg (fun h => hd ⟨h.2.2.2.2.2.2.2, h.2.1⟩)]
        rw [← hmain, hsplit]
        refine hcombine.trans_eq ?_
        field_simp [hQ0ne]
    · -- Q0/6 >= c
      have hzero : (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
          a + b + 3 * c < 1 ∧ Q0 / 6 < d then
            6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0) = 0 := by
        rw [show (fun d : ℝ => if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
            a + b + 3 * c < 1 ∧ Q0 / 6 < d then
              6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0) = fun _ => 0 from by
          funext d
          rw [if_neg]
          rintro ⟨_, hdc, _⟩
          linarith]
        rw [MeasureTheory.integral_zero]
      rw [hzero, if_neg]
      intro h
      exact hQ6c h.2.2.2.2.2.2
  · -- base false
    have hzero : (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ Q0 / 6 < d then
          6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0) = 0 := by
      rw [show (fun d : ℝ => if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
          a + b + 3 * c < 1 ∧ Q0 / 6 < d then
            6 * Q6 (min (6 * d / Q0 - 1) (1 / 2)) / (a * b * c * d * (Q0 - d)) else 0) = fun _ => 0 from by
        funext d
        rw [if_neg]
        rintro ⟨hd0, hdc, hcb', hba', ha2', ha3', habc', _⟩
        exact hbase ⟨by linarith, hcb', hba', ha2', ha3', habc'⟩]
      rw [MeasureTheory.integral_zero]
    rw [hzero, if_neg]
    intro h
    exact hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

lemma six_R_le_PJA {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4) :
    (21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800 + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100 + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600 + 9 * (2 * q) ^ 4 / 10) ≤ ((2 * q + 1) / 2) * (44093 * q ^ 3 / 10000 - 4079 * q ^ 2 / 10000 + 87 * q / 5000 + 1 / 5000) := by
  have h := six_PJA_ineq hq0 hq1
  have heq : (-337392*q^10/875 + 2785624*q^9/4725 - 657887*q^8/1050 + 167488*q^7/525 - 7751*q^6/45 + 5464*q^5/75 - 99907*q^4/5000 + 7187*q^3/2000 - 3731*q^2/10000 + 89*q/5000 + 1/5000) =
      (2 * q + 1) * (44093 * q ^ 3 / 10000 - 4079 * q ^ 2 / 10000 + 87 * q / 5000 + 1 / 5000) - 2 * ((21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800 + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100 + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600 + 9 * (2 * q) ^ 4 / 10)) := by ring
  rw [heq] at h
  nlinarith [h, hq0, hq1]

lemma six_GB_le_PJB {q : ℝ} (hq0 : 1 / 4 ≤ q) (hq1 : q ≤ 1) :
    let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
    (221756993 / 6193152000 : ℝ) + 6 * (7263 / 143360 : ℝ) * (2 * zl + (347 / 420) * zl ^ 3)
      ≤ ((2 * q + 1) / 2) * (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625 + 6583 * q / 5000 - 1867 / 10000) := by
  intro zl
  have h := six_PJB_ineq hq0 hq1
  have heq : (-53564*q^8/125 - 6636*q^7/5 + 25809*q^6/25 + 528962*q^5/125 - 273924*q^4/125 - 1027486718947*q^3/193536000 + 37267396441*q^2/6451200 - 32541266719*q/16128000 + 11598970921/48384000) =
      560 * (q + 2) ^ 3 * (2 * q + 1) * (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625 + 6583 * q / 5000 - 1867 / 10000)
        - (1120 * (221756993 / 6193152000 : ℝ) * (q + 2) ^ 3
          + 6720 * (7263 / 143360 : ℝ) * (4 * q - 1) * (q + 2) ^ 2
          + 694 * (7263 / 143360 : ℝ) * (4 * q - 1) ^ 3) := by ring
  rw [heq] at h
  have hq2 : 0 < q + 2 := by linarith
  have hq21 : 0 < 2 * q + 1 := by linarith
  have hden : 0 < 1120 * (q + 2) ^ 3 := by positivity
  have hmul : ((221756993 / 6193152000 : ℝ) + 6 * (7263 / 143360 : ℝ) * (2 * zl + (347 / 420) * zl ^ 3)) * (1120 * (q + 2) ^ 3)
      ≤ (((2 * q + 1) / 2) * (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625 + 6583 * q / 5000 - 1867 / 10000)) * (1120 * (q + 2) ^ 3) := by
    have hL : ((221756993 / 6193152000 : ℝ) + 6 * (7263 / 143360 : ℝ) * (2 * zl + (347 / 420) * zl ^ 3)) * (1120 * (q + 2) ^ 3)
        = 1120 * (221756993 / 6193152000 : ℝ) * (q + 2) ^ 3 + 6720 * (7263 / 143360 : ℝ) * (4 * q - 1) * (q + 2) ^ 2
          + 694 * (7263 / 143360 : ℝ) * (4 * q - 1) ^ 3 := by
      simp only [zl]
      field_simp [show q + 2 ≠ 0 by linarith]
      ring
    rw [hL]
    have hR : (((2 * q + 1) / 2) * (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625 + 6583 * q / 5000 - 1867 / 10000)) * (1120 * (q + 2) ^ 3)
        = 560 * (q + 2) ^ 3 * (2 * q + 1) * (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625 + 6583 * q / 5000 - 1867 / 10000) := by ring
    rw [hR]
    linarith
  exact (mul_le_mul_iff_of_pos_right hden).mp hmul

lemma six_JA_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => 44093 * x ^ 4 / 40000 - 4079 * x ^ 3 / 30000
        + 87 * x ^ 2 / 10000 + x / 5000)
      (44093 * q ^ 3 / 10000 - 4079 * q ^ 2 / 10000 + 87 * q / 5000 + 1 / 5000) q := by
  have h4 := ((hasDerivAt_pow 4 q).const_mul (44093 : ℝ)).div_const 40000
  have h3 := ((hasDerivAt_pow 3 q).const_mul (4079 : ℝ)).div_const 30000
  have h2 := ((hasDerivAt_pow 2 q).const_mul (87 : ℝ)).div_const 10000
  have h1 := (hasDerivAt_id q).div_const 5000
  have h := ((h4.sub h3).add h2).add h1
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.sub_apply, id]
    try ring
  · norm_num
    try ring

lemma six_JB_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => -1913 * x ^ 5 / 25000 + 13019 * x ^ 4 / 40000
        - 1126 * x ^ 3 / 1875 + 6583 * x ^ 2 / 10000 - 1867 * x / 10000
        + 633337 / 38400000)
      (-1913 * q ^ 4 / 5000 + 13019 * q ^ 3 / 10000 - 1126 * q ^ 2 / 625
        + 6583 * q / 5000 - 1867 / 10000) q := by
  have h5 := ((hasDerivAt_pow 5 q).const_mul (1913 : ℝ)).div_const 25000
  have h4 := ((hasDerivAt_pow 4 q).const_mul (13019 : ℝ)).div_const 40000
  have h3 := ((hasDerivAt_pow 3 q).const_mul (1126 : ℝ)).div_const 1875
  have h2 := ((hasDerivAt_pow 2 q).const_mul (6583 : ℝ)).div_const 10000
  have h1 := ((hasDerivAt_id q).const_mul (1867 : ℝ)).div_const 10000
  have hc : HasDerivAt (fun _ : ℝ => (633337 : ℝ) / 38400000) 0 q := hasDerivAt_const q _
  have h := (((h5.neg.add h4).sub h3).add h2).sub h1 |>.add hc
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id]
    try ring
  · norm_num
    try ring




/-- Bound an interval integral of a nonnegative function by the increment of an antiderivative,
needing continuity only of the majorant. -/
private lemma six_interval_le_antideriv_nonneg {L U : ℝ} (hLU : L ≤ U) {f g F : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Ioo L U, 0 ≤ f x)
    (hg : ContinuousOn g (Set.Icc L U))
    (hle : ∀ x ∈ Set.Icc L U, f x ≤ g x)
    (hF : ∀ x ∈ Set.Icc L U, HasDerivAt F (g x) x) :
    (∫ x : ℝ, if L < x ∧ x < U then f x else 0) ≤ F U - F L := by
  have hg' : ContinuousOn g (Set.uIcc L U) := by rwa [Set.uIcc_of_le hLU]
  have hint : IntervalIntegrable g MeasureTheory.volume L U := hg'.intervalIntegrable
  have hgint : MeasureTheory.Integrable (fun x : ℝ => if L < x ∧ x < U then g x else 0)
      MeasureTheory.volume := six_integrable_Ioo hLU hg
  have hmono : (∫ x : ℝ, if L < x ∧ x < U then f x else 0)
      ≤ ∫ x : ℝ, if L < x ∧ x < U then g x else 0 := by
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards with x
      by_cases h : L < x ∧ x < U
      · simp only [h, if_true]; exact hf0 x h
      · simp [h]
    · exact hgint
    · filter_upwards with x
      by_cases h : L < x ∧ x < U
      · simp only [h, if_true]
        exact hle x (Set.Ioo_subset_Icc_self h)
      · simp [h]
  have hftc : (∫ x : ℝ, if L < x ∧ x < U then g x else 0) = F U - F L := by
    rw [six_Ioo_indicator L U g hLU]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hLU] at hx
      exact hF x hx
    · exact hint
  linarith

/-- Derivative of the `c`-antiderivative built from the polynomial `JA`. -/
private lemma six_one_div_mul (D X : ℝ) : 1 / D * X = X / D := by
  rw [div_eq_mul_inv (1 : ℝ) D, one_mul, div_eq_mul_inv X D, mul_comm]

private lemma six_c_deriv_A {a b s c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (hQ : s - c ≠ 0) :
    HasDerivAt (fun x : ℝ => (44093 * (3 * x / (s - x) - 1 / 2) ^ 4 / 40000
        - 4079 * (3 * x / (s - x) - 1 / 2) ^ 3 / 30000
        + 87 * (3 * x / (s - x) - 1 / 2) ^ 2 / 10000
        + (3 * x / (s - x) - 1 / 2) / 5000) / (a * b * s))
      (3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
        - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
        + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2)) c := by
  have hq : HasDerivAt (fun x : ℝ => 3 * x / (s - x) - 1 / 2) (3 * s / (s - c) ^ 2) c := by
    have hden : HasDerivAt (fun x : ℝ => s - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub s
    have hnum : HasDerivAt (fun x : ℝ => 3 * x) 3 c := by
      simpa using (hasDerivAt_id c).const_mul (3 : ℝ)
    have hquot := hnum.div hden hQ
    have hquot' : HasDerivAt (fun x : ℝ => 3 * x / (s - x)) ((3 * s) / (s - c) ^ 2) c := by
      convert hquot using 1
      field_simp [hQ]
      ring
    exact hquot'.sub_const (1 / 2)
  have hJA := (six_JA_hasDerivAt (3 * c / (s - c) - 1 / 2)).comp c hq
  have hdiv := hJA.div_const (a * b * s)
  convert hdiv using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha, hb, hs]

/-- Derivative of the `c`-antiderivative built from the polynomial `JB`. -/
private lemma six_c_deriv_B {a b s c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (hQ : s - c ≠ 0) :
    HasDerivAt (fun x : ℝ => (-1913 * (3 * x / (s - x) - 1 / 2) ^ 5 / 25000
        + 13019 * (3 * x / (s - x) - 1 / 2) ^ 4 / 40000
        - 1126 * (3 * x / (s - x) - 1 / 2) ^ 3 / 1875
        + 6583 * (3 * x / (s - x) - 1 / 2) ^ 2 / 10000
        - 1867 * (3 * x / (s - x) - 1 / 2) / 10000
        + 633337 / 38400000) / (a * b * s))
      (3 * (-1913 * (3 * c / (s - c) - 1 / 2) ^ 4 / 5000
        + 13019 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
        - 1126 * (3 * c / (s - c) - 1 / 2) ^ 2 / 625
        + 6583 * (3 * c / (s - c) - 1 / 2) / 5000 - 1867 / 10000) / (a * b * (s - c) ^ 2)) c := by
  have hq : HasDerivAt (fun x : ℝ => 3 * x / (s - x) - 1 / 2) (3 * s / (s - c) ^ 2) c := by
    have hden : HasDerivAt (fun x : ℝ => s - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub s
    have hnum : HasDerivAt (fun x : ℝ => 3 * x) 3 c := by
      simpa using (hasDerivAt_id c).const_mul (3 : ℝ)
    have hquot := hnum.div hden hQ
    have hquot' : HasDerivAt (fun x : ℝ => 3 * x / (s - x)) ((3 * s) / (s - c) ^ 2) c := by
      convert hquot using 1
      field_simp [hQ]
      ring
    exact hquot'.sub_const (1 / 2)
  have hJB := (six_JB_hasDerivAt (3 * c / (s - c) - 1 / 2)).comp c hq
  have hdiv := hJB.div_const (a * b * s)
  convert hdiv using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha, hb, hs]

private lemma six_c_alg {a b c s w : ℝ} (hc : c ≠ 0) (hQ : s - c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (((2 * (3 * c / (s - c) - 1 / 2) + 1) / 2) * w) / (a * b * c * (s - c))
      = 3 * w / (a * b * (s - c) ^ 2) := by
  field_simp [hc, hQ, ha, hb]
  ring

private lemma six_PJA_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 44093 * f x ^ 3 / 10000 - 4079 * f x ^ 2 / 10000
      + 87 * f x / 5000 + 1 / 5000) t := by
  have h3 := ((hf.pow 3).const_mul (44093 : ℝ)).div_const 10000
  have h2 := ((hf.pow 2).const_mul (4079 : ℝ)).div_const 10000
  have h1 := (hf.const_mul (87 : ℝ)).div_const 5000
  have h0 : ContinuousOn (fun _ : ℝ => (1 / 5000 : ℝ)) t := continuousOn_const
  have h := ((h3.sub h2).add h1).add h0
  convert h using 1

private lemma six_PJB_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => -1913 * f x ^ 4 / 5000 + 13019 * f x ^ 3 / 10000
      - 1126 * f x ^ 2 / 625 + 6583 * f x / 5000 - 1867 / 10000) t := by
  have h4 := ((hf.pow 4).const_mul (1913 : ℝ)).div_const 5000
  have h3 := ((hf.pow 3).const_mul (13019 : ℝ)).div_const 10000
  have h2 := ((hf.pow 2).const_mul (1126 : ℝ)).div_const 625
  have h1 := (hf.const_mul (6583 : ℝ)).div_const 5000
  have h0 : ContinuousOn (fun _ : ℝ => (1867 / 10000 : ℝ)) t := continuousOn_const
  have h := (((h4.neg.add h3).sub h2).add h1).sub h0
  convert h using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  ring

private lemma six_R_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 21087 * f x ^ 10 / 112000 - 348203 * f x ^ 9 / 604800
      + 657887 * f x ^ 8 / 537600 - 2617 * f x ^ 7 / 2100 + 7751 * f x ^ 6 / 5760
      - 683 * f x ^ 5 / 600 + 9 * f x ^ 4 / 10) t := by
  have h10 := ((hf.pow 10).const_mul (21087 : ℝ)).div_const 112000
  have h9 := ((hf.pow 9).const_mul (348203 : ℝ)).div_const 604800
  have h8 := ((hf.pow 8).const_mul (657887 : ℝ)).div_const 537600
  have h7 := ((hf.pow 7).const_mul (2617 : ℝ)).div_const 2100
  have h6 := ((hf.pow 6).const_mul (7751 : ℝ)).div_const 5760
  have h5 := ((hf.pow 5).const_mul (683 : ℝ)).div_const 600
  have h4 := ((hf.pow 4).const_mul (9 : ℝ)).div_const 10
  have h := ((((((h10.sub h9).add h8).sub h7).add h6).sub h5).add h4)
  convert h using 1

private lemma six_Q6_cont2 {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => f x ^ 3 / 2 - 7 * f x ^ 4 / 16 + 5 * f x ^ 5 / 8
      - 97 * f x ^ 6 / 160 + 781 * f x ^ 7 / 1120) t :=
  six_Q6_cont hf

private lemma six_qc_cont {s L U : ℝ} (h : ∀ c ∈ Set.Icc L U, s - c ≠ 0) :
    ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2) (Set.Icc L U) := by
  have hnum : ContinuousOn (fun c : ℝ => 3 * c) (Set.Icc L U) := by fun_prop
  have hden : ContinuousOn (fun c : ℝ => s - c) (Set.Icc L U) := by fun_prop
  exact (hnum.div hden h).sub continuousOn_const

private lemma six_Ioo_split {L M U : ℝ} (hLM : L ≤ M) (hMU : M ≤ U) {F FA FB : ℝ → ℝ}
    (hFA : Set.EqOn F FA (Set.Ioo L M)) (hFB : Set.EqOn F FB (Set.Ioo M U))
    (hFAint : IntervalIntegrable FA MeasureTheory.volume L M)
    (hFBint : IntervalIntegrable FB MeasureTheory.volume M U) :
    (∫ x : ℝ, if L < x ∧ x < U then F x else 0)
      = (∫ x : ℝ, if L < x ∧ x < M then FA x else 0)
        + (∫ x : ℝ, if M < x ∧ x < U then FB x else 0) := by
  have hFAu : Set.EqOn FA F (Set.uIoo L M) := by
    rw [Set.uIoo_of_le hLM]
    intro x hx; exact (hFA hx).symm
  have hFBu : Set.EqOn FB F (Set.uIoo M U) := by
    rw [Set.uIoo_of_le hMU]
    intro x hx; exact (hFB hx).symm
  have hFintLM : IntervalIntegrable F MeasureTheory.volume L M := hFAint.congr_uIoo hFAu
  have hFintMU : IntervalIntegrable F MeasureTheory.volume M U := hFBint.congr_uIoo hFBu
  rw [six_Ioo_indicator L U F (hLM.trans hMU),
      six_Ioo_indicator L M FA hLM, six_Ioo_indicator M U FB hMU]
  rw [← intervalIntegral.integral_add_adjacent_intervals hFintLM hFintMU]
  congr 1
  · exact intervalIntegral.integral_congr_Ioo_of_le hLM hFA
  · exact intervalIntegral.integral_congr_Ioo_of_le hMU hFB

private lemma six_JA_zero_val :
    44093 * (0 : ℝ) ^ 4 / 40000 - 4079 * (0 : ℝ) ^ 3 / 30000
      + 87 * (0 : ℝ) ^ 2 / 10000 + (0 : ℝ) / 5000 = 0 := by norm_num

private lemma six_JB_one_val :
    -1913 * (1 : ℝ) ^ 5 / 25000 + 13019 * (1 : ℝ) ^ 4 / 40000
      - 1126 * (1 : ℝ) ^ 3 / 1875 + 6583 * (1 : ℝ) ^ 2 / 10000
      - 1867 * (1 : ℝ) / 10000 + 633337 / 38400000 = 5242169 / 38400000 := by norm_num

private lemma six_JA_JB_quarter :
    44093 * ((1/4 : ℝ)) ^ 4 / 40000 - 4079 * ((1/4 : ℝ)) ^ 3 / 30000
      + 87 * ((1/4 : ℝ)) ^ 2 / 10000 + ((1/4 : ℝ)) / 5000
    = -1913 * ((1/4 : ℝ)) ^ 5 / 25000 + 13019 * ((1/4 : ℝ)) ^ 4 / 40000
      - 1126 * ((1/4 : ℝ)) ^ 3 / 1875 + 6583 * ((1/4 : ℝ)) ^ 2 / 10000
      - 1867 * ((1/4 : ℝ)) / 10000 + 633337 / 38400000 := by norm_num

private lemma six_R_quarter_val :
    21087 * (1/2 : ℝ) ^ 10 / 112000 - 348203 * (1/2 : ℝ) ^ 9 / 604800
      + 657887 * (1/2 : ℝ) ^ 8 / 537600 - 2617 * (1/2 : ℝ) ^ 7 / 2100
      + 7751 * (1/2 : ℝ) ^ 6 / 5760 - 683 * (1/2 : ℝ) ^ 5 / 600
      + 9 * (1/2 : ℝ) ^ 4 / 10 = 221756993 / 6193152000 := by norm_num

private lemma six_Q6_half_val :
    (1/2 : ℝ) ^ 3 / 2 - 7 * (1/2 : ℝ) ^ 4 / 16 + 5 * (1/2 : ℝ) ^ 5 / 8
      - 97 * (1/2 : ℝ) ^ 6 / 160 + 781 * (1/2 : ℝ) ^ 7 / 1120 = 7263 / 143360 := by norm_num

private lemma six_qc_at_seven {s : ℝ} (hs : s ≠ 0) :
    3 * (s / 7) / (s - s / 7) - 1 / 2 = 0 := by
  field_simp [hs]
  ring

private lemma six_qc_at_five {s : ℝ} (hs : s ≠ 0) :
    3 * (s / 5) / (s - s / 5) - 1 / 2 = 1 / 4 := by
  field_simp [hs]
  ring

private lemma six_qc_at_three {s : ℝ} (hs : s ≠ 0) :
    3 * (s / 3) / (s - s / 3) - 1 / 2 = 1 := by
  field_simp [hs]
  ring

private lemma six_qc_bounds_A {s c : ℝ} (hs : 0 < s) (hc0 : s / 7 ≤ c) (hc1 : c ≤ s / 5) :
    0 ≤ 3 * c / (s - c) - 1 / 2 ∧ 3 * c / (s - c) - 1 / 2 ≤ 1 / 4 := by
  have hden : 0 < s - c := by linarith
  constructor
  · have h : (1 / 2 : ℝ) ≤ 3 * c / (s - c) := by
      rw [le_div_iff₀ hden]; linarith
    linarith
  · have h : 3 * c / (s - c) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ hden]; linarith
    linarith

private lemma six_qc_bounds_B {s c : ℝ} (hs : 0 < s) (hc0 : s / 5 ≤ c) (hc1 : c ≤ s / 3) :
    1 / 4 ≤ 3 * c / (s - c) - 1 / 2 ∧ 3 * c / (s - c) - 1 / 2 ≤ 1 := by
  have hden : 0 < s - c := by linarith
  constructor
  · have h : (3 / 4 : ℝ) ≤ 3 * c / (s - c) := by
      rw [le_div_iff₀ hden]; linarith
    linarith
  · have h : 3 * c / (s - c) ≤ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hden]; linarith
    linarith

private lemma six_R_nonneg_at {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4) :
    0 ≤ 21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800
      + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100
      + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600
      + 9 * (2 * q) ^ 4 / 10 := by
  apply six_R_nonneg
  · linarith
  · linarith

private lemma six_GB_nonneg_at {q : ℝ} (hq0 : 1 / 4 ≤ q) (hq1 : q ≤ 1) :
    let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
    0 ≤ 221756993 / 6193152000 + 6 * (7263 / 143360 : ℝ) * (2 * zl + (347 / 420) * zl ^ 3) := by
  intro zl
  have hq2 : 0 < q + 2 := by linarith
  have hzl0 : 0 ≤ zl := by
    rw [show zl = (4*q-1)/(2*(q+2)) from rfl]
    apply div_nonneg <;> linarith
  have hzl1 : zl ≤ 1 / 2 := by
    rw [show zl = (4*q-1)/(2*(q+2)) from rfl, div_le_iff₀ (by positivity)]
    linarith
  have h : 0 ≤ 2 * zl + (347 / 420) * zl ^ 3 := by positivity
  positivity


set_option maxHeartbeats 2000000 in
private lemma six_c_outer_le (a b : ℝ) :
    let s : ℝ := 1 - a - b
    let qf : ℝ → ℝ := fun c => 3 * c / (s - c) - 1 / 2
    let Q6 : ℝ → ℝ := fun z => z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8
      - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120
    let R : ℝ → ℝ := fun z => 21087 * z ^ 10 / 112000 - 348203 * z ^ 9 / 604800
      + 657887 * z ^ 8 / 537600 - 2617 * z ^ 7 / 2100 + 7751 * z ^ 6 / 5760
      - 683 * z ^ 5 / 600 + 9 * z ^ 4 / 10
    let JA : ℝ → ℝ := fun q => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
      + 87 * q ^ 2 / 10000 + q / 5000
    let JB : ℝ → ℝ := fun q => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
      - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
      + 633337 / 38400000
    (∫ c : ℝ, if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < c then
        1 / (a * b * c * (1 - a - b - c)) *
          (if c / (1 - a - b - c) ≤ 1 / 4 then R (2 * qf c)
           else R (1 / 2) + 6 * Q6 (1 / 2) *
             (2 * ((4 * qf c - 1) / (2 * (qf c + 2)))
              + (347 / 420) * ((4 * qf c - 1) / (2 * (qf c + 2))) ^ 3)) else 0)
    ≤ if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
        (1 / (a * b * s)) *
          (if b ≤ s / 5 then JA (qf b) else if b ≤ s / 3 then JB (qf b) else JB 1) else 0 := by
  intro s qf Q6 R JA JB
  have hsdef : s = 1 - a - b := rfl
  have hqfdef : qf = fun c => 3 * c / (s - c) - 1 / 2 := rfl
  have hQ6def : Q6 = fun z : ℝ => z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8
      - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120 := rfl
  have hRdef : R = fun z : ℝ => 21087 * z ^ 10 / 112000 - 348203 * z ^ 9 / 604800
      + 657887 * z ^ 8 / 537600 - 2617 * z ^ 7 / 2100 + 7751 * z ^ 6 / 5760
      - 683 * z ^ 5 / 600 + 9 * z ^ 4 / 10 := rfl
  have hJAdef : JA = fun q : ℝ => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
      + 87 * q ^ 2 / 10000 + q / 5000 := rfl
  have hJBdef : JB = fun q : ℝ => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
      - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
      + 633337 / 38400000 := rfl
  let F : ℝ → ℝ := fun c => 1 / (a * b * c * (1 - a - b - c)) *
      (if c / (1 - a - b - c) ≤ 1 / 4 then R (2 * qf c)
       else R (1 / 2) + 6 * Q6 (1 / 2) *
         (2 * ((4 * qf c - 1) / (2 * (qf c + 2)))
          + (347 / 420) * ((4 * qf c - 1) / (2 * (qf c + 2))) ^ 3))
  change (∫ c : ℝ, if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < c then F c else 0) ≤ _
  by_cases hbase : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b
  · obtain ⟨hb0, hba, ha2, ha3, h8⟩ := hbase
    have ha0 : 0 < a := by linarith
    have hs0 : 0 < s := by rw [hsdef]; linarith
    have hsne : s ≠ 0 := hs0.ne'
    have hane : a ≠ 0 := ha0.ne'
    have hbne : b ≠ 0 := hb0.ne'
    have hcond : ∀ c : ℝ, (0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c) ↔ (s / 7 < c ∧ c < min b (s / 3)) := by
      intro c
      constructor
      · rintro ⟨hc0, hcb, hba', ha2', ha3', habc, hc6⟩
        refine ⟨?_, lt_min hcb ?_⟩
        · rw [hsdef]; linarith
        · rw [hsdef]; linarith
      · rintro ⟨hL, hU⟩
        have hcb : c < b := lt_of_lt_of_le hU (min_le_left _ _)
        have hcs3 : c < s / 3 := lt_of_lt_of_le hU (min_le_right _ _)
        have hc0 : 0 < c := by linarith
        refine ⟨hc0, hcb, hba, ha2, ha3, ?_, ?_⟩
        · rw [hsdef] at hcs3; linarith
        · rw [hsdef] at hL; linarith
    have hrew : (∫ c : ℝ, if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c then F c else 0)
        = ∫ c : ℝ, if s / 7 < c ∧ c < min b (s / 3) then F c else 0 := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with c
      by_cases h : s / 7 < c ∧ c < min b (s / 3)
      · rw [if_pos ((hcond c).mpr h), if_pos h]
      · rw [if_neg (fun hh => h ((hcond c).mp hh)), if_neg h]
    rw [hrew]
    set U := min b (s / 3) with hUdef
    have hLU : s / 7 ≤ U := by
      rw [hUdef]
      apply le_of_lt
      apply lt_min
      · rw [hsdef]; linarith
      · linarith
    have hU3 : U ≤ s / 3 := by rw [hUdef]; exact min_le_right _ _
    have hUpos : 0 < U := by linarith
    by_cases hcase : U ≤ s / 5
    · -- Case A: U = b and b <= s/5
      have hUeq : U = b := by
        by_cases hb3 : b ≤ s / 3
        · rw [hUdef, min_eq_left hb3]
        · exfalso
          have hmin : min b (s / 3) = s / 3 := min_eq_right (le_of_not_ge hb3)
          rw [hUdef, hmin] at hcase
          linarith [hs0]
      have hb5 : b ≤ s / 5 := by rw [← hUeq]; exact hcase
      have hb6 : b ≤ (1 - a) / 6 := by rw [hsdef] at hb5; linarith
      have hrewA : (∫ c : ℝ, if s / 7 < c ∧ c < U then F c else 0)
          = ∫ c : ℝ, if s / 7 < c ∧ c < U then R (2 * qf c) / (a * b * c * (s - c)) else 0 := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with c
        by_cases h : s / 7 < c ∧ c < U
        · have hcU5 : c < s / 5 := by linarith [h.2, hcase]
          have hden : 0 < s - c := by linarith
          have hcq : c / (1 - a - b - c) ≤ 1 / 4 := by
            have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
            rw [hQeq, div_le_iff₀ hden]
            linarith
          simp only [if_pos h, if_pos hcq, F]
          have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
          rw [hQeq]
          exact six_one_div_mul _ _
        · rw [if_neg h, if_neg h]
      rw [hrewA]
      let PJA : ℝ → ℝ := fun q => 44093 * q ^ 3 / 10000 - 4079 * q ^ 2 / 10000
        + 87 * q / 5000 + 1 / 5000
      let gA : ℝ → ℝ := fun c => 3 * PJA (qf c) / (a * b * (s - c) ^ 2)
      let GA : ℝ → ℝ := fun c => JA (qf c) / (a * b * s)
      have hPJAeq : PJA = fun q : ℝ => 44093 * q ^ 3 / 10000 - 4079 * q ^ 2 / 10000
          + 87 * q / 5000 + 1 / 5000 := rfl
      have hbA := six_interval_le_antideriv_nonneg (L := s / 7) (U := U)
        (f := fun c => R (2 * qf c) / (a * b * c * (s - c))) (g := gA) (F := GA) hLU
        (by
          intro c hc
          have hc0 : 0 < c := by have := hc.1; linarith
          have hcs : 0 < s - c := by have := hc.2; linarith
          have hq := six_qc_bounds_A hs0 (le_of_lt hc.1) (by
            have := hc.2; linarith)
          have hR0 := six_R_nonneg_at hq.1 hq.2
          have hden : 0 < a * b * c * (s - c) := by positivity
          exact div_nonneg hR0 hden.le)
        (by
          have hqcont : ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2)
              (Set.Icc (s / 7) U) := by
            apply six_qc_cont
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hU3]
            exact hcs.ne'
          have hp := six_PJA_cont hqcont
          have hdencont : ContinuousOn (fun c : ℝ => a * b * (s - c) ^ 2)
              (Set.Icc (s / 7) U) := by fun_prop
          have hdiv := (hp.const_mul 3).div hdencont (by
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hU3]
            have : 0 < a * b * (s - c) ^ 2 := by positivity
            exact this.ne')
          have hfun : (fun c : ℝ => 3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
              - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
              + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2))
              = gA := by
            funext c
            simp only [gA, PJA, hqfdef]
          rw [← hfun]
          exact hdiv)
        (by
          intro c hc
          have hc0 : 0 < c := by have := hc.1; linarith
          have hcs : 0 < s - c := by have := hc.2; linarith
          have hden : 0 < a * b * c * (s - c) := by positivity
          have hq := six_qc_bounds_A hs0 hc.1 (by linarith [hc.2, hcase])
          have hle := six_R_le_PJA hq.1 hq.2
          have hdiv := div_le_div_of_nonneg_right hle hden.le
          have halg := six_c_alg (a := a) (b := b) (c := c) (s := s)
            (w := 44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
              - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
              + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000)
            hc0.ne' hcs.ne' hane hbne
          rw [halg] at hdiv
          have hfun : gA c = 3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
              - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
              + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2) := by
            simp only [gA, PJA, hqfdef]
          rw [hfun]
          simpa only [hqfdef] using hdiv)
        (by
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hU3]
          have hder := six_c_deriv_A (a := a) (b := b) (s := s) (c := c)
            hane hbne hsne hcs.ne'
          have hfun : GA = fun x : ℝ => (44093 * (3 * x / (s - x) - 1 / 2) ^ 4 / 40000
              - 4079 * (3 * x / (s - x) - 1 / 2) ^ 3 / 30000
              + 87 * (3 * x / (s - x) - 1 / 2) ^ 2 / 10000
              + (3 * x / (s - x) - 1 / 2) / 5000) / (a * b * s) := by
            funext x
            simp only [GA, JA, hqfdef, hJAdef]
          rw [hfun]
          convert hder using 1)
      have hGAU : GA U = JA (qf b) / (a * b * s) := by
        simp only [GA, hUeq]
      have hGAL : GA (s / 7) = 0 := by
        simp only [GA]
        have hq0 : qf (s / 7) = 0 := by
          simp only [hqfdef]
          exact six_qc_at_seven hsne
        rw [hq0]
        have hz : JA 0 = 0 := by
          simp only [hJAdef]
          exact six_JA_zero_val
        rw [hz]
        simp
      have hbA' : (∫ c : ℝ, if s / 7 < c ∧ c < U then
            R (2 * qf c) / (a * b * c * (s - c)) else 0) ≤ JA (qf b) / (a * b * s) := by
        rw [hGAU, hGAL, sub_zero] at hbA
        exact hbA
      rw [if_pos ⟨hb0, hba, ha2, ha3, h8⟩, if_pos hb5]
      refine hbA'.trans ?_
      rw [div_eq_mul_inv, one_div]
      exact le_of_eq (mul_comm (JA (qf b)) ((a * b * s)⁻¹))
    · -- Case B: s/5 < U
      have hUgts : s / 5 < U := lt_of_not_ge hcase
      have hUle_b : U ≤ b := by rw [hUdef]; exact min_le_left _ _
      have hbgts5 : s / 5 < b := lt_of_lt_of_le hUgts hUle_b
      have hb5f : ¬ b ≤ s / 5 := by linarith
      have hMlu : s / 7 ≤ s / 5 := by linarith [hs0]
      have hMU : s / 5 ≤ U := le_of_lt hUgts
      let zl : ℝ → ℝ := fun c => (4 * qf c - 1) / (2 * (qf c + 2))
      let FA : ℝ → ℝ := fun c => R (2 * qf c) / (a * b * c * (s - c))
      let FB : ℝ → ℝ := fun c => (R (1 / 2) + 6 * Q6 (1 / 2) *
        (2 * zl c + (347 / 420) * zl c ^ 3)) / (a * b * c * (s - c))
      let gA : ℝ → ℝ := fun c => 3 * (44093 * (qf c) ^ 3 / 10000
        - 4079 * (qf c) ^ 2 / 10000 + 87 * (qf c) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2)
      let gB : ℝ → ℝ := fun c => 3 * (-1913 * (qf c) ^ 4 / 5000
        + 13019 * (qf c) ^ 3 / 10000 - 1126 * (qf c) ^ 2 / 625
        + 6583 * (qf c) / 5000 - 1867 / 10000) / (a * b * (s - c) ^ 2)
      let GA : ℝ → ℝ := fun c => JA (qf c) / (a * b * s)
      let GB : ℝ → ℝ := fun c => JB (qf c) / (a * b * s)
      have hFAeq : Set.EqOn F FA (Set.Ioo (s / 7) (s / 5)) := by
        intro c hc
        have hcU : c < U := by linarith [hc.2, hMU]
        have hden : 0 < s - c := by linarith [hc.1, hs0]
        have hcq : c / (1 - a - b - c) ≤ 1 / 4 := by
          have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
          rw [hQeq, div_le_iff₀ hden]; linarith [hc.2]
        simp only [F, FA, if_pos hcq]
        have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
        rw [hQeq]
        exact six_one_div_mul _ _
      have hFBeq : Set.EqOn F FB (Set.Ioo (s / 5) U) := by
        intro c hc
        have hden : 0 < s - c := by linarith [hc.2, hU3, hs0]
        have hcq : ¬ c / (1 - a - b - c) ≤ 1 / 4 := by
          have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
          have hgt : (1 / 4 : ℝ) < c / (s - c) := by
            rw [lt_div_iff₀ hden]; linarith [hc.1]
          rw [hQeq]; linarith
        simp only [F, FB, zl, if_neg hcq]
        have hQeq : 1 - a - b - c = s - c := by rw [hsdef]
        rw [hQeq]
        exact six_one_div_mul _ _
      have hFAint : IntervalIntegrable FA MeasureTheory.volume (s / 7) (s / 5) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hMlu]
        have hqcont : ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2)
            (Set.Icc (s / 7) (s / 5)) := by
          apply six_qc_cont
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hs0]
          exact hcs.ne'
        have h2q : ContinuousOn (fun c : ℝ => 2 * (3 * c / (s - c) - 1 / 2))
            (Set.Icc (s / 7) (s / 5)) := hqcont.const_mul 2
        have hnum : ContinuousOn (fun c : ℝ => R (2 * qf c)) (Set.Icc (s / 7) (s / 5)) := by
          have h2q' : ContinuousOn (fun c : ℝ => 2 * (3 * c / (s - c) - 1 / 2))
              (Set.Icc (s / 7) (s / 5)) := hqcont.const_mul 2
          have hR := six_R_cont (f := fun c : ℝ => 2 * (3 * c / (s - c) - 1 / 2))
            (t := Set.Icc (s / 7) (s / 5)) h2q'
          convert hR using 1
        have hdencont : ContinuousOn (fun c : ℝ => a * b * c * (s - c))
            (Set.Icc (s / 7) (s / 5)) := by fun_prop
        exact hnum.div hdencont (by
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hs0]
          have hc0 : 0 < c := by linarith [hc.1, hs0]
          have : 0 < a * b * c * (s - c) := by positivity
          exact this.ne')
      have hFBint : IntervalIntegrable FB MeasureTheory.volume (s / 5) U := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hMU]
        have hqcont : ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2)
            (Set.Icc (s / 5) U) := by
          apply six_qc_cont
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hU3, hs0]
          exact hcs.ne'
        have hzlcont : ContinuousOn (fun c : ℝ => (4 * (3 * c / (s - c) - 1 / 2) - 1)
            / (2 * (3 * c / (s - c) - 1 / 2 + 2))) (Set.Icc (s / 5) U) := by
          apply ContinuousOn.div
          · fun_prop
          · fun_prop
          · intro c hc
            have hqc := six_qc_bounds_B (c := c) hs0 (by linarith [hc.1]) (by linarith [hc.2, hU3])
            have : 0 < 3 * c / (s - c) - 1 / 2 + 2 := by linarith
            positivity
        have hpoly : ContinuousOn (fun c : ℝ => 2 * ((4 * (3 * c / (s - c) - 1 / 2) - 1)
            / (2 * (3 * c / (s - c) - 1 / 2 + 2)))
            + (347 / 420) * ((4 * (3 * c / (s - c) - 1 / 2) - 1)
            / (2 * (3 * c / (s - c) - 1 / 2 + 2))) ^ 3) (Set.Icc (s / 5) U) := by
          have h1 := hzlcont.const_mul 2
          have h3 := (hzlcont.pow 3).const_mul (347 / 420)
          convert h1.add h3 using 1
        have hnum : ContinuousOn (fun c : ℝ => R (1 / 2) + 6 * Q6 (1 / 2) *
            (2 * ((4 * (3 * c / (s - c) - 1 / 2) - 1) / (2 * (3 * c / (s - c) - 1 / 2 + 2)))
              + (347 / 420) * ((4 * (3 * c / (s - c) - 1 / 2) - 1)
                / (2 * (3 * c / (s - c) - 1 / 2 + 2))) ^ 3)) (Set.Icc (s / 5) U) := by
          exact continuousOn_const.add (continuousOn_const.mul hpoly)
        have hdencont : ContinuousOn (fun c : ℝ => a * b * c * (s - c))
            (Set.Icc (s / 5) U) := by fun_prop
        have hdiv := hnum.div hdencont (by
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hU3, hs0]
          have hc0 : 0 < c := by linarith [hc.1, hs0]
          have : 0 < a * b * c * (s - c) := by positivity
          exact this.ne')
        have hfun : (fun c : ℝ => (R (1 / 2) + 6 * Q6 (1 / 2) *
            (2 * ((4 * (3 * c / (s - c) - 1 / 2) - 1) / (2 * (3 * c / (s - c) - 1 / 2 + 2)))
              + (347 / 420) * ((4 * (3 * c / (s - c) - 1 / 2) - 1)
                / (2 * (3 * c / (s - c) - 1 / 2 + 2))) ^ 3)) / (a * b * c * (s - c))) = FB := by
          funext c
          simp only [FB, zl, hqfdef]
        rw [← hfun]
        exact hdiv
      have hsplit := six_Ioo_split hMlu hMU hFAeq hFBeq hFAint hFBint
      have hpartA : (∫ c : ℝ, if s / 7 < c ∧ c < s / 5 then FA c else 0)
          ≤ JA (1 / 4) / (a * b * s) := by
        have hqcont : ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2)
            (Set.Icc (s / 7) (s / 5)) := by
          apply six_qc_cont
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hs0]
          exact hcs.ne'
        have hp := six_PJA_cont hqcont
        have hdencont : ContinuousOn (fun c : ℝ => a * b * (s - c) ^ 2)
            (Set.Icc (s / 7) (s / 5)) := by fun_prop
        have hgcont : ContinuousOn gA (Set.Icc (s / 7) (s / 5)) := by
          have hdiv := (hp.const_mul 3).div hdencont (by
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hs0]
            have : 0 < a * b * (s - c) ^ 2 := by positivity
            exact this.ne')
          have hfun : (fun c : ℝ => 3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
              - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
              + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2))
              = gA := by
            funext c
            simp only [gA, hqfdef]
          rw [← hfun]
          exact hdiv
        have hbA := six_interval_le_antideriv_nonneg (L := s / 7) (U := s / 5)
          (f := FA) (g := gA) (F := GA) hMlu
          (by
            intro c hc
            have hc0 : 0 < c := by have := hc.1; linarith
            have hcs : 0 < s - c := by have := hc.2; linarith
            have hq := six_qc_bounds_A hs0 (le_of_lt hc.1) (le_of_lt hc.2)
            have hR0 := six_R_nonneg_at hq.1 hq.2
            have hden : 0 < a * b * c * (s - c) := by positivity
            exact div_nonneg hR0 hden.le)
          hgcont
          (by
            intro c hc
            have hc0 : 0 < c := by have := hc.1; linarith
            have hcs : 0 < s - c := by have := hc.2; linarith
            have hden : 0 < a * b * c * (s - c) := by positivity
            have hq := six_qc_bounds_A hs0 hc.1 hc.2
            have hle := six_R_le_PJA hq.1 hq.2
            have hdiv := div_le_div_of_nonneg_right hle hden.le
            have halg := six_c_alg (a := a) (b := b) (c := c) (s := s)
              (w := 44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
                + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000)
              hc0.ne' hcs.ne' hane hbne
            rw [halg] at hdiv
            have hfun : gA c = 3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
                + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2) := by
              simp only [gA, hqfdef]
            rw [hfun]
            simpa only [FA, hqfdef] using hdiv)
          (by
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hs0]
            have hder := six_c_deriv_A (a := a) (b := b) (s := s) (c := c)
              hane hbne hsne hcs.ne'
            have hfun : GA = fun x : ℝ => (44093 * (3 * x / (s - x) - 1 / 2) ^ 4 / 40000
                - 4079 * (3 * x / (s - x) - 1 / 2) ^ 3 / 30000
                + 87 * (3 * x / (s - x) - 1 / 2) ^ 2 / 10000
                + (3 * x / (s - x) - 1 / 2) / 5000) / (a * b * s) := by
              rfl
            rw [hfun]
            have hgA : gA c = 3 * (44093 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 4079 * (3 * c / (s - c) - 1 / 2) ^ 2 / 10000
                + 87 * (3 * c / (s - c) - 1 / 2) / 5000 + 1 / 5000) / (a * b * (s - c) ^ 2) := by
              simp only [gA, hqfdef]
            rw [hgA]
            exact hder)
        have h1 : GA (s / 5) = JA (1 / 4) / (a * b * s) := by
          simp only [GA]
          have hq : qf (s / 5) = 1 / 4 := by simp only [hqfdef]; exact six_qc_at_five hsne
          rw [hq]
        have h2 : GA (s / 7) = 0 := by
          simp only [GA]
          have hq : qf (s / 7) = 0 := by simp only [hqfdef]; exact six_qc_at_seven hsne
          rw [hq]
          have hz : JA 0 = 0 := by simp only [hJAdef]; exact six_JA_zero_val
          rw [hz]; simp
        rw [h1, h2, sub_zero] at hbA
        exact hbA
      have hpartB : (∫ c : ℝ, if s / 5 < c ∧ c < U then FB c else 0)
          ≤ JB (qf U) / (a * b * s) - JB (1 / 4) / (a * b * s) := by
        have hqcont : ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2)
            (Set.Icc (s / 5) U) := by
          apply six_qc_cont
          intro c hc
          have hcs : 0 < s - c := by linarith [hc.2, hU3, hs0]
          exact hcs.ne'
        have hp := six_PJB_cont hqcont
        have hdencont : ContinuousOn (fun c : ℝ => a * b * (s - c) ^ 2)
            (Set.Icc (s / 5) U) := by fun_prop
        have hgcont : ContinuousOn gB (Set.Icc (s / 5) U) := by
          have hdiv := (hp.const_mul 3).div hdencont (by
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hU3, hs0]
            have : 0 < a * b * (s - c) ^ 2 := by positivity
            exact this.ne')
          have hfun : (fun c : ℝ => 3 * (-1913 * (3 * c / (s - c) - 1 / 2) ^ 4 / 5000
              + 13019 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
              - 1126 * (3 * c / (s - c) - 1 / 2) ^ 2 / 625
              + 6583 * (3 * c / (s - c) - 1 / 2) / 5000 - 1867 / 10000)
              / (a * b * (s - c) ^ 2)) = gB := by
            funext c
            simp only [gB, hqfdef]
          rw [← hfun]
          exact hdiv
        have hbB := six_interval_le_antideriv_nonneg (L := s / 5) (U := U)
          (f := FB) (g := gB) (F := GB) hMU
          (by
            intro c hc
            have hc0 : 0 < c := by have := hc.1; linarith
            have hcs : 0 < s - c := by have := hc.2; linarith [hU3]
            have hq := six_qc_bounds_B (c := c) hs0 (le_of_lt hc.1) (by linarith [hc.2, hU3])
            have hGB0 := six_GB_nonneg_at (q := qf c) hq.1 hq.2
            dsimp only at hGB0
            have hzl_eq : (4 * qf c - 1) / (2 * (qf c + 2)) = zl c := by simp only [zl]
            rw [hzl_eq] at hGB0
            have hR : R (1 / 2) = 221756993 / 6193152000 := by
              simp only [hRdef]; exact six_R_quarter_val
            have hQ : Q6 (1 / 2) = 7263 / 143360 := by
              simp only [hQ6def]; exact six_Q6_half_val
            have hden : 0 < a * b * c * (s - c) := by positivity
            simp only [FB]
            rw [hR, hQ]
            exact div_nonneg hGB0 hden.le)
          hgcont
          (by
            intro c hc
            have hc0 : 0 < c := by have := hc.1; linarith
            have hcs : 0 < s - c := by have := hc.2; linarith [hU3]
            have hden : 0 < a * b * c * (s - c) := by positivity
            have hq := six_qc_bounds_B (c := c) hs0 hc.1 (by linarith [hc.2, hU3])
            have hle := six_GB_le_PJB (q := qf c) hq.1 hq.2
            dsimp only at hle
            have hzl_eq : (4 * qf c - 1) / (2 * (qf c + 2)) = zl c := by simp only [zl]
            rw [hzl_eq] at hle
            have hR : R (1 / 2) = 221756993 / 6193152000 := by
              simp only [hRdef]; exact six_R_quarter_val
            have hQ : Q6 (1 / 2) = 7263 / 143360 := by
              simp only [hQ6def]; exact six_Q6_half_val
            have hleR : R (1 / 2) + 6 * Q6 (1 / 2) * (2 * zl c + (347 / 420) * zl c ^ 3)
                ≤ ((2 * qf c + 1) / 2) * (-1913 * qf c ^ 4 / 5000
                  + 13019 * qf c ^ 3 / 10000 - 1126 * qf c ^ 2 / 625
                  + 6583 * qf c / 5000 - 1867 / 10000) := by
              rw [hR, hQ]
              exact hle
            have hdiv := div_le_div_of_nonneg_right hleR hden.le
            have halg := six_c_alg (a := a) (b := b) (c := c) (s := s)
              (w := -1913 * (3 * c / (s - c) - 1 / 2) ^ 4 / 5000
                + 13019 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 1126 * (3 * c / (s - c) - 1 / 2) ^ 2 / 625
                + 6583 * (3 * c / (s - c) - 1 / 2) / 5000 - 1867 / 10000)
              hc0.ne' hcs.ne' hane hbne
            rw [halg] at hdiv
            have hfun : gB c = 3 * (-1913 * (3 * c / (s - c) - 1 / 2) ^ 4 / 5000
                + 13019 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 1126 * (3 * c / (s - c) - 1 / 2) ^ 2 / 625
                + 6583 * (3 * c / (s - c) - 1 / 2) / 5000 - 1867 / 10000)
                / (a * b * (s - c) ^ 2) := by
              simp only [gB, hqfdef]
            rw [hfun]
            simp only [FB]
            exact hdiv)
          (by
            intro c hc
            have h1 : c ≤ s / 3 := le_trans hc.2 hU3
            have hcs : 0 < s - c := by linarith only [h1, hs0]
            have hder := six_c_deriv_B (a := a) (b := b) (s := s) (c := c)
              hane hbne hsne hcs.ne'
            have hfun : GB = fun x : ℝ => (-1913 * (3 * x / (s - x) - 1 / 2) ^ 5 / 25000
                + 13019 * (3 * x / (s - x) - 1 / 2) ^ 4 / 40000
                - 1126 * (3 * x / (s - x) - 1 / 2) ^ 3 / 1875
                + 6583 * (3 * x / (s - x) - 1 / 2) ^ 2 / 10000
                - 1867 * (3 * x / (s - x) - 1 / 2) / 10000
                + 633337 / 38400000) / (a * b * s) := by
              rfl
            rw [hfun]
            have hgB : gB c = 3 * (-1913 * (3 * c / (s - c) - 1 / 2) ^ 4 / 5000
                + 13019 * (3 * c / (s - c) - 1 / 2) ^ 3 / 10000
                - 1126 * (3 * c / (s - c) - 1 / 2) ^ 2 / 625
                + 6583 * (3 * c / (s - c) - 1 / 2) / 5000 - 1867 / 10000)
                / (a * b * (s - c) ^ 2) := by
              simp only [gB, hqfdef]
            rw [hgB]
            exact hder)
        have h1 : GB U = JB (qf U) / (a * b * s) := by simp only [GB]
        have h2 : GB (s / 5) = JB (1 / 4) / (a * b * s) := by
          simp only [GB]
          have hq : qf (s / 5) = 1 / 4 := by simp only [hqfdef]; exact six_qc_at_five hsne
          rw [hq]
        rw [h1, h2] at hbB
        exact hbB
      have hsum := add_le_add hpartA hpartB
      refine (le_of_eq hsplit).trans ?_
      refine hsum.trans ?_
      rw [if_pos ⟨hb0, hba, ha2, ha3, h8⟩]
      have hcombine : JA (1 / 4) / (a * b * s)
          + (JB (qf U) / (a * b * s) - JB (1 / 4) / (a * b * s))
          = (1 / (a * b * s)) * JB (qf U) := by
        have hq' : JA (1 / 4) = JB (1 / 4) := by
          simp only [hJAdef, hJBdef]
          exact six_JA_JB_quarter
        rw [hq']
        simp only [div_eq_mul_inv]
        ring
      rw [hcombine]
      congr 1
      by_cases hb3 : b ≤ s / 3
      · have hUeq : U = b := by rw [hUdef, min_eq_left hb3]
        rw [if_neg hb5f, if_pos hb3, hUeq]
      · have hUeq : U = s / 3 := by rw [hUdef, min_eq_right (le_of_not_ge hb3)]
        rw [if_neg hb5f, if_neg hb3, hUeq]
        have hq3 : qf (s / 3) = 1 := by simp only [hqfdef]; exact six_qc_at_three hsne
        rw [hq3]
  · rw [if_neg hbase]
    have hzero : (∫ c : ℝ, if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c then F c else 0) = 0 := by
      have hfun : (fun c : ℝ => if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
          a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c then F c else 0) = fun _ => 0 := by
        funext c
        rw [if_neg]
        rintro ⟨hc0, hcb, hba', ha2', ha3', habc, hc6⟩
        exact hbase ⟨by linarith, hba', ha2', ha3', by linarith⟩
      rw [hfun, MeasureTheory.integral_zero]
    rw [hzero]



private lemma six_JA_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 44093 * f x ^ 4 / 40000 - 4079 * f x ^ 3 / 30000
      + 87 * f x ^ 2 / 10000 + f x / 5000) t := by
  have h4 := ((hf.pow 4).const_mul (44093 : ℝ)).div_const 40000
  have h3 := ((hf.pow 3).const_mul (4079 : ℝ)).div_const 30000
  have h2 := ((hf.pow 2).const_mul (87 : ℝ)).div_const 10000
  have h1 := hf.div_const 5000
  have h := ((h4.sub h3).add h2).add h1
  convert h using 1

private lemma six_JB_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => -1913 * f x ^ 5 / 25000 + 13019 * f x ^ 4 / 40000
      - 1126 * f x ^ 3 / 1875 + 6583 * f x ^ 2 / 10000 - 1867 * f x / 10000
      + 633337 / 38400000) t := by
  have h5 := ((hf.pow 5).const_mul (1913 : ℝ)).div_const 25000
  have h4 := ((hf.pow 4).const_mul (13019 : ℝ)).div_const 40000
  have h3 := ((hf.pow 3).const_mul (1126 : ℝ)).div_const 1875
  have h2 := ((hf.pow 2).const_mul (6583 : ℝ)).div_const 10000
  have h1 := (hf.const_mul (1867 : ℝ)).div_const 10000
  have h0 : ContinuousOn (fun _ : ℝ => (633337 / 38400000 : ℝ)) t := continuousOn_const
  have h := ((((h5.neg.add h4).sub h3).add h2).sub h1).add h0
  convert h using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  ring

private lemma six_Dk_cont {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 1219 * f x ^ 4 / 10000 - 3571 * f x ^ 3 / 10000
      + 4313 * f x ^ 2 / 10000 - 188 * f x / 625 + 1431 / 10000) t := by
  have h4 := ((hf.pow 4).const_mul (1219 : ℝ)).div_const 10000
  have h3 := ((hf.pow 3).const_mul (3571 : ℝ)).div_const 10000
  have h2 := ((hf.pow 2).const_mul (4313 : ℝ)).div_const 10000
  have h1 := (hf.const_mul (188 : ℝ)).div_const 625
  have h0 : ContinuousOn (fun _ : ℝ => (1431 / 10000 : ℝ)) t := continuousOn_const
  have h := (((h4.sub h3).add h2).sub h1).add h0
  convert h using 1

private lemma six_KA_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => 53749367 * x ^ 9 / 300000000 - 492257513 * x ^ 8 / 800000000 + 90008057 * x ^ 7 / 100000000 - 29497813 * x ^ 6 / 37500000 + 48557369 * x ^ 5 / 100000000 - 6596259 * x ^ 4 / 100000000 + 118481 * x ^ 3 / 25000000 + 4293 * x ^ 2 / 25000000)
      (12 * (44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000 + 87 * q ^ 2 / 10000 + q / 5000) * (1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000 + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000)) q := by
  have h9 := ((hasDerivAt_pow 9 q).const_mul ((53749367 : ℝ))).div_const 300000000
  have h8 := ((hasDerivAt_pow 8 q).const_mul ((-492257513 : ℝ))).div_const 800000000
  have h7 := ((hasDerivAt_pow 7 q).const_mul ((90008057 : ℝ))).div_const 100000000
  have h6 := ((hasDerivAt_pow 6 q).const_mul ((-29497813 : ℝ))).div_const 37500000
  have h5 := ((hasDerivAt_pow 5 q).const_mul ((48557369 : ℝ))).div_const 100000000
  have h4 := ((hasDerivAt_pow 4 q).const_mul ((-6596259 : ℝ))).div_const 100000000
  have h3 := ((hasDerivAt_pow 3 q).const_mul ((118481 : ℝ))).div_const 25000000
  have h2 := ((hasDerivAt_pow 2 q).const_mul ((4293 : ℝ))).div_const 25000000
  have h := (((((((h9.add h8).add h7).add h6).add h5).add h4).add h3).add h2)
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · ring

private lemma six_KB_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => - 6995841 * x ^ 10 / 625000000 + 134001389 * x ^ 9 / 1500000000 - 1334611271 * x ^ 8 / 4000000000 + 2748550841 * x ^ 7 / 3500000000 - 234637717 * x ^ 6 / 187500000 + 222651561323 * x ^ 5 / 160000000000 - 142220687707 * x ^ 4 / 128000000000 + 60470625041 * x ^ 3 / 96000000000 - 190067459 * x ^ 2 / 1000000000 + 906305247 * x ^ 1 / 32000000000 - 5657782702849 / 3440640000000000)
      (12 * (-1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000 - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000 + 633337 / 38400000) * (1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000 + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000)) q := by
  have h10 := ((hasDerivAt_pow 10 q).const_mul ((-6995841 : ℝ))).div_const 625000000
  have h9 := ((hasDerivAt_pow 9 q).const_mul ((134001389 : ℝ))).div_const 1500000000
  have h8 := ((hasDerivAt_pow 8 q).const_mul ((-1334611271 : ℝ))).div_const 4000000000
  have h7 := ((hasDerivAt_pow 7 q).const_mul ((2748550841 : ℝ))).div_const 3500000000
  have h6 := ((hasDerivAt_pow 6 q).const_mul ((-234637717 : ℝ))).div_const 187500000
  have h5 := ((hasDerivAt_pow 5 q).const_mul ((222651561323 : ℝ))).div_const 160000000000
  have h4 := ((hasDerivAt_pow 4 q).const_mul ((-142220687707 : ℝ))).div_const 128000000000
  have h3 := ((hasDerivAt_pow 3 q).const_mul ((60470625041 : ℝ))).div_const 96000000000
  have h2 := ((hasDerivAt_pow 2 q).const_mul ((-190067459 : ℝ))).div_const 1000000000
  have h1 := ((hasDerivAt_pow 1 q).const_mul ((906305247 : ℝ))).div_const 32000000000
  have hc : HasDerivAt (fun _ : ℝ => ((-5657782702849 : ℝ) / 3440640000000000)) 0 q := hasDerivAt_const q _
  have h := ((((((((((h10.add h9).add h8).add h7).add h6).add h5).add h4).add h3).add h2).add h1).add hc)
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · ring

private lemma six_qb_hasDerivAt {a b : ℝ} (hr : 1 - a - 2 * b ≠ 0) :
    HasDerivAt (fun x : ℝ => 3 * x / (1 - a - 2 * x) - 1 / 2)
      (3 * (1 - a) / (1 - a - 2 * b) ^ 2) b := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - a - 2 * x) (-2) b := by
    have h0 : HasDerivAt (fun _ : ℝ => 1 - a) (0 : ℝ) b := hasDerivAt_const b _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) (2 : ℝ) b := by
      simpa using (hasDerivAt_id b).const_mul (2 : ℝ)
    have h := h0.sub h1
    convert h using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ => 3 * x) (3 : ℝ) b := by
    simpa using (hasDerivAt_id b).const_mul (3 : ℝ)
  have hquot := hnum.div hlin hr
  have hquot' : HasDerivAt (fun x : ℝ => 3 * x / (1 - a - 2 * x))
      ((3 * (1 - a - 2 * b) - 3 * b * (-2)) / (1 - a - 2 * b) ^ 2) b := by
    convert hquot using 1
  convert hquot'.sub_const (1 / 2) using 1
  field_simp [hr]; try ring

private lemma six_b_deriv_A {a b : ℝ} (ha : a ≠ 0) (ha1 : 1 - a ≠ 0) (hr : 1 - a - 2 * b ≠ 0) :
    HasDerivAt (fun x : ℝ => (53749367 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 9 / 300000000
        - 492257513 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 8 / 800000000
        + 90008057 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 7 / 100000000
        - 29497813 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 6 / 37500000
        + 48557369 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 5 / 100000000
        - 6596259 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 4 / 100000000
        + 118481 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 3 / 25000000
        + 4293 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 2 / 25000000) / (a * (1 - a)))
      (36 * (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
          - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
          + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
        * (1219 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 10000
          - 3571 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 10000
          + 4313 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 188 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 625 + 1431 / 10000)
        / (a * (1 - a - 2 * b) ^ 2)) b := by
  have hq := six_qb_hasDerivAt (a := a) (b := b) hr
  have hK := (six_KA_hasDerivAt (3 * b / (1 - a - 2 * b) - 1 / 2)).comp b hq
  have hdiv := hK.div_const (a * (1 - a))
  convert hdiv using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha, ha1, hr]
    ring

private lemma six_b_deriv_B {a b : ℝ} (ha : a ≠ 0) (ha1 : 1 - a ≠ 0) (hr : 1 - a - 2 * b ≠ 0) :
    HasDerivAt (fun x : ℝ => (- 6995841 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 10 / 625000000
        + 134001389 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 9 / 1500000000
        - 1334611271 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 8 / 4000000000
        + 2748550841 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 7 / 3500000000
        - 234637717 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 6 / 187500000
        + 222651561323 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 5 / 160000000000
        - 142220687707 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 4 / 128000000000
        + 60470625041 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 3 / 96000000000
        - 190067459 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 2 / 1000000000
        + 906305247 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 1 / 32000000000
        - 5657782702849 / 3440640000000000) / (a * (1 - a)))
      (36 * (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
          + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
          - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
          + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000 + 633337 / 38400000)
        * (1219 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 10000
          - 3571 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 10000
          + 4313 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 188 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 625 + 1431 / 10000)
        / (a * (1 - a - 2 * b) ^ 2)) b := by
  have hq := six_qb_hasDerivAt (a := a) (b := b) hr
  have hK := (six_KB_hasDerivAt (3 * b / (1 - a - 2 * b) - 1 / 2)).comp b hq
  have hdiv := hK.div_const (a * (1 - a))
  convert hdiv using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha, ha1, hr]
    ring

private lemma six_Dk_ineq_prod {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ (1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000 + 4313 * q ^ 2 / 10000
      - 188 * q / 625 + 1431 / 10000) * (2 * q + 1) * (2 * q + 7) - 1 := by
  have h := six_Dk_ineq h0 h1
  have heq : (1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000 + 4313 * q ^ 2 / 10000
      - 188 * q / 625 + 1431 / 10000) * (2 * q + 1) * (2 * q + 7) - 1
      = 1219 * q ^ 6 / 2500 + 261 * q ^ 5 / 500 - 31351 * q ^ 4 / 10000
        + 31979 * q ^ 3 / 10000 - 12213 * q ^ 2 / 10000 + 23 * q / 125 + 17 / 10000 := by ring
  rw [heq]; exact h

private lemma six_qb_bounds_A {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3)
    (hb0 : (1 - a) / 8 ≤ b) (hb1 : b ≤ (1 - a) / 6) :
    0 ≤ 3 * b / (1 - a - 2 * b) - 1 / 2
      ∧ 3 * b / (1 - a - 2 * b) - 1 / 2 ≤ 1 / 4 := by
  have hr : 0 < 1 - a - 2 * b := by linarith
  constructor
  · have h : (1 / 2 : ℝ) ≤ 3 * b / (1 - a - 2 * b) := by
      rw [le_div_iff₀ hr]; linarith
    linarith
  · have h : 3 * b / (1 - a - 2 * b) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ hr]; linarith
    linarith

private lemma six_qb_bounds_B {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3)
    (hb0 : (1 - a) / 6 ≤ b) (hb1 : b ≤ (1 - a) / 4) :
    1 / 4 ≤ 3 * b / (1 - a - 2 * b) - 1 / 2
      ∧ 3 * b / (1 - a - 2 * b) - 1 / 2 ≤ 1 := by
  have hr : 0 < 1 - a - 2 * b := by linarith
  constructor
  · have h : (3 / 4 : ℝ) ≤ 3 * b / (1 - a - 2 * b) := by
      rw [le_div_iff₀ hr]; linarith
    linarith
  · have h : 3 * b / (1 - a - 2 * b) ≤ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hr]; linarith
    linarith

private lemma six_b_pointwise_J {a b J Dk : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < 1 - a - b) (hr : 0 < 1 - a - 2 * b) (hJ : 0 ≤ J)
    (hDk : 0 ≤ Dk * (2 * (3 * b / (1 - a - 2 * b) - 1 / 2) + 1)
      * (2 * (3 * b / (1 - a - 2 * b) - 1 / 2) + 7) - 1) :
    J / (a * b * (1 - a - b)) ≤ 36 * J * Dk / (a * (1 - a - 2 * b) ^ 2) := by
  set q : ℝ := 3 * b / (1 - a - 2 * b) - 1 / 2 with hqdef
  have hDk' : 0 ≤ Dk * (2 * q + 1) * (2 * q + 7) - 1 := by
    simpa only [hqdef] using hDk
  have hr2 : 1 - a - b * 2 ≠ 0 := by linarith
  have h1q : 2 * q + 1 = 6 * b / (1 - a - 2 * b) := by
    rw [hqdef]; field_simp [hr2]; try ring
  have h2q : 2 * q + 7 = 6 * (1 - a - b) / (1 - a - 2 * b) := by
    rw [hqdef]; field_simp [hr2]; try ring
  have hbs : b * (1 - a - b) = (1 - a - 2 * b) ^ 2 * ((2 * q + 1) * (2 * q + 7)) / 36 := by
    rw [h1q, h2q]
    field_simp [hr2]
    try ring
  have hq1pos : 0 < 2 * q + 1 := by
    have heq : 2 * q + 1 = 6 * b / (1 - a - 2 * b) := by
      rw [hqdef]; field_simp [hr.ne']; ring
    rw [heq]; positivity
  have hPpos : 0 < (2 * q + 1) * (2 * q + 7) := by
    have : 0 < 2 * q + 7 := by linarith
    positivity
  have hbs' : a * b * (1 - a - b)
      = a * ((1 - a - 2 * b) ^ 2 * ((2 * q + 1) * (2 * q + 7)) / 36) := by
    rw [show a * b * (1 - a - b) = a * (b * (1 - a - b)) by ring, hbs]
  have hstep : J / (a * b * (1 - a - b))
      = 36 * J / (a * (1 - a - 2 * b) ^ 2 * ((2 * q + 1) * (2 * q + 7))) := by
    rw [hbs']
    field_simp [ha.ne', hr2, hPpos.ne']
    try ring
  rw [hstep]
  have hfac_nonneg : 0 ≤ 36 * J / (a * (1 - a - 2 * b) ^ 2) := by positivity
  have hinv : 1 / ((2 * q + 1) * (2 * q + 7)) ≤ Dk := by
    rw [div_le_iff₀ hPpos]
    linarith [hDk']
  calc 36 * J / (a * (1 - a - 2 * b) ^ 2 * ((2 * q + 1) * (2 * q + 7)))
      = (36 * J / (a * (1 - a - 2 * b) ^ 2)) * (1 / ((2 * q + 1) * (2 * q + 7))) := by
        field_simp [ha.ne', hr2, hPpos.ne']
        try ring
    _ ≤ (36 * J / (a * (1 - a - 2 * b) ^ 2)) * Dk := mul_le_mul_of_nonneg_left hinv hfac_nonneg
    _ = 36 * J * Dk / (a * (1 - a - 2 * b) ^ 2) := by
        field_simp [ha.ne', hr2]
        try ring

private lemma six_KA_zero_val :
    53749367 * (0 : ℝ) ^ 9 / 300000000 - 492257513 * (0 : ℝ) ^ 8 / 800000000
      + 90008057 * (0 : ℝ) ^ 7 / 100000000 - 29497813 * (0 : ℝ) ^ 6 / 37500000
      + 48557369 * (0 : ℝ) ^ 5 / 100000000 - 6596259 * (0 : ℝ) ^ 4 / 100000000
      + 118481 * (0 : ℝ) ^ 3 / 25000000 + 4293 * (0 : ℝ) ^ 2 / 25000000 = 0 := by norm_num

private lemma six_KB_one_val :
    - 6995841 * (1 : ℝ) ^ 10 / 625000000 + 134001389 * (1 : ℝ) ^ 9 / 1500000000
      - 1334611271 * (1 : ℝ) ^ 8 / 4000000000 + 2748550841 * (1 : ℝ) ^ 7 / 3500000000
      - 234637717 * (1 : ℝ) ^ 6 / 187500000 + 222651561323 * (1 : ℝ) ^ 5 / 160000000000
      - 142220687707 * (1 : ℝ) ^ 4 / 128000000000 + 60470625041 * (1 : ℝ) ^ 3 / 96000000000
      - 190067459 * (1 : ℝ) ^ 2 / 1000000000 + 906305247 * (1 : ℝ) ^ 1 / 32000000000
      - 5657782702849 / 3440640000000000 = 29099603083093 / 1146880000000000 := by norm_num

private lemma six_KA_KB_quarter :
    53749367 * ((1/4 : ℝ)) ^ 9 / 300000000 - 492257513 * ((1/4 : ℝ)) ^ 8 / 800000000
      + 90008057 * ((1/4 : ℝ)) ^ 7 / 100000000 - 29497813 * ((1/4 : ℝ)) ^ 6 / 37500000
      + 48557369 * ((1/4 : ℝ)) ^ 5 / 100000000 - 6596259 * ((1/4 : ℝ)) ^ 4 / 100000000
      + 118481 * ((1/4 : ℝ)) ^ 3 / 25000000 + 4293 * ((1/4 : ℝ)) ^ 2 / 25000000
    = - 6995841 * ((1/4 : ℝ)) ^ 10 / 625000000 + 134001389 * ((1/4 : ℝ)) ^ 9 / 1500000000
      - 1334611271 * ((1/4 : ℝ)) ^ 8 / 4000000000 + 2748550841 * ((1/4 : ℝ)) ^ 7 / 3500000000
      - 234637717 * ((1/4 : ℝ)) ^ 6 / 187500000 + 222651561323 * ((1/4 : ℝ)) ^ 5 / 160000000000
      - 142220687707 * ((1/4 : ℝ)) ^ 4 / 128000000000 + 60470625041 * ((1/4 : ℝ)) ^ 3 / 96000000000
      - 190067459 * ((1/4 : ℝ)) ^ 2 / 1000000000 + 906305247 * ((1/4 : ℝ)) ^ 1 / 32000000000
      - 5657782702849 / 3440640000000000 := by norm_num


private lemma six_qb_cont {a L U : ℝ} (h : ∀ b ∈ Set.Icc L U, 1 - a - 2 * b ≠ 0) :
    ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) := by
  have hnum : ContinuousOn (fun b : ℝ => 3 * b) (Set.Icc L U) := by fun_prop
  have hden : ContinuousOn (fun b : ℝ => 1 - a - 2 * b) (Set.Icc L U) := by fun_prop
  exact (hnum.div hden h).sub continuousOn_const

private lemma six_qb_at_eight (a : ℝ) (ha : 1 - a ≠ 0) :
    3 * ((1 - a) / 8) / (1 - a - 2 * ((1 - a) / 8)) - 1 / 2 = 0 := by
  field_simp [ha]; ring

private lemma six_qb_at_six (a : ℝ) (ha : 1 - a ≠ 0) :
    3 * ((1 - a) / 6) / (1 - a - 2 * ((1 - a) / 6)) - 1 / 2 = 1 / 4 := by
  field_simp [ha]; ring

private lemma six_qb_at_four (a : ℝ) (ha : 1 - a ≠ 0) :
    3 * ((1 - a) / 4) / (1 - a - 2 * ((1 - a) / 4)) - 1 / 2 = 1 := by
  field_simp [ha]; ring

private lemma six_qb_at_a (a : ℝ) (ha : 1 - 3 * a ≠ 0) :
    3 * a / (1 - a - 2 * a) - 1 / 2 = (9 * a - 1) / (2 * (1 - 3 * a)) := by
  have hden : 1 - a - 2 * a = 1 - 3 * a := by ring
  rw [hden]
  have hmain : 3 * a / (1 - 3 * a) - 1 / 2 = (3 * a * 2 - 1 * (1 - 3 * a)) / (2 * (1 - 3 * a)) := by
    field_simp [ha]
  rw [hmain]
  congr 1
  ring

private lemma six_b_partA_le (a U : ℝ) (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hL : (1 - a) / 8 < U) (hU : U ≤ (1 - a) / 6) :
    let q : ℝ → ℝ := fun b => 3 * b / (1 - a - 2 * b) - 1 / 2
    let JA : ℝ → ℝ := fun q => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
      + 87 * q ^ 2 / 10000 + q / 5000
    let KA : ℝ → ℝ := fun q => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
      + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
      + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
      + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000
    (∫ b : ℝ, if (1 - a) / 8 < b ∧ b < U then
        JA (q b) / (a * b * (1 - a - b)) else 0)
      ≤ KA (q U) / (a * (1 - a)) := by
  intro q JA KA
  have hLU : (1 - a) / 8 ≤ U := le_of_lt hL
  have ha1 : 1 - a ≠ 0 := by linarith
  have ha_ne : a ≠ 0 := ha0.ne'
  have hU6 : U ≤ (1 - a) / 6 := hU
  let Dk : ℝ → ℝ := fun q => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
    + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000
  let g : ℝ → ℝ := fun b => 36 * JA (q b) * Dk (q b) / (a * (1 - a - 2 * b) ^ 2)
  let F : ℝ → ℝ := fun b => KA (q b) / (a * (1 - a))
  have hbnd := six_interval_le_antideriv_nonneg (L := (1 - a) / 8) (U := U)
    (f := fun b => JA (q b) / (a * b * (1 - a - b))) (g := g) (F := F) hLU
    (by
      intro b hb
      have hb0 : (1 - a) / 8 < b := hb.1
      have hbU : b < U := hb.2
      have hb_low : (1 - a) / 8 ≤ b := le_of_lt hb0
      have hb_up : b ≤ (1 - a) / 6 := le_trans (le_of_lt hbU) hU6
      have hqb := six_qb_bounds_A ha0 ha3 hb_low hb_up
      have hJA0 := six_JA_nonneg hqb.1 hqb.2
      have hqeq : q b = 3 * b / (1 - a - 2 * b) - 1 / 2 := rfl
      have hden : 0 < a * b * (1 - a - b) := by
        have hbpos : 0 < b := by linarith
        have hs : 0 < 1 - a - b := by linarith
        positivity
      simp only [hqeq]
      exact div_nonneg hJA0 hden.le)
    (by
      have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2)
          (Set.Icc ((1 - a) / 8) U) := by
        apply six_qb_cont
        intro b hb
        have hb_up : b ≤ (1 - a) / 6 := le_trans hb.2 hU6
        have hr : 1 - a - 2 * b = 2 * ((1 - a) / 2 - b) := by ring
        have : 1 - a - 2 * b ≥ (2 / 3) * (1 - a) := by linarith
        have : (2 / 3) * (1 - a) > 0 := by linarith
        linarith
      have hJAcont := six_JA_cont hqcont
      have hDkcont := six_Dk_cont hqcont
      have hnumcont : ContinuousOn (fun b : ℝ => 36 * JA (q b) * Dk (q b))
          (Set.Icc ((1 - a) / 8) U) := by
        have h1 : ContinuousOn (fun b : ℝ => 36 * JA (q b)) (Set.Icc ((1 - a) / 8) U) :=
          hJAcont.const_mul 36
        have h2 : ContinuousOn (fun b : ℝ => Dk (q b)) (Set.Icc ((1 - a) / 8) U) := by
          have hDkfun : Dk = fun q : ℝ => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
              + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000 := rfl
          rw [hDkfun]
          exact hDkcont
        exact h1.mul h2
      have hdencont : ContinuousOn (fun b : ℝ => a * (1 - a - 2 * b) ^ 2)
          (Set.Icc ((1 - a) / 8) U) := by fun_prop
      have hdiv := hnumcont.div hdencont (by
        intro b hb
        have hb_up : b ≤ (1 - a) / 6 := le_trans hb.2 hU6
        have hge : 1 - a - 2 * b ≥ (2 / 3) * (1 - a) := by linarith
        have hge0 : (2 / 3) * (1 - a) > 0 := by linarith
        have h1 : 0 < 1 - a - 2 * b := by linarith
        exact (mul_pos ha0 (pow_pos h1 2)).ne')
      have hfun : (fun b : ℝ => 36 * JA (q b) * Dk (q b) / (a * (1 - a - 2 * b) ^ 2))
          = g := by
        funext b
        simp only [g, q]
      rw [← hfun]
      exact hdiv)
    (by
      intro b hb
      have hb_low : (1 - a) / 8 ≤ b := hb.1
      have hb_up : b ≤ (1 - a) / 6 := le_trans hb.2 hU6
      have hb0 : 0 < b := by linarith
      have hqb := six_qb_bounds_A ha0 ha3 hb_low hb_up
      have hJA0 := six_JA_nonneg hqb.1 hqb.2
      have hDkprod := six_Dk_ineq_prod hqb.1 (by linarith [hqb.2])
      have hr : 0 < 1 - a - 2 * b := by
        have : 1 - a - 2 * b ≥ (2 / 3) * (1 - a) := by linarith
        have : (2 / 3) * (1 - a) > 0 := by linarith
        linarith
      have hs : 0 < 1 - a - b := by linarith
      have hpt := six_b_pointwise_J (a := a) (b := b) (J := JA (q b)) (Dk := Dk (q b))
        ha0 hb0 hs hr hJA0 (by
          have hDkfun : Dk = fun q : ℝ => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
              + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000 := rfl
          rw [hDkfun]
          have hqeq : q b = 3 * b / (1 - a - 2 * b) - 1 / 2 := rfl
          rw [← hqeq]
          exact hDkprod)
      simpa only [g] using hpt)
    (by
      intro b hb
      have hb_low : (1 - a) / 8 ≤ b := hb.1
      have hb_up : b ≤ (1 - a) / 6 := le_trans hb.2 hU6
      have hr : 0 < 1 - a - 2 * b := by
        have : 1 - a - 2 * b ≥ (2 / 3) * (1 - a) := by linarith
        have : (2 / 3) * (1 - a) > 0 := by linarith
        linarith
      have hder := six_b_deriv_A (a := a) (b := b) ha_ne ha1 hr.ne'
      have hfun : F = fun x : ℝ => (53749367 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 9 / 300000000
          - 492257513 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 8 / 800000000
          + 90008057 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 7 / 100000000
          - 29497813 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 6 / 37500000
          + 48557369 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 5 / 100000000
          - 6596259 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 4 / 100000000
          + 118481 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 3 / 25000000
          + 4293 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 2 / 25000000) / (a * (1 - a)) := by
        funext x
        simp only [F, KA, q, KA]
      rw [hfun]
      have hg : g b = 36 * (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
          - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
          + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
        * (1219 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 10000
          - 3571 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 10000
          + 4313 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 188 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 625 + 1431 / 10000)
        / (a * (1 - a - 2 * b) ^ 2) := by
        simp only [g, JA, Dk, q]
      rw [hg]
      exact hder)
  have hFU : F U = KA (q U) / (a * (1 - a)) := rfl
  have hFL : F ((1 - a) / 8) = 0 := by
    simp only [F]
    have hq0 : q ((1 - a) / 8) = 0 := by
      simp only [q]
      exact six_qb_at_eight a ha1
    rw [hq0]
    have hz : KA 0 = 0 := by
      simp only [KA]
      exact six_KA_zero_val
    rw [hz]
    simp
  rw [hFU, hFL, sub_zero] at hbnd
  exact hbnd

private lemma six_b_partB_le (a L U : ℝ) (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hL : (1 - a) / 6 ≤ L) (hU : U ≤ (1 - a) / 4) (hLU : L ≤ U) :
    let q : ℝ → ℝ := fun b => 3 * b / (1 - a - 2 * b) - 1 / 2
    let JB : ℝ → ℝ := fun q => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
      - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
      + 633337 / 38400000
    let KB : ℝ → ℝ := fun q => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
      - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
      - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
      - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
      - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
      - 5657782702849 / 3440640000000000
    (∫ b : ℝ, if L < b ∧ b < U then
        JB (q b) / (a * b * (1 - a - b)) else 0)
      ≤ (KB (q U) - KB (q L)) / (a * (1 - a)) := by
  intro q JB KB
  have ha1 : 1 - a ≠ 0 := by linarith
  have ha_ne : a ≠ 0 := ha0.ne'
  let Dk : ℝ → ℝ := fun q => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
    + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000
  let g : ℝ → ℝ := fun b => 36 * JB (q b) * Dk (q b) / (a * (1 - a - 2 * b) ^ 2)
  let F : ℝ → ℝ := fun b => KB (q b) / (a * (1 - a))
  have hbnd := six_interval_le_antideriv_nonneg (L := L) (U := U)
    (f := fun b => JB (q b) / (a * b * (1 - a - b))) (g := g) (F := F) hLU
    (by
      intro b hb
      have hb_low : (1 - a) / 6 ≤ b := le_trans hL (le_of_lt hb.1)
      have hb_up : b ≤ (1 - a) / 4 := le_trans (le_of_lt hb.2) hU
      have hqb := six_qb_bounds_B ha0 ha3 hb_low hb_up
      have hJB0 := six_JB_nonneg hqb.1 hqb.2
      have hbpos : 0 < b := by linarith
      have hs : 0 < 1 - a - b := by linarith
      have hden : 0 < a * b * (1 - a - b) := by positivity
      have hqeq : q b = 3 * b / (1 - a - 2 * b) - 1 / 2 := rfl
      simp only [hqeq]
      exact div_nonneg hJB0 hden.le)
    (by
      have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2)
          (Set.Icc L U) := by
        apply six_qb_cont
        intro b hb
        have hb_up : b ≤ (1 - a) / 4 := le_trans hb.2 hU
        have : 1 - a - 2 * b ≥ (1 - a) / 2 := by linarith
        have : (1 - a) / 2 > 0 := by linarith
        linarith
      have hJBcont := six_JB_cont hqcont
      have hDkcont := six_Dk_cont hqcont
      have hnumcont : ContinuousOn (fun b : ℝ => 36 * JB (q b) * Dk (q b))
          (Set.Icc L U) := by
        have h1 : ContinuousOn (fun b : ℝ => 36 * JB (q b)) (Set.Icc L U) :=
          hJBcont.const_mul 36
        have h2 : ContinuousOn (fun b : ℝ => Dk (q b)) (Set.Icc L U) := by
          have hDkfun : Dk = fun q : ℝ => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
              + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000 := rfl
          rw [hDkfun]
          exact hDkcont
        exact h1.mul h2
      have hdencont : ContinuousOn (fun b : ℝ => a * (1 - a - 2 * b) ^ 2)
          (Set.Icc L U) := by fun_prop
      have hdiv := hnumcont.div hdencont (by
        intro b hb
        have hb_up : b ≤ (1 - a) / 4 := le_trans hb.2 hU
        have hge : 1 - a - 2 * b ≥ (1 - a) / 2 := by linarith
        have hge0 : (1 - a) / 2 > 0 := by linarith
        have h1 : 0 < 1 - a - 2 * b := by linarith
        exact (mul_pos ha0 (pow_pos h1 2)).ne')
      have hfun : (fun b : ℝ => 36 * JB (q b) * Dk (q b) / (a * (1 - a - 2 * b) ^ 2))
          = g := by
        funext b
        simp only [g, q]
      rw [← hfun]
      exact hdiv)
    (by
      intro b hb
      have hb_low : (1 - a) / 6 ≤ b := le_trans hL hb.1
      have hb_up : b ≤ (1 - a) / 4 := le_trans hb.2 hU
      have hb0 : 0 < b := by linarith
      have hqb := six_qb_bounds_B ha0 ha3 hb_low hb_up
      have hJB0 := six_JB_nonneg hqb.1 hqb.2
      have hDkprod := six_Dk_ineq_prod (by linarith [hqb.1]) hqb.2
      have hr : 0 < 1 - a - 2 * b := by
        have : 1 - a - 2 * b ≥ (1 - a) / 2 := by linarith
        have : (1 - a) / 2 > 0 := by linarith
        linarith
      have hs : 0 < 1 - a - b := by linarith
      have hpt := six_b_pointwise_J (a := a) (b := b) (J := JB (q b)) (Dk := Dk (q b))
        ha0 hb0 hs hr hJB0 (by
          have hDkfun : Dk = fun q : ℝ => 1219 * q ^ 4 / 10000 - 3571 * q ^ 3 / 10000
              + 4313 * q ^ 2 / 10000 - 188 * q / 625 + 1431 / 10000 := rfl
          rw [hDkfun]
          have hqeq : q b = 3 * b / (1 - a - 2 * b) - 1 / 2 := rfl
          rw [← hqeq]
          exact hDkprod)
      simpa only [g] using hpt)
    (by
      intro b hb
      have hb_up : b ≤ (1 - a) / 4 := le_trans hb.2 hU
      have hr : 0 < 1 - a - 2 * b := by
        have : 1 - a - 2 * b ≥ (1 - a) / 2 := by linarith
        have : (1 - a) / 2 > 0 := by linarith
        linarith
      have hder := six_b_deriv_B (a := a) (b := b) ha_ne ha1 hr.ne'
      have hfun : F = fun x : ℝ => (- 6995841 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 10 / 625000000
          + 134001389 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 9 / 1500000000
          - 1334611271 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 8 / 4000000000
          + 2748550841 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 7 / 3500000000
          - 234637717 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 6 / 187500000
          + 222651561323 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 5 / 160000000000
          - 142220687707 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 4 / 128000000000
          + 60470625041 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 3 / 96000000000
          - 190067459 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 2 / 1000000000
          + 906305247 * (3 * x / (1 - a - 2 * x) - 1 / 2) ^ 1 / 32000000000
          - 5657782702849 / 3440640000000000) / (a * (1 - a)) := by
        funext x
        simp only [F, KB, q, KB, pow_one]
      rw [hfun]
      have hg : g b = 36 * (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
          + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
          - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
          + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000 + 633337 / 38400000)
        * (1219 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 10000
          - 3571 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 10000
          + 4313 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
          - 188 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 625 + 1431 / 10000)
        / (a * (1 - a - 2 * b) ^ 2) := by
        simp only [g, JB, Dk, q]
      rw [hg]
      exact hder)
  have hFU : F U = KB (q U) / (a * (1 - a)) := rfl
  have hFL : F L = KB (q L) / (a * (1 - a)) := rfl
  rw [hFU, hFL] at hbnd
  have hcomb : KB (q U) / (a * (1 - a)) - KB (q L) / (a * (1 - a))
      = (KB (q U) - KB (q L)) / (a * (1 - a)) := by
    field_simp [ha_ne, ha1]; try ring
  rw [hcomb] at hbnd
  exact hbnd

private lemma six_b_partC_le (a : ℝ) (ha0 : 0 < a) (ha5 : 1 / 5 < a) (ha3 : a < 1 / 3) :
    let JB1 : ℝ := 5242169 / 38400000
    (∫ b : ℝ, if (1 - a) / 4 < b ∧ b < a then
        JB1 / (a * b * (1 - a - b)) else 0)
      ≤ JB1 / (a * (1 - a)) * Real.log (3 * a / (1 - 2 * a)) := by
  intro JB1
  have h1a : 0 < 1 - a := by linarith
  have h12a : 0 < 1 - 2 * a := by linarith
  have ha1 : 1 - a ≠ 0 := h1a.ne'
  have ha_ne : a ≠ 0 := ha0.ne'
  have hLU : (1 - a) / 4 ≤ a := by linarith
  have hJB1pos : 0 < JB1 := by
    simp only [JB1]; norm_num
  let C : ℝ := JB1 / (a * (1 - a))
  let F : ℝ → ℝ := fun b => C * (Real.log b - Real.log (1 - a - b))
  have hFcont : ContinuousOn (fun b : ℝ => JB1 / (a * b * (1 - a - b)))
      (Set.Icc ((1 - a) / 4) a) := by
    have hdencont : ContinuousOn (fun b : ℝ => a * b * (1 - a - b))
        (Set.Icc ((1 - a) / 4) a) := by fun_prop
    exact continuousOn_const.div hdencont (by
      intro b hb
      have hb0 : 0 < b := by linarith [hb.1]
      have hs : 0 < 1 - a - b := by linarith [hb.2]
      have : 0 < a * b * (1 - a - b) := by positivity
      exact this.ne')
  have hderiv : ∀ b ∈ Set.Icc ((1 - a) / 4) a,
      HasDerivAt F (JB1 / (a * b * (1 - a - b))) b := by
    intro b hb
    have hb0 : 0 < b := by linarith [hb.1]
    have hs : 0 < 1 - a - b := by linarith [hb.2]
    have hl1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / b) b := by
      simpa [one_div] using Real.hasDerivAt_log hb0.ne'
    have hl2 : HasDerivAt (fun x : ℝ => Real.log (1 - a - x))
        (1 / (1 - a - b) * (-1)) b := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - a - x) (-1) b := by
        have h0 : HasDerivAt (fun _ : ℝ => 1 - a) (0 : ℝ) b := hasDerivAt_const b _
        have h1 : HasDerivAt (fun x : ℝ => x) (1 : ℝ) b := hasDerivAt_id b
        have h := h0.sub h1
        convert h using 1
        ring
      convert hlin.log hs.ne' using 1
      field_simp [hs.ne']
    have h := (hl1.sub hl2).const_mul C
    have hfun : F = fun x : ℝ => C * (Real.log x - Real.log (1 - a - x)) := rfl
    have hCeq : C * (1 / b - 1 / (1 - a - b) * (-1)) = JB1 / (a * b * (1 - a - b)) := by
      simp only [C]
      field_simp [ha_ne, ha1, hb0.ne', hs.ne']
      ring
    rw [hCeq] at h
    rw [hfun]
    convert h using 1
  have hbnd := six_interval_le_antideriv_nonneg (L := (1 - a) / 4) (U := a)
    (f := fun b => JB1 / (a * b * (1 - a - b)))
    (g := fun b => JB1 / (a * b * (1 - a - b)))
    (F := F) hLU
    (by
      intro b hb
      have hb0 : 0 < b := by linarith [hb.1]
      have hs : 0 < 1 - a - b := by linarith [hb.2]
      have hden : 0 < a * b * (1 - a - b) := by positivity
      exact div_nonneg hJB1pos.le hden.le)
    hFcont
    (fun b hb => le_rfl)
    hderiv
  have hdiff : F a - F ((1 - a) / 4) = C * Real.log (3 * a / (1 - 2 * a)) := by
    have hTpos : 0 < (1 - a) / 4 := by linarith
    have h1 : 1 - a - (1 - a) / 4 = 3 * (1 - a) / 4 := by ring
    have h1pos : 0 < 3 * (1 - a) / 4 := by positivity
    have hlog1 : Real.log (3 * (1 - a) / 4)
        = Real.log 3 + Real.log ((1 - a) / 4) := by
      rw [show 3 * (1 - a) / 4 = 3 * ((1 - a) / 4) by ring,
        Real.log_mul (by norm_num) hTpos.ne']
    have hapos : 0 < a := ha0
    have hlog2 : Real.log (3 * a / (1 - 2 * a))
        = Real.log 3 + Real.log a - Real.log (1 - 2 * a) := by
      rw [Real.log_div (by positivity) h12a.ne',
        Real.log_mul (by norm_num) hapos.ne']
    simp only [F]
    rw [show 1 - a - a = 1 - 2 * a by ring, h1, hlog1]
    rw [hlog2]
    ring
  rw [hdiff] at hbnd
  exact hbnd


private lemma six_Ioo_split3 {L M₁ M₂ U : ℝ} (hLM1 : L ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2U : M₂ ≤ U)
    {F FA FB FC : ℝ → ℝ}
    (hFA : Set.EqOn F FA (Set.Ioo L M₁)) (hFB : Set.EqOn F FB (Set.Ioo M₁ M₂))
    (hFC : Set.EqOn F FC (Set.Ioo M₂ U))
    (hFAint : IntervalIntegrable FA MeasureTheory.volume L M₁)
    (hFBint : IntervalIntegrable FB MeasureTheory.volume M₁ M₂)
    (hFCint : IntervalIntegrable FC MeasureTheory.volume M₂ U) :
    (∫ x : ℝ, if L < x ∧ x < U then F x else 0)
      = (∫ x : ℝ, if L < x ∧ x < M₁ then FA x else 0)
        + (∫ x : ℝ, if M₁ < x ∧ x < M₂ then FB x else 0)
        + (∫ x : ℝ, if M₂ < x ∧ x < U then FC x else 0) := by
  have hFAu : Set.EqOn FA F (Set.uIoo L M₁) := by
    rw [Set.uIoo_of_le hLM1]; intro x hx; exact (hFA hx).symm
  have hFBu : Set.EqOn FB F (Set.uIoo M₁ M₂) := by
    rw [Set.uIoo_of_le hM12]; intro x hx; exact (hFB hx).symm
  have hFCu : Set.EqOn FC F (Set.uIoo M₂ U) := by
    rw [Set.uIoo_of_le hM2U]; intro x hx; exact (hFC hx).symm
  have hFintLM1 : IntervalIntegrable F MeasureTheory.volume L M₁ := hFAint.congr_uIoo hFAu
  have hFintM12 : IntervalIntegrable F MeasureTheory.volume M₁ M₂ := hFBint.congr_uIoo hFBu
  have hFintM2U : IntervalIntegrable F MeasureTheory.volume M₂ U := hFCint.congr_uIoo hFCu
  have hFintLM2 : IntervalIntegrable F MeasureTheory.volume L M₂ := hFintLM1.trans hFintM12
  rw [six_Ioo_indicator L U F (hLM1.trans (hM12.trans hM2U)),
      six_Ioo_indicator L M₁ FA hLM1, six_Ioo_indicator M₁ M₂ FB hM12,
      six_Ioo_indicator M₂ U FC hM2U]
  have h1 := intervalIntegral.integral_add_adjacent_intervals hFintLM1 hFintM12
  have h2 := intervalIntegral.integral_add_adjacent_intervals hFintLM2 hFintM2U
  have hL : (∫ x in L..M₁, F x) = ∫ x in L..M₁, FA x :=
    intervalIntegral.integral_congr_Ioo_of_le hLM1 hFA
  have hM : (∫ x in M₁..M₂, F x) = ∫ x in M₁..M₂, FB x :=
    intervalIntegral.integral_congr_Ioo_of_le hM12 hFB
  have hR : (∫ x in M₂..U, F x) = ∫ x in M₂..U, FC x :=
    intervalIntegral.integral_congr_Ioo_of_le hM2U hFC
  rw [← hL, ← hM, ← hR]
  rw [← h2, ← h1]

private lemma six_b_fA_cont {a L U : ℝ} (ha : 0 < a)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
      - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
      + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
      + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000) / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) :=
    six_qb_cont (fun b hb => (hpos b hb).2.1.ne')
  have hcont := six_JA_cont hqcont
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  have hdiv := hcont.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2.2).ne')
  convert hdiv using 1

private lemma six_b_fB_cont {a L U : ℝ} (ha : 0 < a)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
      + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
      - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
      + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
      - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
      + 633337 / 38400000) / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) :=
    six_qb_cont (fun b hb => (hpos b hb).2.1.ne')
  have hcont := six_JB_cont hqcont
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  have hdiv := hcont.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2.2).ne')
  convert hdiv using 1

private lemma six_b_fC_cont {a L U JB1 : ℝ} (ha : 0 < a) (hJB1 : 0 < JB1)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => JB1 / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  exact continuousOn_const.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2).ne')

set_option maxHeartbeats 2000000 in
private lemma six_b_outer_le (a : ℝ) :
    let s : ℝ → ℝ := fun b => 1 - a - b
    let q : ℝ → ℝ := fun b => 3 * b / (1 - a - 2 * b) - 1 / 2
    let JA : ℝ → ℝ := fun q => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
      + 87 * q ^ 2 / 10000 + q / 5000
    let JB : ℝ → ℝ := fun q => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
      - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
      + 633337 / 38400000
    let KA : ℝ → ℝ := fun q => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
      + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
      + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
      + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000
    let KB : ℝ → ℝ := fun q => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
      - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
      - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
      - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
      - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
      - 5657782702849 / 3440640000000000
    let qa : ℝ := (9 * a - 1) / (2 * (1 - 3 * a))
    let t : ℝ := (5 * a - 1) / (a + 1)
    (∫ b : ℝ, if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
        1 / (a * b * s b) *
          (if b ≤ (1 - a) / 6 then JA (q b)
           else if b ≤ (1 - a) / 4 then JB (q b) else JB 1) else 0)
    ≤ if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA qa / (a * (1 - a))
      else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB qa / (a * (1 - a))
      else if 1 / 5 ≤ a ∧ a < 1 / 3 then
        (29099603083093 / 1146880000000000
          + 5242169 / 38400000 * Real.log ((1 + t) / (1 - t))) / (a * (1 - a))
      else 0 := by
  intro s q JA JB KA KB qa t
  have hsdef : s = fun b : ℝ => 1 - a - b := rfl
  have hqdef : q = fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2 := rfl
  have hJAdef : JA = fun q : ℝ => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
      + 87 * q ^ 2 / 10000 + q / 5000 := rfl
  have hJBdef : JB = fun q : ℝ => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
      - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
      + 633337 / 38400000 := rfl
  have hKAdef : KA = fun q : ℝ => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
      + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
      + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
      + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000 := rfl
  have hKBdef : KB = fun q : ℝ => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
      - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
      - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
      - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
      - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
      - 5657782702849 / 3440640000000000 := rfl
  have hqadef : qa = (9 * a - 1) / (2 * (1 - 3 * a)) := rfl
  have htdef : t = (5 * a - 1) / (a + 1) := rfl
  let F : ℝ → ℝ := fun b => 1 / (a * b * s b) *
      (if b ≤ (1 - a) / 6 then JA (q b)
       else if b ≤ (1 - a) / 4 then JB (q b) else JB 1)
  change (∫ b : ℝ, if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then F b else 0)
    ≤ (if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA qa / (a * (1 - a))
      else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB qa / (a * (1 - a))
      else if 1 / 5 ≤ a ∧ a < 1 / 3 then
        (29099603083093 / 1146880000000000
          + 5242169 / 38400000 * Real.log ((1 + t) / (1 - t))) / (a * (1 - a))
      else 0)
  by_cases hbase : 1 / 9 < a ∧ a < 1 / 3
  · obtain ⟨ha19, ha13⟩ := hbase
    have ha0 : 0 < a := by linarith
    have ha12 : a < 1 / 2 := by linarith
    have h3a : 3 * a < 1 := by linarith
    have ha1 : 1 - a ≠ 0 := by linarith
    have ha3 : 1 - 3 * a ≠ 0 := by linarith
    have ha2 : 1 - 2 * a ≠ 0 := by linarith
    have hrew : (∫ b : ℝ, if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then F b else 0)
        = ∫ b : ℝ, if (1 - a) / 8 < b ∧ b < a then F b else 0 := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with b
      by_cases h : (1 - a) / 8 < b ∧ b < a
      · have hcond : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b := by
          refine ⟨?_, h.2, ha12, h3a, h.1⟩
          have hLpos : 0 < (1 - a) / 8 := by linarith
          linarith
        simp only [if_pos hcond, if_pos h]
      · have hnc : ¬ (0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b) := by
          intro hh
          exact h ⟨hh.2.2.2.2, hh.2.1⟩
        simp only [if_neg hnc, if_neg h]
    rw [hrew]
    by_cases ha17 : a ≤ 1 / 7
    · -- Case 1: 1/9 < a ≤ 1/7
      have hLb : (1 - a) / 8 < a := by linarith
      have hU6 : a ≤ (1 - a) / 6 := by linarith
      have hrewA : (∫ b : ℝ, if (1 - a) / 8 < b ∧ b < a then F b else 0)
          = ∫ b : ℝ, if (1 - a) / 8 < b ∧ b < a then
              (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
                - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
                + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
                + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
              / (a * b * (1 - a - b)) else 0 := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with b
        by_cases h : (1 - a) / 8 < b ∧ b < a
        · have hb6 : b ≤ (1 - a) / 6 := by linarith [h.2, hU6]
          simp only [F, hsdef, hqdef, hJAdef, if_pos h, if_pos hb6]
          exact six_one_div_mul _ _
        · simp only [if_neg h]
      rw [hrewA]
      have hpart := six_b_partA_le a a ha0 ha13 hLb hU6
      have hqa_eq : q a = qa := by
        rw [hqdef, hqadef]
        exact six_qb_at_a a ha3
      have hqa_val : (3 * a / (1 - a - 2 * a) - 1 / 2) = qa := by
        simpa only [hqdef] using hqa_eq
      have hpart' : (∫ b : ℝ, if (1 - a) / 8 < b ∧ b < a then
              (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
                - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
                + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
                + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
              / (a * b * (1 - a - b)) else 0)
          ≤ KA qa / (a * (1 - a)) := by
        have h := hpart
        dsimp only at h
        simpa only [hKAdef, ← hqa_val] using h
      rw [if_pos ⟨le_of_lt ha19, ha17⟩]
      exact hpart'
    · by_cases ha15 : a ≤ 1 / 5
      · -- Case 2: 1/7 < a ≤ 1/5
        have hLbT1 : (1 - a) / 8 ≤ (1 - a) / 6 := by linarith
        have hT1a : (1 - a) / 6 ≤ a := by linarith
        have haT2 : a ≤ (1 - a) / 4 := by linarith
        let FA : ℝ → ℝ := fun b => (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
            + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000) / (a * b * (1 - a - b))
        let FB : ℝ → ℝ := fun b => (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
            + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
            + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
            + 633337 / 38400000) / (a * b * (1 - a - b))
        have hFAeq : Set.EqOn F FA (Set.Ioo ((1 - a) / 8) ((1 - a) / 6)) := by
          intro b hb
          have hb6 : b ≤ (1 - a) / 6 := le_of_lt hb.2
          simp only [F, FA, hsdef, hqdef, hJAdef, if_pos hb6]
          exact six_one_div_mul _ _
        have hFBeq : Set.EqOn F FB (Set.Ioo ((1 - a) / 6) a) := by
          intro b hb
          have hb6 : ¬ b ≤ (1 - a) / 6 := by linarith [hb.1]
          have hb4 : b ≤ (1 - a) / 4 := by linarith [hb.2, haT2]
          simp only [F, FB, hsdef, hqdef, hJBdef, if_neg hb6, if_pos hb4]
          exact six_one_div_mul _ _
        have hFAint : IntervalIntegrable FA MeasureTheory.volume ((1 - a) / 8) ((1 - a) / 6) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hLbT1]
          have hcont := six_b_fA_cont (a := a) (L := (1 - a) / 8) (U := (1 - a) / 6) ha0 (by
            intro b hb
            refine ⟨?_, ?_, ?_⟩
            · have h0 : 0 < (1 - a) / 8 := by linarith
              linarith [hb.1]
            · have h2 : b ≤ (1 - a) / 6 := hb.2
              linarith
            · have h2 : b ≤ (1 - a) / 6 := hb.2
              linarith)
          simpa only [FA] using hcont
        have hFBint : IntervalIntegrable FB MeasureTheory.volume ((1 - a) / 6) a := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hT1a]
          have hcont := six_b_fB_cont (a := a) (L := (1 - a) / 6) (U := a) ha0 (by
            intro b hb
            refine ⟨?_, ?_, ?_⟩
            · have h0 : 0 < (1 - a) / 6 := by linarith
              linarith [hb.1]
            · have h2 : b ≤ a := hb.2
              linarith
            · have h2 : b ≤ a := hb.2
              linarith)
          simpa only [FB] using hcont
        have hsplit := six_Ioo_split hLbT1 hT1a hFAeq hFBeq hFAint hFBint
        have hpartA := six_b_partA_le a ((1 - a) / 6) ha0 ha13 (by linarith) (le_refl _)
        have hpartB := six_b_partB_le a ((1 - a) / 6) a ha0 ha13 (le_refl _) haT2 hT1a
        have hpartA' : (∫ b : ℝ, if (1 - a) / 8 < b ∧ b < (1 - a) / 6 then FA b else 0)
            ≤ KA (q ((1 - a) / 6)) / (a * (1 - a)) := by
          have h := hpartA
          dsimp only at h
          simpa only [FA, hqdef, hJAdef, hKAdef] using h
        have hpartB' : (∫ b : ℝ, if (1 - a) / 6 < b ∧ b < a then FB b else 0)
            ≤ (KB (q a) - KB (q ((1 - a) / 6))) / (a * (1 - a)) := by
          have h := hpartB
          dsimp only at h
          simpa only [FB, hqdef, hJBdef, hKBdef] using h
        have hsum := add_le_add hpartA' hpartB'
        have hqT1 : q ((1 - a) / 6) = 1 / 4 := by
          rw [hqdef]; exact six_qb_at_six a ha1
        have hqa_eq : q a = qa := by
          rw [hqdef, hqadef]; exact six_qb_at_a a ha3
        have hKquarter : KA (1 / 4) = KB (1 / 4) := by
          simp only [KA, KB, hKAdef, hKBdef]
          simpa only [pow_one] using six_KA_KB_quarter
        have hcombine : KA (q ((1 - a) / 6)) / (a * (1 - a))
            + (KB (q a) - KB (q ((1 - a) / 6))) / (a * (1 - a))
            = KB qa / (a * (1 - a)) := by
          rw [hqT1, hqa_eq, hKquarter]
          have hD : a * (1 - a) ≠ 0 := by
            exact (mul_pos ha0 (by linarith : 0 < 1 - a)).ne'
          field_simp [hD]
          ring
        refine (le_of_eq hsplit).trans ?_
        refine hsum.trans ?_
        rw [if_neg (by intro h; exact ha17 h.2), if_pos (by constructor <;> linarith)]
        exact le_of_eq hcombine
      · -- Case 3: 1/5 < a < 1/3
        have ha15' : 1 / 5 < a := lt_of_not_ge ha15
        have hLbT1 : (1 - a) / 8 ≤ (1 - a) / 6 := by linarith
        have hT1T2 : (1 - a) / 6 ≤ (1 - a) / 4 := by linarith
        have hT2a : (1 - a) / 4 ≤ a := by linarith
        let FA : ℝ → ℝ := fun b => (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
            + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000) / (a * b * (1 - a - b))
        let FB : ℝ → ℝ := fun b => (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
            + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
            + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
            + 633337 / 38400000) / (a * b * (1 - a - b))
        let FC : ℝ → ℝ := fun b => (5242169 / 38400000) / (a * b * (1 - a - b))
        have hFAeq : Set.EqOn F FA (Set.Ioo ((1 - a) / 8) ((1 - a) / 6)) := by
          intro b hb
          have hb6 : b ≤ (1 - a) / 6 := le_of_lt hb.2
          simp only [F, FA, hsdef, hqdef, hJAdef, if_pos hb6]
          exact six_one_div_mul _ _
        have hFBeq : Set.EqOn F FB (Set.Ioo ((1 - a) / 6) ((1 - a) / 4)) := by
          intro b hb
          have hb6 : ¬ b ≤ (1 - a) / 6 := by linarith [hb.1]
          have hb4 : b ≤ (1 - a) / 4 := le_of_lt hb.2
          simp only [F, FB, hsdef, hqdef, hJBdef, if_neg hb6, if_pos hb4]
          exact six_one_div_mul _ _
        have hFCeq : Set.EqOn F FC (Set.Ioo ((1 - a) / 4) a) := by
          intro b hb
          have hb6 : ¬ b ≤ (1 - a) / 6 := by linarith [hb.1]
          have hb4 : ¬ b ≤ (1 - a) / 4 := by linarith [hb.1]
          have hJB1eq : JB 1 = 5242169 / 38400000 := by
            simp only [hJBdef]
            exact six_JB_one_val
          simp only [F, FC, hsdef, hJB1eq, if_neg hb6, if_neg hb4]
          exact six_one_div_mul _ _
        have hFAint : IntervalIntegrable FA MeasureTheory.volume ((1 - a) / 8) ((1 - a) / 6) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hLbT1]
          have hcont := six_b_fA_cont (a := a) (L := (1 - a) / 8) (U := (1 - a) / 6) ha0 (by
            intro b hb
            refine ⟨?_, ?_, ?_⟩
            · have h0 : 0 < (1 - a) / 8 := by linarith
              linarith [hb.1]
            · have h2 : b ≤ (1 - a) / 6 := hb.2
              linarith
            · have h2 : b ≤ (1 - a) / 6 := hb.2
              linarith)
          simpa only [FA] using hcont
        have hFBint : IntervalIntegrable FB MeasureTheory.volume ((1 - a) / 6) ((1 - a) / 4) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hT1T2]
          have hcont := six_b_fB_cont (a := a) (L := (1 - a) / 6) (U := (1 - a) / 4) ha0 (by
            intro b hb
            refine ⟨?_, ?_, ?_⟩
            · have h0 : 0 < (1 - a) / 6 := by linarith
              linarith [hb.1]
            · have h2 : b ≤ (1 - a) / 4 := hb.2
              linarith
            · have h2 : b ≤ (1 - a) / 4 := hb.2
              linarith)
          simpa only [FB] using hcont
        have hFCint : IntervalIntegrable FC MeasureTheory.volume ((1 - a) / 4) a := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hT2a]
          have hcont := six_b_fC_cont (a := a) (L := (1 - a) / 4) (U := a)
            (JB1 := 5242169 / 38400000) ha0 (by norm_num) (by
              intro b hb
              refine ⟨?_, ?_⟩
              · have h0 : 0 < (1 - a) / 4 := by linarith
                linarith [hb.1]
              · have h2 : b ≤ a := hb.2
                linarith)
          simpa only [FC] using hcont
        have hsplit := six_Ioo_split3 hLbT1 hT1T2 hT2a hFAeq hFBeq hFCeq hFAint hFBint hFCint
        have hpartA := six_b_partA_le a ((1 - a) / 6) ha0 ha13 (by linarith) (le_refl _)
        have hpartB := six_b_partB_le a ((1 - a) / 6) ((1 - a) / 4) ha0 ha13 (le_refl _) (le_refl _) hT1T2
        have hpartC := six_b_partC_le a ha0 ha15' ha13
        have hpartA' : (∫ b : ℝ, if (1 - a) / 8 < b ∧ b < (1 - a) / 6 then FA b else 0)
            ≤ KA (q ((1 - a) / 6)) / (a * (1 - a)) := by
          have h := hpartA
          dsimp only at h
          simpa only [FA, hqdef, hJAdef, hKAdef] using h
        have hpartB' : (∫ b : ℝ, if (1 - a) / 6 < b ∧ b < (1 - a) / 4 then FB b else 0)
            ≤ (KB (q ((1 - a) / 4)) - KB (q ((1 - a) / 6))) / (a * (1 - a)) := by
          have h := hpartB
          dsimp only at h
          simpa only [FB, hqdef, hJBdef, hKBdef] using h
        have hpartC' : (∫ b : ℝ, if (1 - a) / 4 < b ∧ b < a then FC b else 0)
            ≤ (5242169 / 38400000) / (a * (1 - a)) * Real.log (3 * a / (1 - 2 * a)) := by
          have h := hpartC
          dsimp only at h
          simpa only [FC] using h
        have hsum := add_le_add (add_le_add hpartA' hpartB') hpartC'
        have hqT1 : q ((1 - a) / 6) = 1 / 4 := by
          rw [hqdef]; exact six_qb_at_six a ha1
        have hqT2 : q ((1 - a) / 4) = 1 := by
          rw [hqdef]; exact six_qb_at_four a ha1
        have hKquarter : KA (1 / 4) = KB (1 / 4) := by
          simp only [KA, KB, hKAdef, hKBdef]
          simpa only [pow_one] using six_KA_KB_quarter
        have hKB1 : KB 1 = 29099603083093 / 1146880000000000 := by
          simp only [KB, hKBdef]
          simpa only [pow_one] using six_KB_one_val
        have hratio : 3 * a / (1 - 2 * a) = (1 + t) / (1 - t) := by
          rw [htdef]
          have ha1p : a + 1 ≠ 0 := by linarith
          have h1 : 1 - 2 * a ≠ 0 := by linarith
          have h1' : 1 - a * 2 ≠ 0 := by linarith
          have hnum : 1 + (5 * a - 1) / (a + 1) = 6 * a / (a + 1) := by
            field_simp [ha1p]; ring
          have hden : 1 - (5 * a - 1) / (a + 1) = 2 * (1 - 2 * a) / (a + 1) := by
            field_simp [ha1p]; ring
          rw [hnum, hden]
          field_simp [ha1p, h1, h1']
          ring
        have hcombine : KA (q ((1 - a) / 6)) / (a * (1 - a))
            + (KB (q ((1 - a) / 4)) - KB (q ((1 - a) / 6))) / (a * (1 - a))
            + (5242169 / 38400000) / (a * (1 - a)) * Real.log (3 * a / (1 - 2 * a))
            = (29099603083093 / 1146880000000000
                + 5242169 / 38400000 * Real.log ((1 + t) / (1 - t))) / (a * (1 - a)) := by
          rw [hqT1, hqT2, hKquarter, hKB1]
          have hD : a * (1 - a) ≠ 0 := by
            exact (mul_pos ha0 (by linarith : 0 < 1 - a)).ne'
          rw [hratio]
          field_simp [hD]
          ring
        refine (le_of_eq hsplit).trans ?_
        refine hsum.trans ?_
        rw [if_neg (by intro h; exact ha17 h.2),
          if_neg (by intro h; exact ha15 h.2),
          if_pos (by constructor <;> linarith)]
        exact le_of_eq hcombine
  · -- nonbase
    have hzero : (∫ b : ℝ, if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then F b else 0) = 0 := by
      have hfun : (fun b : ℝ => if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then F b else 0)
          = fun _ => 0 := by
        funext b
        rw [if_neg]
        rintro ⟨hb0, hba, ha2, ha3, hb8⟩
        apply hbase
        constructor
        · by_contra hle
          push_neg at hle
          linarith
        · by_contra hle
          push_neg at hle
          linarith
      rw [hfun, MeasureTheory.integral_zero]
    rw [hzero]
    by_cases h1 : 1 / 9 ≤ a ∧ a ≤ 1 / 7
    · rw [if_pos h1]
      have haeq : a = 1 / 9 := by
        have hnot : ¬ 1 / 9 < a := by
          intro h; exact hbase ⟨h, by linarith [h1.2]⟩
        linarith
      have hqa0 : qa = 0 := by
        simp only [qa, hqadef]
        rw [haeq]; norm_num
      rw [hqa0]
      have hKA0 : KA 0 = 0 := by
        simp only [KA, hKAdef]
        exact six_KA_zero_val
      rw [hKA0]
      simp
    · rw [if_neg h1]
      by_cases h2 : 1 / 7 ≤ a ∧ a ≤ 1 / 5
      · exfalso
        exact hbase ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [if_neg h2]
        by_cases h3 : 1 / 5 ≤ a ∧ a < 1 / 3
        · exfalso
          exact hbase ⟨by linarith [h3.1], h3.2⟩
        · rw [if_neg h3]


lemma six_KA_nonneg { q : ℝ } (hx0 : (0) ≤ q) (hx1 : q ≤ (1/4)) :
    0 ≤ 53749367*q^9/300000000 - 492257513*q^8/800000000 + 90008057*q^7/100000000 - 29497813*q^6/37500000 + 48557369*q^5/100000000 - 6596259*q^4/100000000 + 118481*q^3/25000000 + 4293*q^2/25000000 := by
  have hl : 0 ≤ q - (0) := by linarith
  have hu : 0 ≤ (1/4) - q := by linarith
  have hid : (53749367*q^9/300000000 - 492257513*q^8/800000000 + 90008057*q^7/100000000 - 29497813*q^6/37500000 + 48557369*q^5/100000000 - 6596259*q^4/100000000 + 118481*q^3/25000000 + 4293*q^2/25000000) = (1099008/390625) * (q - (0))^(2) * ((1/4) - q)^(7) + (3055168/78125) * (q - (0))^(3) * ((1/4) - q)^(6) + (42190836/390625) * (q - (0))^(4) * ((1/4) - q)^(5) + (68839229/390625) * (q - (0))^(5) * ((1/4) - q)^(4) + (302504602/1171875) * (q - (0))^(6) * ((1/4) - q)^(3) + (1775114553/6250000) * (q - (0))^(7) * ((1/4) - q)^(2) + (6839090859/40000000) * (q - (0))^(8) * ((1/4) - q)^(1) + (1630511677/40000000) * (q - (0))^(9) * ((1/4) - q)^(0) := by ring
  rw [hid]
  positivity

lemma six_KB_nonneg { q : ℝ } (hx0 : (1/4) ≤ q) (hx1 : q ≤ (1)) :
    0 ≤ -6995841*q^10/625000000 + 134001389*q^9/1500000000 - 1334611271*q^8/4000000000 + 2748550841*q^7/3500000000 - 234637717*q^6/187500000 + 222651561323*q^5/160000000000 - 142220687707*q^4/128000000000 + 60470625041*q^3/96000000000 - 190067459*q^2/1000000000 + 906305247*q/32000000000 - 5657782702849/3440640000000000 := by
  have hl : 0 ≤ q - (1/4) := by linarith
  have hu : 0 ≤ (1) - q := by linarith
  have hid : (-6995841*q^10/625000000 + 134001389*q^9/1500000000 - 1334611271*q^8/4000000000 + 2748550841*q^7/3500000000 - 234637717*q^6/187500000 + 222651561323*q^5/160000000000 - 142220687707*q^4/128000000000 + 60470625041*q^3/96000000000 - 190067459*q^2/1000000000 + 906305247*q/32000000000 - 5657782702849/3440640000000000) = (1630511677/590490000000) * (q - (1/4))^(0) * ((1) - q)^(10) + (2488228717/36905625000) * (q - (1/4))^(1) * ((1) - q)^(9) + (236344203541/328050000000) * (q - (1/4))^(2) * ((1) - q)^(8) + (266311841771/61509375000) * (q - (1/4))^(3) * ((1) - q)^(7) + (434130973231/30754687500) * (q - (1/4))^(4) * ((1) - q)^(6) + (5650767681221/205031250000) * (q - (1/4))^(5) * ((1) - q)^(5) + (20893664186453/615093750000) * (q - (1/4))^(6) * ((1) - q)^(4) + (2881515607661/107641406250) * (q - (1/4))^(7) * ((1) - q)^(3) + (18838419797173/1435218750000) * (q - (1/4))^(8) * ((1) - q)^(2) + (4737735635729/1291696875000) * (q - (1/4))^(9) * ((1) - q)^(1) + (29099603083093/64584843750000) * (q - (1/4))^(10) * ((1) - q)^(0) := by ring
  rw [hid]
  positivity

private lemma six_F0_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => 347851709 * x ^ 5 / 25000 - 563903 * x ^ 4 / 64 + 6039987 * x ^ 3 / 2500 - 3448799 * x ^ 2 / 10000 + 62323 * x / 2500)
      (347851709 * q ^ 4 / 5000 - 563903 * q ^ 3 / 16 + 18119961 * q ^ 2 / 2500 - 3448799 * q / 5000 + 62323 / 2500) q := by
  have h5 := ((hasDerivAt_pow 5 q).const_mul ((347851709 : ℝ))).div_const 25000
  have h4 := ((hasDerivAt_pow 4 q).const_mul ((-563903 : ℝ))).div_const 64
  have h3 := ((hasDerivAt_pow 3 q).const_mul ((6039987 : ℝ))).div_const 2500
  have h2 := ((hasDerivAt_pow 2 q).const_mul ((-3448799 : ℝ))).div_const 10000
  have h1 := ((hasDerivAt_pow 1 q).const_mul ((62323 : ℝ))).div_const 2500
  have h := ((((h5.add h4).add h3).add h2).add h1)
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · ring

private lemma six_F3_hasDerivAt (q : ℝ) :
    HasDerivAt (fun x : ℝ => - 4167133 * x ^ 5 / 10000 + 6867399 * x ^ 4 / 10000 - 13636129 * x ^ 3 / 30000 + 334167 * x ^ 2 / 2000 - 154621 * x / 5000)
      (- 4167133 * q ^ 4 / 2000 + 6867399 * q ^ 3 / 2500 - 13636129 * q ^ 2 / 10000 + 334167 * q / 1000 - 154621 / 5000) q := by
  have h5 := ((hasDerivAt_pow 5 q).const_mul ((-4167133 : ℝ))).div_const 10000
  have h4 := ((hasDerivAt_pow 4 q).const_mul ((6867399 : ℝ))).div_const 10000
  have h3 := ((hasDerivAt_pow 3 q).const_mul ((-13636129 : ℝ))).div_const 30000
  have h2 := ((hasDerivAt_pow 2 q).const_mul ((334167 : ℝ))).div_const 2000
  have h1 := ((hasDerivAt_pow 1 q).const_mul ((-154621 : ℝ))).div_const 5000
  have h := ((((h5.add h4).add h3).add h2).add h1)
  convert h using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · ring


private lemma integral_congr_ae_finset {f g : ℝ → ℝ} (s : Finset ℝ)
    (h : ∀ x, x ∉ (s : Set ℝ) → f x = g x) : ∫ x : ℝ, f x = ∫ x : ℝ, g x := by
  apply MeasureTheory.integral_congr_ae
  have hnull : MeasureTheory.volume (s : Set ℝ) = 0 := s.countable_toSet.measure_zero _
  have hmem : ∀ᵐ x ∂MeasureTheory.volume, x ∉ (s : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using hnull
  filter_upwards [hmem] with x hx
  exact h x hx

set_option maxHeartbeats 4000000 in
private lemma six_a_outer_le :
    let KA : ℝ → ℝ := fun q => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
      + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
      + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
      + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000
    let KB : ℝ → ℝ := fun q => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
      - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
      - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
      - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
      - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
      - 5657782702849 / 3440640000000000
    let qa : ℝ → ℝ := fun a => (9 * a - 1) / (2 * (1 - 3 * a))
    let t : ℝ → ℝ := fun a => (5 * a - 1) / (a + 1)
    let KB1 : ℝ := 29099603083093 / 1146880000000000
    let JB1 : ℝ := 5242169 / 38400000
    (∫ a : ℝ, if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA (qa a) / (a * (1 - a))
       else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB (qa a) / (a * (1 - a))
       else if 1 / 5 ≤ a ∧ a < 1 / 3 then
         (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
       else 0)
    ≤ KB1 * (356531573683 / 2306601562500) + KB1 * (7 / 10)
      + JB1 * (679271971 / 1898437500) := by
  intro KA KB qa t KB1 JB1
  have hKAdef : KA = fun q : ℝ => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
      + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
      + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
      + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000 := rfl
  have hKBdef : KB = fun q : ℝ => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
      - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
      - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
      - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
      - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
      - 5657782702849 / 3440640000000000 := rfl
  have hqadef : qa = fun a : ℝ => (9 * a - 1) / (2 * (1 - 3 * a)) := rfl
  have htdef : t = fun a : ℝ => (5 * a - 1) / (a + 1) := rfl
  have hKB1def : KB1 = 29099603083093 / 1146880000000000 := rfl
  have hJB1def : JB1 = 5242169 / 38400000 := rfl
  have hKB1pos : 0 < KB1 := by simp only [hKB1def]; norm_num
  have hJB1pos : 0 < JB1 := by simp only [hJB1def]; norm_num
  let PA0 : ℝ → ℝ := fun a => 347851709 * a ^ 4 / 5000 - 563903 * a ^ 3 / 16
    + 18119961 * a ^ 2 / 2500 - 3448799 * a / 5000 + 62323 / 2500
  let PA3 : ℝ → ℝ := fun a => -4167133 * a ^ 4 / 2000 + 6867399 * a ^ 3 / 2500
    - 13636129 * a ^ 2 / 10000 + 334167 * a / 1000 - 154621 / 5000
  let F0 : ℝ → ℝ := fun a => 347851709 * a ^ 5 / 25000 - 563903 * a ^ 4 / 64
    + 6039987 * a ^ 3 / 2500 - 3448799 * a ^ 2 / 10000 + 62323 * a / 2500
  let F3 : ℝ → ℝ := fun a => -4167133 * a ^ 5 / 10000 + 6867399 * a ^ 4 / 10000
    - 13636129 * a ^ 3 / 30000 + 334167 * a ^ 2 / 2000 - 154621 * a / 5000
  have hF0_deriv : ∀ a : ℝ, HasDerivAt F0 (PA0 a) a := by
    intro a
    simpa only [PA0, F0] using six_F0_hasDerivAt a
  have hF3_deriv : ∀ a : ℝ, HasDerivAt F3 (PA3 a) a := by
    intro a
    simpa only [PA3, F3] using six_F3_hasDerivAt a
  -- Part 1
  have hPart1 : (∫ a : ℝ, if 1 / 9 < a ∧ a < 1 / 7 then KA (qa a) / (a * (1 - a)) else 0)
      ≤ KB1 * (F0 (1 / 7) - F0 (1 / 9)) := by
    have hLU : (1 / 9 : ℝ) ≤ 1 / 7 := by norm_num
    have hPA0cont : ContinuousOn PA0 (Set.Icc (1 / 9) (1 / 7)) := by
      simp only [PA0]; fun_prop
    have hgcont : ContinuousOn (fun a : ℝ => KB1 * PA0 a) (Set.Icc (1 / 9) (1 / 7)) :=
      hPA0cont.const_mul KB1
    have hf0 : ∀ a ∈ Set.Ioo (1 / 9) (1 / 7), 0 ≤ KA (qa a) / (a * (1 - a)) := by
      intro a ha
      have ha0 : (1 / 9 : ℝ) < a := ha.1
      have ha1 : a < 1 / 7 := ha.2
      have h3 : 0 < 1 - 3 * a := by linarith
      have hqa0 : 0 ≤ qa a := by
        simp only [hqadef]
        apply div_nonneg <;> linarith
      have hqa1 : qa a ≤ 1 / 4 := by
        simp only [hqadef]
        rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hKA0 := six_KA_nonneg (q := qa a) hqa0 hqa1
      have hden : 0 < a * (1 - a) := by
        have : 0 < a := by linarith
        have : 0 < 1 - a := by linarith
        positivity
      exact div_nonneg hKA0 hden.le
    have hle : ∀ a ∈ Set.Icc (1 / 9) (1 / 7), KA (qa a) / (a * (1 - a)) ≤ KB1 * PA0 a := by
      intro a ha
      have ha0 : (1 / 9 : ℝ) ≤ a := ha.1
      have ha17 : a ≤ 1 / 7 := ha.2
      have ha15 : a ≤ 1 / 5 := by linarith
      have h3 : 0 < 1 - 3 * a := by linarith
      have hqa0 : 0 ≤ qa a := by
        simp only [hqadef]
        apply div_nonneg <;> linarith
      have hqa1 : qa a ≤ 1 / 4 := by
        simp only [hqadef]
        rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hKAle := six_KA_le (q := qa a) hqa0 hqa1
      have hKAsq : KA (qa a) ≤ KB1 * (qa a) ^ 2 := by
        have heq : KB1 * (qa a) ^ 2 - KA (qa a)
            = -53749367 * (qa a) ^ 9 / 300000000 + 492257513 * (qa a) ^ 8 / 800000000
              - 90008057 * (qa a) ^ 7 / 100000000 + 29497813 * (qa a) ^ 6 / 37500000
              - 48557369 * (qa a) ^ 5 / 100000000 + 6596259 * (qa a) ^ 4 / 100000000
              - 118481 * (qa a) ^ 3 / 25000000
              + 28902660849493 * (qa a) ^ 2 / 1146880000000000 := by
          simp only [hKAdef, hKB1def]
          ring
        rw [← sub_nonneg, heq]
        exact hKAle
      have hPA0ineq := six_PA0_ineq (a := a) (by linarith) ha15
      have heq : -3130665381 * a ^ 8 / 1250 + 2721501129 * a ^ 7 / 500
          - 10808833147 * a ^ 6 / 2500 + 862411017 * a ^ 5 / 500
          - 965505881 * a ^ 4 / 2500 + 12450241 * a ^ 3 / 250
          - 4422571 * a ^ 2 / 1250 + 73573 * a / 625 - 1
          = PA0 a * (a * (1 - a) * (2 - 6 * a) ^ 2) - (9 * a - 1) ^ 2 := by
        simp only [PA0]; ring
      rw [heq] at hPA0ineq
      have hdenPA : 0 < a * (1 - a) * (2 - 6 * a) ^ 2 := by
        have ha1 : 0 < a := by linarith
        have h1a : 0 < 1 - a := by linarith
        have h2 : 0 < 2 - 6 * a := by linarith
        positivity
      have hqaeq : (qa a) ^ 2 / (a * (1 - a))
          = (9 * a - 1) ^ 2 / (a * (1 - a) * (2 - 6 * a) ^ 2) := by
        simp only [hqadef]
        rw [div_pow, div_div]
        have hsq : (2 * (1 - 3 * a)) ^ 2 = (2 - 6 * a) ^ 2 := by ring
        rw [hsq]
        congr 1
        ring
      have hPA0_ge : (qa a) ^ 2 / (a * (1 - a)) ≤ PA0 a := by
        rw [hqaeq, div_le_iff₀ hdenPA]
        linarith [hPA0ineq]
      have hden : 0 < a * (1 - a) := by
        have ha1 : 0 < a := by linarith
        have h1a : 0 < 1 - a := by linarith
        positivity
      calc KA (qa a) / (a * (1 - a))
          ≤ (KB1 * (qa a) ^ 2) / (a * (1 - a)) :=
            div_le_div_of_nonneg_right hKAsq hden.le
        _ = KB1 * ((qa a) ^ 2 / (a * (1 - a))) := by rw [mul_div_assoc]
        _ ≤ KB1 * PA0 a := mul_le_mul_of_nonneg_left hPA0_ge hKB1pos.le
    have hFderiv : ∀ a ∈ Set.Icc (1 / 9) (1 / 7),
        HasDerivAt (fun x : ℝ => KB1 * F0 x) (KB1 * PA0 a) a := by
      intro a ha
      simpa only [PA0, F0] using (hF0_deriv a).const_mul KB1
    have h := six_interval_le_antideriv_nonneg (L := (1 / 9 : ℝ)) (U := (1 / 7 : ℝ))
      (f := fun a => KA (qa a) / (a * (1 - a)))
      (g := fun a => KB1 * PA0 a) (F := fun a => KB1 * F0 a) hLU hf0 hgcont hle hFderiv
    have heq : (fun a : ℝ => KB1 * F0 a) (1 / 7) - (fun a : ℝ => KB1 * F0 a) (1 / 9)
        = KB1 * (F0 (1 / 7) - F0 (1 / 9)) := by ring
    rw [heq] at h
    exact h
  -- Part 2
  have hPart2 : (∫ a : ℝ, if 1 / 7 < a ∧ a < 1 / 5 then KB (qa a) / (a * (1 - a)) else 0)
      ≤ KB1 * (F0 (1 / 5) - F0 (1 / 7)) := by
    have hLU : (1 / 7 : ℝ) ≤ 1 / 5 := by norm_num
    have hPA0cont : ContinuousOn PA0 (Set.Icc (1 / 7) (1 / 5)) := by
      simp only [PA0]; fun_prop
    have hgcont : ContinuousOn (fun a : ℝ => KB1 * PA0 a) (Set.Icc (1 / 7) (1 / 5)) :=
      hPA0cont.const_mul KB1
    have hf0 : ∀ a ∈ Set.Ioo (1 / 7) (1 / 5), 0 ≤ KB (qa a) / (a * (1 - a)) := by
      intro a ha
      have ha0 : (1 / 7 : ℝ) < a := ha.1
      have ha1 : a < 1 / 5 := ha.2
      have h3 : 0 < 1 - 3 * a := by linarith
      have hqa0 : 1 / 4 ≤ qa a := by
        simp only [hqadef]
        rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hqa1 : qa a ≤ 1 := by
        simp only [hqadef]
        rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hKB0 := six_KB_nonneg (q := qa a) hqa0 hqa1
      have hden : 0 < a * (1 - a) := by
        have : 0 < a := by linarith
        have : 0 < 1 - a := by linarith
        positivity
      exact div_nonneg hKB0 hden.le
    have hle : ∀ a ∈ Set.Icc (1 / 7) (1 / 5), KB (qa a) / (a * (1 - a)) ≤ KB1 * PA0 a := by
      intro a ha
      have ha17 : (1 / 7 : ℝ) ≤ a := ha.1
      have ha15 : a ≤ 1 / 5 := ha.2
      have ha19 : 1 / 9 ≤ a := by linarith
      have h3 : 0 < 1 - 3 * a := by linarith
      have hqa0 : 0 ≤ qa a := by
        simp only [hqadef]
        apply div_nonneg <;> linarith
      have hqa1 : 1 / 4 ≤ qa a := by
        simp only [hqadef]
        rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hqa2 : qa a ≤ 1 := by
        simp only [hqadef]
        rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 3 * a))]
        linarith
      have hKBle := six_KB_le (q := qa a) hqa1 hqa2
      have hKBsq : KB (qa a) ≤ KB1 * (qa a) ^ 2 := by
        have heq : KB1 * (qa a) ^ 2 - KB (qa a)
            = 6995841 * (qa a) ^ 10 / 625000000 - 134001389 * (qa a) ^ 9 / 1500000000
              + 1334611271 * (qa a) ^ 8 / 4000000000 - 2748550841 * (qa a) ^ 7 / 3500000000
              + 234637717 * (qa a) ^ 6 / 187500000 - 222651561323 * (qa a) ^ 5 / 160000000000
              + 142220687707 * (qa a) ^ 4 / 128000000000 - 60470625041 * (qa a) ^ 3 / 96000000000
              + 247084170461013 * (qa a) ^ 2 / 1146880000000000
              - 906305247 * (qa a) / 32000000000
              + 5657782702849 / 3440640000000000 := by
          simp only [hKBdef, hKB1def]
          ring
        rw [← sub_nonneg, heq]
        exact hKBle
      have hPA0ineq := six_PA0_ineq (a := a) (by linarith) ha15
      have heq : -3130665381 * a ^ 8 / 1250 + 2721501129 * a ^ 7 / 500
          - 10808833147 * a ^ 6 / 2500 + 862411017 * a ^ 5 / 500
          - 965505881 * a ^ 4 / 2500 + 12450241 * a ^ 3 / 250
          - 4422571 * a ^ 2 / 1250 + 73573 * a / 625 - 1
          = PA0 a * (a * (1 - a) * (2 - 6 * a) ^ 2) - (9 * a - 1) ^ 2 := by
        simp only [PA0]; ring
      rw [heq] at hPA0ineq
      have hdenPA : 0 < a * (1 - a) * (2 - 6 * a) ^ 2 := by
        have ha1 : 0 < a := by linarith
        have h1a : 0 < 1 - a := by linarith
        have h2 : 0 < 2 - 6 * a := by linarith
        positivity
      have hqaeq : (qa a) ^ 2 / (a * (1 - a))
          = (9 * a - 1) ^ 2 / (a * (1 - a) * (2 - 6 * a) ^ 2) := by
        simp only [hqadef]
        rw [div_pow, div_div]
        have hsq : (2 * (1 - 3 * a)) ^ 2 = (2 - 6 * a) ^ 2 := by ring
        rw [hsq]
        congr 1
        ring
      have hPA0_ge : (qa a) ^ 2 / (a * (1 - a)) ≤ PA0 a := by
        rw [hqaeq, div_le_iff₀ hdenPA]
        linarith [hPA0ineq]
      have hden : 0 < a * (1 - a) := by
        have ha1 : 0 < a := by linarith
        have h1a : 0 < 1 - a := by linarith
        positivity
      calc KB (qa a) / (a * (1 - a))
          ≤ (KB1 * (qa a) ^ 2) / (a * (1 - a)) :=
            div_le_div_of_nonneg_right hKBsq hden.le
        _ = KB1 * ((qa a) ^ 2 / (a * (1 - a))) := by rw [mul_div_assoc]
        _ ≤ KB1 * PA0 a := mul_le_mul_of_nonneg_left hPA0_ge hKB1pos.le
    have hFderiv : ∀ a ∈ Set.Icc (1 / 7) (1 / 5),
        HasDerivAt (fun x : ℝ => KB1 * F0 x) (KB1 * PA0 a) a := by
      intro a ha
      simpa only [PA0, F0] using (hF0_deriv a).const_mul KB1
    have h := six_interval_le_antideriv_nonneg (L := (1 / 7 : ℝ)) (U := (1 / 5 : ℝ))
      (f := fun a => KB (qa a) / (a * (1 - a)))
      (g := fun a => KB1 * PA0 a) (F := fun a => KB1 * F0 a) hLU hf0 hgcont hle hFderiv
    have heq : (fun a : ℝ => KB1 * F0 a) (1 / 5) - (fun a : ℝ => KB1 * F0 a) (1 / 7)
        = KB1 * (F0 (1 / 5) - F0 (1 / 7)) := by ring
    rw [heq] at h
    exact h
  -- Part 3
  have hPart3 : (∫ a : ℝ, if 1 / 5 < a ∧ a < 1 / 3 then
        (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a)) else 0)
      ≤ KB1 * (7 / 10) + JB1 * (679271971 / 1898437500) := by
    have hLU : (1 / 5 : ℝ) ≤ 1 / 3 := by norm_num
    have hPA3cont : ContinuousOn PA3 (Set.Icc (1 / 5) (1 / 3)) := by
      simp only [PA3]; fun_prop
    have htcont : ContinuousOn t (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < a + 1 := by linarith [ha.1]
        positivity
    have ht_bounds : ∀ a ∈ Set.Icc (1 / 5) (1 / 3), 0 ≤ t a ∧ t a ≤ 1 / 2 := by
      intro a ha
      have hap : 0 < a + 1 := by linarith [ha.1]
      constructor
      · simp only [htdef]
        apply div_nonneg <;> linarith [ha.1]
      · simp only [htdef]
        rw [div_le_iff₀ hap]
        linarith [ha.2]
    have hratio_cont : ContinuousOn (fun a : ℝ => (1 + t a) / (1 - t a))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · exact continuousOn_const.add htcont
      · exact continuousOn_const.sub htcont
      · intro a ha
        have hb := ht_bounds a ha
        have : 0 < 1 - t a := by linarith [hb.2]
        linarith
    have hlog_cont : ContinuousOn (fun a : ℝ => Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.log hratio_cont
      intro a ha
      have hb := ht_bounds a ha
      have h1 : 0 < 1 - t a := by linarith [hb.2]
      have h2 : 0 < 1 + t a := by linarith [hb.1]
      exact (div_pos h2 h1).ne'
    have hnumcont : ContinuousOn (fun a : ℝ => KB1 + JB1 * Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) :=
      continuousOn_const.add (hlog_cont.const_mul JB1)
    have hdencont : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 5) (1 / 3)) := by
      fun_prop
    have hfcont : ContinuousOn (fun a : ℝ =>
        (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a)))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply hnumcont.div hdencont
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne'
    have hgcont : ContinuousOn (fun a : ℝ => KB1 / (a * (1 - a)) + JB1 * PA3 a)
        (Set.Icc (1 / 5) (1 / 3)) := by
      have h1 : ContinuousOn (fun a : ℝ => KB1 / (a * (1 - a))) (Set.Icc (1 / 5) (1 / 3)) := by
        apply continuousOn_const.div hdencont
        intro a ha
        have : 0 < a * (1 - a) := by
          have : 0 < a := by linarith [ha.1]
          have : 0 < 1 - a := by linarith [ha.2]
          positivity
        exact this.ne'
      exact h1.add (hPA3cont.const_mul JB1)
    have hf0 : ∀ a ∈ Set.Ioo (1 / 5) (1 / 3),
        0 ≤ (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a)) := by
      intro a ha
      have haIcc : a ∈ Set.Icc (1 / 5) (1 / 3) := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
      have hb := ht_bounds a haIcc
      have hL0 : 0 ≤ Real.log ((1 + t a) / (1 - t a)) := by
        apply Real.log_nonneg
        have hden : 0 < 1 - t a := by linarith [hb.2]
        rw [le_div_iff₀ hden]
        linarith [hb.1]
      have hnum : 0 < KB1 + JB1 * Real.log ((1 + t a) / (1 - t a)) := by
        nlinarith [hKB1pos, hJB1pos, hL0]
      have hden : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact div_nonneg hnum.le hden.le
    have hle : ∀ a ∈ Set.Icc (1 / 5) (1 / 3),
        (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
          ≤ KB1 / (a * (1 - a)) + JB1 * PA3 a := by
      intro a ha
      have hb := ht_bounds a ha
      have hden : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      have hden_ne : a * (1 - a) ≠ 0 := hden.ne'
      have hlog_le := six_log_le_poly (z := t a) hb.1 hb.2
      have hPA3ineq := six_PA3_ineq (a := a) (by linarith [ha.1]) (by linarith [ha.2])
      have heq : 87509793 * a ^ 9 / 100 + 149118207 * a ^ 8 / 250
          - 867364323 * a ^ 7 / 500 - 186277791 * a ^ 6 / 250
          + 582318009 * a ^ 5 / 500 + 8566131 * a ^ 4 / 250
          - 169796069 * a ^ 3 / 500 + 33209703 * a ^ 2 / 250
          - 5178291 * a / 250 + 1187
          = PA3 a * (a * (1 - a) * 420 * (a + 1) ^ 3)
            - (840 * (5 * a - 1) * (a + 1) ^ 2 + 347 * (5 * a - 1) ^ 3) := by
        simp only [PA3]; ring
      rw [heq] at hPA3ineq
      have hap : 0 < a + 1 := by linarith [ha.1]
      have hNpos : 0 < 420 * (a + 1) ^ 3 := by positivity
      have hNdiv : (840 * (5 * a - 1) * (a + 1) ^ 2 + 347 * (5 * a - 1) ^ 3)
          / (420 * (a + 1) ^ 3) = 2 * t a + (347 / 420) * (t a) ^ 3 := by
        simp only [htdef]
        field_simp [hap.ne']
        ring
      have hfrac_le : 2 * t a + (347 / 420) * (t a) ^ 3 ≤ PA3 a * (a * (1 - a)) := by
        rw [← hNdiv, div_le_iff₀ hNpos]
        linarith [hPA3ineq]
      have hPA3_ge : (2 * t a + (347 / 420) * (t a) ^ 3) / (a * (1 - a)) ≤ PA3 a := by
        rw [div_le_iff₀ hden]
        exact hfrac_le
      have hlog_div : Real.log ((1 + t a) / (1 - t a)) / (a * (1 - a))
          ≤ (2 * t a + (347 / 420) * (t a) ^ 3) / (a * (1 - a)) :=
        div_le_div_of_nonneg_right hlog_le hden.le
      have hL_le : Real.log ((1 + t a) / (1 - t a)) / (a * (1 - a)) ≤ PA3 a :=
        hlog_div.trans hPA3_ge
      have hsplit : (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
          = KB1 / (a * (1 - a)) + JB1 * (Real.log ((1 + t a) / (1 - t a)) / (a * (1 - a))) := by
        field_simp [hden_ne]
      rw [hsplit]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL_le hJB1pos.le)
    have hFderiv : ∀ a ∈ Set.Icc (1 / 5) (1 / 3),
        HasDerivAt (fun x : ℝ => KB1 * (Real.log x - Real.log (1 - x)) + JB1 * F3 x)
          (KB1 / (a * (1 - a)) + JB1 * PA3 a) a := by
      intro a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have h1a : 0 < 1 - a := by linarith [ha.2]
      have hl1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / a) a := by
        simpa [one_div] using Real.hasDerivAt_log ha0.ne'
      have hl2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (1 / (1 - a) * (-1)) a := by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := by
          have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) a := hasDerivAt_const a 1
          have h1 : HasDerivAt (fun x : ℝ => x) (1 : ℝ) a := hasDerivAt_id a
          convert h0.sub h1 using 1
          ring
        convert hlin.log h1a.ne' using 1
        field_simp [h1a.ne']
      have hlogd := (hl1.sub hl2).const_mul KB1
      have hF3d := (hF3_deriv a).const_mul JB1
      have hsum := hlogd.add hF3d
      have hderiv_eq : KB1 * (1 / a - 1 / (1 - a) * (-1)) + JB1 * PA3 a
          = KB1 / (a * (1 - a)) + JB1 * PA3 a := by
        field_simp [ha0.ne', h1a.ne']
        ring
      have hfun_eq : (fun x : ℝ => KB1 * (Real.log x - Real.log (1 - x)) + JB1 * F3 x)
          = (fun x : ℝ => KB1 * (Real.log x - Real.log (1 - x)) + JB1 * F3 x) := rfl
      rw [← hderiv_eq]
      convert hsum using 1
    have h := six_interval_le_antideriv_nonneg (L := (1 / 5 : ℝ)) (U := (1 / 3 : ℝ))
      (f := fun a => (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a)))
      (g := fun a => KB1 / (a * (1 - a)) + JB1 * PA3 a)
      (F := fun a => KB1 * (Real.log a - Real.log (1 - a)) + JB1 * F3 a) hLU
      hf0 hgcont hle hFderiv
    have hFval : (fun a : ℝ => KB1 * (Real.log a - Real.log (1 - a)) + JB1 * F3 a) (1 / 3)
        - (fun a : ℝ => KB1 * (Real.log a - Real.log (1 - a)) + JB1 * F3 a) (1 / 5)
        = KB1 * Real.log 2 + JB1 * (679271971 / 1898437500) := by
      have hlog2 : (Real.log (1 / 3 : ℝ) - Real.log (1 - 1 / 3))
          - (Real.log (1 / 5 : ℝ) - Real.log (1 - 1 / 5)) = Real.log 2 := by
        have h13 : Real.log (1 / 3 : ℝ) - Real.log (1 - 1 / 3) = Real.log (1 / 2) := by
          rw [← Real.log_div (by norm_num : (1 / 3 : ℝ) ≠ 0) (by norm_num : (1 - 1 / 3 : ℝ) ≠ 0)]
          norm_num
        have h15 : Real.log (1 / 5 : ℝ) - Real.log (1 - 1 / 5) = Real.log (1 / 4) := by
          rw [← Real.log_div (by norm_num : (1 / 5 : ℝ) ≠ 0) (by norm_num : (1 - 1 / 5 : ℝ) ≠ 0)]
          norm_num
        have hratio : Real.log (1 / 2 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 2 := by
          rw [← Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 / 4 : ℝ) ≠ 0)]
          norm_num
        rw [h13, h15, hratio]
      have hF3diff : F3 (1 / 3) - F3 (1 / 5) = 679271971 / 1898437500 := by
        simp only [F3]; norm_num
      have hexpr : (KB1 * (Real.log (1 / 3) - Real.log (1 - 1 / 3)) + JB1 * F3 (1 / 3))
          - (KB1 * (Real.log (1 / 5) - Real.log (1 - 1 / 5)) + JB1 * F3 (1 / 5))
          = KB1 * ((Real.log (1 / 3) - Real.log (1 - 1 / 3))
              - (Real.log (1 / 5) - Real.log (1 - 1 / 5)))
            + JB1 * (F3 (1 / 3) - F3 (1 / 5)) := by ring
      rw [hexpr, hlog2, hF3diff]
    rw [hFval] at h
    have hlog2_le : Real.log 2 ≤ (7 / 10 : ℝ) := by
      have h := six_log_le_poly (z := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
      have harg : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
      rw [harg] at h
      have hnum : 2 * (1 / 3 : ℝ) + (347 / 420) * (1 / 3 : ℝ) ^ 3 ≤ 7 / 10 := by norm_num
      linarith
    have hlog2m := mul_le_mul_of_nonneg_left hlog2_le hKB1pos.le
    linarith
  -- combine via split3
  let G : ℝ → ℝ := fun a => if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA (qa a) / (a * (1 - a))
       else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB (qa a) / (a * (1 - a))
       else if 1 / 5 ≤ a ∧ a < 1 / 3 then
         (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
       else 0
  let FA : ℝ → ℝ := fun a => KA (qa a) / (a * (1 - a))
  let FB : ℝ → ℝ := fun a => KB (qa a) / (a * (1 - a))
  let FC : ℝ → ℝ := fun a => (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
  have hFAeq : Set.EqOn G FA (Set.Ioo (1 / 9) (1 / 7)) := by
    intro a ha
    have h1 : 1 / 9 ≤ a ∧ a ≤ 1 / 7 := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
    simp only [G, FA, if_pos h1]
  have hFBeq : Set.EqOn G FB (Set.Ioo (1 / 7) (1 / 5)) := by
    intro a ha
    have h1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by
      intro hh; linarith [ha.1, hh.2]
    have h2 : 1 / 7 ≤ a ∧ a ≤ 1 / 5 := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
    simp only [G, FB, if_neg h1, if_pos h2]
  have hFCeq : Set.EqOn G FC (Set.Ioo (1 / 5) (1 / 3)) := by
    intro a ha
    have h1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by
      intro hh; linarith [ha.1, hh.2]
    have h2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by
      intro hh; linarith [ha.1, hh.2]
    have h3 : 1 / 5 ≤ a ∧ a < 1 / 3 := ⟨le_of_lt ha.1, ha.2⟩
    simp only [G, FC, if_neg h1, if_neg h2, if_pos h3]
  have hFAcont : ContinuousOn FA (Set.Icc (1 / 9) (1 / 7)) := by
    have hqacont : ContinuousOn (fun a : ℝ => (9 * a - 1) / (2 * (1 - 3 * a)))
        (Set.Icc (1 / 9) (1 / 7)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < 2 * (1 - 3 * a) := by linarith [ha.2]
        positivity
    have hKAcont : Continuous KA := by
      simp only [hKAdef]; fun_prop
    have hnum : ContinuousOn (fun a : ℝ => KA (qa a)) (Set.Icc (1 / 9) (1 / 7)) := by
      have hq' : ContinuousOn qa (Set.Icc (1 / 9) (1 / 7)) := by
        simpa only [hqadef] using hqacont
      exact hKAcont.comp_continuousOn hq'
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 9) (1 / 7)) := by
      fun_prop
    exact hnum.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hFBcont : ContinuousOn FB (Set.Icc (1 / 7) (1 / 5)) := by
    have hqacont : ContinuousOn (fun a : ℝ => (9 * a - 1) / (2 * (1 - 3 * a)))
        (Set.Icc (1 / 7) (1 / 5)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < 2 * (1 - 3 * a) := by linarith [ha.2]
        positivity
    have hKBcont : Continuous KB := by
      simp only [hKBdef]; fun_prop
    have hnum : ContinuousOn (fun a : ℝ => KB (qa a)) (Set.Icc (1 / 7) (1 / 5)) := by
      have hq' : ContinuousOn qa (Set.Icc (1 / 7) (1 / 5)) := by
        simpa only [hqadef] using hqacont
      exact hKBcont.comp_continuousOn hq'
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 7) (1 / 5)) := by
      fun_prop
    exact hnum.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hFCcont : ContinuousOn FC (Set.Icc (1 / 5) (1 / 3)) := by
    have htcont : ContinuousOn t (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < a + 1 := by linarith [ha.1]
        positivity
    have ht_bounds : ∀ a ∈ Set.Icc (1 / 5) (1 / 3), 0 ≤ t a ∧ t a ≤ 1 / 2 := by
      intro a ha
      have hap : 0 < a + 1 := by linarith [ha.1]
      constructor
      · simp only [htdef]
        apply div_nonneg <;> linarith [ha.1]
      · simp only [htdef]
        rw [div_le_iff₀ hap]
        linarith [ha.2]
    have hratio_cont : ContinuousOn (fun a : ℝ => (1 + t a) / (1 - t a))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · exact continuousOn_const.add htcont
      · exact continuousOn_const.sub htcont
      · intro a ha
        have hb := ht_bounds a ha
        have : 0 < 1 - t a := by linarith [hb.2]
        linarith
    have hlog_cont : ContinuousOn (fun a : ℝ => Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.log hratio_cont
      intro a ha
      have hb := ht_bounds a ha
      have h1 : 0 < 1 - t a := by linarith [hb.2]
      have h2 : 0 < 1 + t a := by linarith [hb.1]
      exact (div_pos h2 h1).ne'
    have hnumcont : ContinuousOn (fun a : ℝ => KB1 + JB1 * Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) :=
      continuousOn_const.add (hlog_cont.const_mul JB1)
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 5) (1 / 3)) := by
      fun_prop
    exact hnumcont.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hFAint : IntervalIntegrable FA MeasureTheory.volume (1 / 9) (1 / 7) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1/9:ℝ) ≤ 1/7)]
    exact hFAcont
  have hFBint : IntervalIntegrable FB MeasureTheory.volume (1 / 7) (1 / 5) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1/7:ℝ) ≤ 1/5)]
    exact hFBcont
  have hFCint : IntervalIntegrable FC MeasureTheory.volume (1 / 5) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1/5:ℝ) ≤ 1/3)]
    exact hFCcont
  have hsplit := six_Ioo_split3 (L := (1/9:ℝ)) (M₁ := (1/7:ℝ)) (M₂ := (1/5:ℝ)) (U := (1/3:ℝ))
    (by norm_num) (by norm_num) (by norm_num) hFAeq hFBeq hFCeq hFAint hFBint hFCint
  have hGeq : (∫ a : ℝ, G a) = ∫ a : ℝ, if 1 / 9 < a ∧ a < 1 / 3 then G a else 0 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with a
    by_cases h : 1 / 9 < a ∧ a < 1 / 3
    · simp only [if_pos h]
    · simp only [if_neg h]
      simp only [G]
      by_cases hlt9 : a < 1 / 9
      · have h1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by intro hh; linarith [hlt9, hh.1]
        have h2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by intro hh; linarith [hlt9, hh.1]
        have h3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by intro hh; linarith [hlt9, hh.1]
        simp only [if_neg h1, if_neg h2, if_neg h3]
      · have ha9 : 1 / 9 ≤ a := le_of_not_gt hlt9
        by_cases heq9 : a = 1 / 9
        · subst heq9
          have h1 : 1 / 9 ≤ (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) ≤ 1 / 7 := by norm_num
          simp only [if_pos h1]
          have hqa0 : qa (1 / 9) = 0 := by
            simp only [hqadef]; norm_num
          rw [hqa0]
          have hKA0 : KA 0 = 0 := by
            simp only [hKAdef]
            exact six_KA_zero_val
          rw [hKA0]
          simp
        · have ha92 : 1 / 9 < a := lt_of_le_of_ne ha9 (Ne.symm heq9)
          have hge3 : 1 / 3 ≤ a := by
            by_contra hlt3
            push_neg at hlt3
            exact h ⟨ha92, hlt3⟩
          have h1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by
            intro hh
            have hlt : a < 1 / 3 := by linarith [hh.2]
            exact h ⟨ha92, hlt⟩
          have h2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by
            intro hh
            have hlt : a < 1 / 3 := by linarith [hh.2]
            exact h ⟨ha92, hlt⟩
          have h3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by
            intro hh; linarith [hge3, hh.2]
          simp only [if_neg h1, if_neg h2, if_neg h3]
  have horig : (∫ a : ℝ, if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA (qa a) / (a * (1 - a))
       else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB (qa a) / (a * (1 - a))
       else if 1 / 5 ≤ a ∧ a < 1 / 3 then
         (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
       else 0) = ∫ a : ℝ, G a := rfl
  rw [horig, hGeq, hsplit]
  have hsum := add_le_add (add_le_add hPart1 hPart2) hPart3
  simp only [FA, FB, FC] at hsum ⊢
  -- bound F0 difference sums
  have hF0sum : KB1 * (F0 (1 / 7) - F0 (1 / 9)) + KB1 * (F0 (1 / 5) - F0 (1 / 7))
      ≤ KB1 * (356531573683 / 2306601562500) := by
    have hIq : F0 (1 / 5) - F0 (1 / 9) = 356531573683 / 2306601562500 := by
      simp only [F0]; norm_num
    have : KB1 * (F0 (1 / 7) - F0 (1 / 9)) + KB1 * (F0 (1 / 5) - F0 (1 / 7))
        = KB1 * (F0 (1 / 5) - F0 (1 / 9)) := by ring
    rw [this, hIq]
  linarith



private lemma integrable_congr_ae_finset {f g : ℝ → ℝ} (s : Finset ℝ)
    (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    (h : ∀ x, x ∉ (s : Set ℝ) → f x = g x) :
    MeasureTheory.Integrable g MeasureTheory.volume := by
  have hnull : MeasureTheory.volume (s : Set ℝ) = 0 := s.countable_toSet.measure_zero _
  have hmem : ∀ᵐ x ∂MeasureTheory.volume, x ∉ (s : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using hnull
  exact hf.congr (by filter_upwards [hmem] with x hx; exact (h x hx))

private lemma six_Ed_integrable (a b c : ℝ) :
    MeasureTheory.Integrable (fun d : ℝ =>
      if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d then
          6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
            - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
            + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
            - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
            + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
            / (a * b * c * d * (1 - a - b - c - d)) else 0) MeasureTheory.volume := by
  by_cases hbase : 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1
  · obtain ⟨hc0, hcb, hba, ha2, ha3, habc⟩ := hbase
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hQ0 : 0 < 1 - a - b - c := by linarith
    have hQ0c : 0 < 1 - a - b - c - c := by linarith
    by_cases hLc : (1 - a - b - c) / 6 ≤ c
    · have hcont : ContinuousOn (fun d : ℝ =>
          6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
            - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
            + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
            - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
            + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
            / (a * b * c * d * (1 - a - b - c - d)))
          (Set.Icc ((1 - a - b - c) / 6) c) := by
        have hzcont : ContinuousOn (fun d : ℝ => 6 * d / (1 - a - b - c) - 1)
            (Set.Icc ((1 - a - b - c) / 6) c) := by
          apply ContinuousOn.sub
          · apply ContinuousOn.div (by fun_prop) continuousOn_const
            intro d hd; exact hQ0.ne'
          · exact continuousOn_const
        have hmincont : ContinuousOn (fun d : ℝ => min (6 * d / (1 - a - b - c) - 1) (1 / 2))
            (Set.Icc ((1 - a - b - c) / 6) c) := hzcont.inf continuousOn_const
        have hQ6cont := six_Q6_cont hmincont
        have hnum : ContinuousOn (fun d : ℝ =>
            6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120))
            (Set.Icc ((1 - a - b - c) / 6) c) := hQ6cont.const_mul 6
        have hdencont : ContinuousOn (fun d : ℝ => a * b * c * d * (1 - a - b - c - d))
            (Set.Icc ((1 - a - b - c) / 6) c) := by fun_prop
        have hdiv := hnum.div hdencont (by
          intro d hd
          have hd0 : 0 < d := by linarith [hd.1, hQ0]
          have hQd : 0 < 1 - a - b - c - d := by linarith [hd.2, hQ0c]
          exact (mul_pos (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hd0) hQd).ne')
        convert hdiv using 1
      have hint := six_integrable_Ioo hLc hcont
      refine hint.congr ?_
      filter_upwards with d
      by_cases h : (1 - a - b - c) / 6 < d ∧ d < c
      · have hcond : 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
            a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d := by
          refine ⟨?_, h.2, hcb, hba, ha2, ha3, habc, h.1⟩
          linarith [h.1, hQ0]
        simp only [if_pos hcond, if_pos h]
      · have hnc : ¬ (0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
            a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d) := by
          intro hh
          exact h ⟨hh.2.2.2.2.2.2.2, hh.2.1⟩
        simp only [if_neg hnc, if_neg h]
    · have hzero : (fun d : ℝ =>
          if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
            a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d then
              6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
                - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
                + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
                - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
                + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
                / (a * b * c * d * (1 - a - b - c - d)) else 0) = fun _ => 0 := by
        funext d
        rw [if_neg]
        rintro ⟨hd0, hdc, hcb', hba', ha2', ha3', habc', hQd⟩
        linarith
      rw [hzero]
      change MeasureTheory.Integrable (0 : ℝ → ℝ) MeasureTheory.volume
      exact MeasureTheory.integrable_zero (α := ℝ) (ε' := ℝ) MeasureTheory.volume
  · have hzero : (fun d : ℝ =>
        if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
          a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d then
            6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
              / (a * b * c * d * (1 - a - b - c - d)) else 0) = fun _ => 0 := by
      funext d
      rw [if_neg]
      rintro ⟨hd0, hdc, hcb', hba', ha2', ha3', habc', hQd⟩
      apply hbase
      exact ⟨by linarith [hd0, hdc], hcb', hba', ha2', ha3', habc'⟩
    rw [hzero]
    change MeasureTheory.Integrable (0 : ℝ → ℝ) MeasureTheory.volume
    exact MeasureTheory.integrable_zero (α := ℝ) (ε' := ℝ) MeasureTheory.volume



private lemma six_one_div_mul_c (D X : ℝ) : 1 / D * X = X / D := by
  rw [div_eq_mul_inv (1 : ℝ) D, one_mul, div_eq_mul_inv X D, mul_comm]

private lemma six_R_cont_c {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 21087 * f x ^ 10 / 112000 - 348203 * f x ^ 9 / 604800
      + 657887 * f x ^ 8 / 537600 - 2617 * f x ^ 7 / 2100 + 7751 * f x ^ 6 / 5760
      - 683 * f x ^ 5 / 600 + 9 * f x ^ 4 / 10) t := by
  have h10 := ((hf.pow 10).const_mul (21087 : ℝ)).div_const 112000
  have h9 := ((hf.pow 9).const_mul (348203 : ℝ)).div_const 604800
  have h8 := ((hf.pow 8).const_mul (657887 : ℝ)).div_const 537600
  have h7 := ((hf.pow 7).const_mul (2617 : ℝ)).div_const 2100
  have h6 := ((hf.pow 6).const_mul (7751 : ℝ)).div_const 5760
  have h5 := ((hf.pow 5).const_mul (683 : ℝ)).div_const 600
  have h4 := ((hf.pow 4).const_mul (9 : ℝ)).div_const 10
  have h := ((((((h10.sub h9).add h8).sub h7).add h6).sub h5).add h4)
  convert h using 1

private lemma six_qc_cont_c {s L U : ℝ} (h : ∀ c ∈ Set.Icc L U, s - c ≠ 0) :
    ContinuousOn (fun c : ℝ => 3 * c / (s - c) - 1 / 2) (Set.Icc L U) := by
  have hnum : ContinuousOn (fun c : ℝ => 3 * c) (Set.Icc L U) := by fun_prop
  have hden : ContinuousOn (fun c : ℝ => s - c) (Set.Icc L U) := by fun_prop
  exact (hnum.div hden h).sub continuousOn_const

set_option maxHeartbeats 2000000 in
private lemma six_Cd_integrable (a b : ℝ) :
    MeasureTheory.Integrable (fun c : ℝ =>
      let Q0 : ℝ := 1 - a - b - c
      let q : ℝ := 3 * (c / Q0) - 1 / 2
      let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
      if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          (1 - a - b - c) / 6 < c then
        1 / (a * b * c * Q0) *
          (if c / Q0 ≤ 1 / 4 then
            (21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800
              + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100
              + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600
              + 9 * (2 * q) ^ 4 / 10)
           else
            (21087 * (1 / 2 : ℝ) ^ 10 / 112000 - 348203 * (1 / 2 : ℝ) ^ 9 / 604800
              + 657887 * (1 / 2 : ℝ) ^ 8 / 537600 - 2617 * (1 / 2 : ℝ) ^ 7 / 2100
              + 7751 * (1 / 2 : ℝ) ^ 6 / 5760 - 683 * (1 / 2 : ℝ) ^ 5 / 600
              + 9 * (1 / 2 : ℝ) ^ 4 / 10)
            + 6 * ((1 / 2 : ℝ) ^ 3 / 2 - 7 * (1 / 2 : ℝ) ^ 4 / 16
                + 5 * (1 / 2 : ℝ) ^ 5 / 8 - 97 * (1 / 2 : ℝ) ^ 6 / 160
                + 781 * (1 / 2 : ℝ) ^ 7 / 1120) *
              (2 * zl + (347 / 420) * zl ^ 3)) else 0) MeasureTheory.volume := by
  by_cases hbase : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1
  · obtain ⟨hb0, hba, ha2, ha3⟩ := hbase
    have ha0 : 0 < a := by linarith
    have hs : 0 < 1 - a - b := by linarith
    have hUdef : (0 : ℝ) ≤ min b ((1 - a - b) / 3) := by positivity
    -- the outer condition is equivalent to s/7<c∧c<min b (s/3)
    have hcond : ∀ c : ℝ,
        (0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          (1 - a - b - c) / 6 < c) ↔
        ((1 - a - b) / 7 < c ∧ c < min b ((1 - a - b) / 3)) := by
      intro c
      constructor
      · rintro ⟨hc0, hcb, hba', ha2', ha3', habc, hc6⟩
        refine ⟨?_, lt_min hcb ?_⟩
        · linarith
        · linarith
      · rintro ⟨hL, hU⟩
        have hcb : c < b := lt_of_lt_of_le hU (min_le_left _ _)
        have hcs3 : c < (1 - a - b) / 3 := lt_of_lt_of_le hU (min_le_right _ _)
        have hc0 : 0 < c := by linarith
        refine ⟨hc0, hcb, hba, ha2, ha3, ?_, ?_⟩
        · linarith
        · linarith
    let s : ℝ := 1 - a - b
    have hsdef : s = 1 - a - b := rfl
    by_cases hLU : s / 7 < min b (s / 3)
    · let q : ℝ → ℝ := fun c => 3 * (c / (s - c)) - 1 / 2
      let CA : ℝ → ℝ := fun c =>
        (21087 * (2 * q c) ^ 10 / 112000 - 348203 * (2 * q c) ^ 9 / 604800
          + 657887 * (2 * q c) ^ 8 / 537600 - 2617 * (2 * q c) ^ 7 / 2100
          + 7751 * (2 * q c) ^ 6 / 5760 - 683 * (2 * q c) ^ 5 / 600
          + 9 * (2 * q c) ^ 4 / 10) / (a * b * c * (s - c))
      let zl : ℝ → ℝ := fun c => (4 * q c - 1) / (2 * (q c + 2))
      let CB : ℝ → ℝ := fun c =>
        ((21087 * (1 / 2 : ℝ) ^ 10 / 112000 - 348203 * (1 / 2 : ℝ) ^ 9 / 604800
            + 657887 * (1 / 2 : ℝ) ^ 8 / 537600 - 2617 * (1 / 2 : ℝ) ^ 7 / 2100
            + 7751 * (1 / 2 : ℝ) ^ 6 / 5760 - 683 * (1 / 2 : ℝ) ^ 5 / 600
            + 9 * (1 / 2 : ℝ) ^ 4 / 10)
          + 6 * ((1 / 2 : ℝ) ^ 3 / 2 - 7 * (1 / 2 : ℝ) ^ 4 / 16
              + 5 * (1 / 2 : ℝ) ^ 5 / 8 - 97 * (1 / 2 : ℝ) ^ 6 / 160
              + 781 * (1 / 2 : ℝ) ^ 7 / 1120) *
            (2 * zl c + (347 / 420) * zl c ^ 3)) / (a * b * c * (s - c))
      have hcond_s : ∀ c : ℝ,
          (0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
            (1 - a - b - c) / 6 < c) ↔ (s / 7 < c ∧ c < min b (s / 3)) := by
        intro c
        have h := hcond c
        simpa only [hsdef] using h
      have hCAcont : ContinuousOn CA (Set.Icc (s / 7) (s / 5)) := by
        have hqcont : ContinuousOn q (Set.Icc (s / 7) (s / 5)) := by
          have h := six_qc_cont_c (s := s) (L := s / 7) (U := s / 5) (by
            intro c hc
            have hcs : 0 < s - c := by linarith [hc.2, hs]
            exact hcs.ne')
          convert h using 1
          funext c; simp only [q]; rw [← mul_div_assoc]
        have hRcont : ContinuousOn (fun c : ℝ => 21087 * (2 * q c) ^ 10 / 112000
            - 348203 * (2 * q c) ^ 9 / 604800 + 657887 * (2 * q c) ^ 8 / 537600
            - 2617 * (2 * q c) ^ 7 / 2100 + 7751 * (2 * q c) ^ 6 / 5760
            - 683 * (2 * q c) ^ 5 / 600 + 9 * (2 * q c) ^ 4 / 10)
            (Set.Icc (s / 7) (s / 5)) := six_R_cont_c (hqcont.const_mul 2)
        have hden : ContinuousOn (fun c : ℝ => a * b * c * (s - c))
            (Set.Icc (s / 7) (s / 5)) := by fun_prop
        exact hRcont.div hden (by
          intro c hc
          have hc0 : 0 < c := by linarith [hc.1, hs]
          have hcs : 0 < s - c := by linarith [hc.2, hs]
          exact (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hcs).ne')
      have hCBcont : ContinuousOn CB (Set.Icc (s / 5) (min b (s / 3))) := by
        have hqcont : ContinuousOn q (Set.Icc (s / 5) (min b (s / 3))) := by
          have h := six_qc_cont_c (s := s) (L := s / 5) (U := min b (s / 3)) (by
            intro c hc
            have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
            have hcs : 0 < s - c := by linarith [hc.2, hmin3, hs]
            exact hcs.ne')
          convert h using 1
          funext c; simp only [q]; rw [← mul_div_assoc]
        have hzlcont : ContinuousOn zl (Set.Icc (s / 5) (min b (s / 3))) := by
          apply ContinuousOn.div
          · exact (hqcont.const_mul 4).sub continuousOn_const
          · exact (hqcont.add continuousOn_const).const_mul 2
          · intro c hc
            have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
            have hq0 : 1 / 4 ≤ q c := by
              have hc0 : s / 5 ≤ c := hc.1
              have hden : 0 < s - c := by linarith [hc.2, hmin3, hs]
              have hqeq : q c = 3 * c / (s - c) - 1 / 2 := by
                simp only [q]; rw [← mul_div_assoc]
              rw [hqeq]
              have hle : (3 / 4 : ℝ) ≤ 3 * c / (s - c) := by
                rw [le_div_iff₀ hden]; linarith
              linarith
            have : 0 < 2 * (q c + 2) := by linarith
            positivity
        have hpoly : ContinuousOn (fun c : ℝ => 2 * zl c + (347 / 420) * zl c ^ 3)
            (Set.Icc (s / 5) (min b (s / 3))) := by
          have h1 := hzlcont.const_mul 2
          have h3 := (hzlcont.pow 3).const_mul (347 / 420)
          convert h1.add h3 using 1
        have hnum : ContinuousOn (fun c : ℝ =>
            (21087 * (1 / 2 : ℝ) ^ 10 / 112000 - 348203 * (1 / 2 : ℝ) ^ 9 / 604800
              + 657887 * (1 / 2 : ℝ) ^ 8 / 537600 - 2617 * (1 / 2 : ℝ) ^ 7 / 2100
              + 7751 * (1 / 2 : ℝ) ^ 6 / 5760 - 683 * (1 / 2 : ℝ) ^ 5 / 600
              + 9 * (1 / 2 : ℝ) ^ 4 / 10)
            + 6 * ((1 / 2 : ℝ) ^ 3 / 2 - 7 * (1 / 2 : ℝ) ^ 4 / 16
                + 5 * (1 / 2 : ℝ) ^ 5 / 8 - 97 * (1 / 2 : ℝ) ^ 6 / 160
                + 781 * (1 / 2 : ℝ) ^ 7 / 1120) *
              (2 * zl c + (347 / 420) * zl c ^ 3))
            (Set.Icc (s / 5) (min b (s / 3))) := by
          exact continuousOn_const.add (continuousOn_const.mul hpoly)
        have hden : ContinuousOn (fun c : ℝ => a * b * c * (s - c))
            (Set.Icc (s / 5) (min b (s / 3))) := by fun_prop
        exact hnum.div hden (by
          intro c hc
          have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
          have hc0 : 0 < c := by linarith [hc.1, hs]
          have hcs : 0 < s - c := by linarith [hc.2, hmin3, hs]
          exact (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hcs).ne')
      have hmin5 : s / 7 < min b (s / 3) := hLU
      by_cases hcase : min b (s / 3) ≤ s / 5
      · -- only CA piece
        have hLU5 : s / 7 ≤ s / 5 := by linarith [hs]
        have hLU2 : s / 7 ≤ min b (s / 3) := le_of_lt hLU
        have hcont : ContinuousOn CA (Set.Icc (s / 7) (min b (s / 3))) := by
          have hmono : Set.Icc (s / 7) (min b (s / 3)) ⊆ Set.Icc (s / 7) (s / 5) := by
            intro c hc
            exact ⟨hc.1, le_trans hc.2 hcase⟩
          exact hCAcont.mono hmono
        have hint := six_integrable_Ioo hLU2 hcont
        refine integrable_congr_ae_finset ∅ hint (by
          intro c hc
          simp only [Finset.notMem_empty, not_false_eq_true, true_implies]
          by_cases h1 : s / 7 < c ∧ c < min b (s / 3)
          · have hcondc := (hcond_s c).mpr h1
            have hQ0eq : 1 - a - b - c = s - c := by rw [hsdef]
            have hcq : c / (1 - a - b - c) ≤ 1 / 4 := by
              rw [hQ0eq]
              have hden : 0 < s - c := by
                have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
                linarith [h1.2, hmin3, hs]
              rw [div_le_iff₀ hden]
              have : c < min b (s / 3) := h1.2
              have hle5 : c < s / 5 := lt_of_lt_of_le this hcase
              linarith
            simp only [if_pos h1, if_pos hcondc, if_pos hcq]
            rw [hQ0eq]
            simp only [CA, q]
            exact (six_one_div_mul_c (a * b * c * (s - c)) _).symm
          · have hcondnc : ¬ (0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
                a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c) := by
              intro hh
              exact h1 ((hcond_s c).mp hh)
            simp only [if_neg h1, if_neg hcondnc])
      · have hUgts : s / 5 < min b (s / 3) := lt_of_not_ge hcase
        have hLU5 : s / 7 ≤ s / 5 := by linarith [hs]
        have hL52 : s / 5 ≤ min b (s / 3) := le_of_lt hUgts
        have hLU2 : s / 7 ≤ min b (s / 3) := le_of_lt hLU
        have hAcont : ContinuousOn CA (Set.Icc (s / 7) (s / 5)) := hCAcont
        have hBcont : ContinuousOn CB (Set.Icc (s / 5) (min b (s / 3))) := hCBcont
        have hintA := six_integrable_Ioo hLU5 hAcont
        have hintB := six_integrable_Ioo hL52 hBcont
        have hintAB : MeasureTheory.Integrable
            (fun c : ℝ => (if s / 7 < c ∧ c < s / 5 then CA c else 0)
              + (if s / 5 < c ∧ c < min b (s / 3) then CB c else 0)) MeasureTheory.volume :=
          hintA.add hintB
        refine integrable_congr_ae_finset {s / 5} hintAB (by
          intro c hc
          have hcne : c ≠ s / 5 := by simpa using hc
          by_cases hcondc : 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
              a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < c
          · have h1 := (hcond_s c).mp hcondc
            have hQ0eq : 1 - a - b - c = s - c := by rw [hsdef]
            have hqeq : q c = 3 * (c / (1 - a - b - c)) - 1 / 2 := by
              simp only [q, hQ0eq]
            have hQne : a * b * c * (s - c) ≠ 0 := by
              have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
              have hc0 : 0 < c := by linarith [h1.1, hs]
              have hcs : 0 < s - c := by linarith [h1.2, hmin3, hs]
              exact (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hcs).ne'
            by_cases hc5 : c < s / 5
            · have hcq : c / (1 - a - b - c) ≤ 1 / 4 := by
                rw [hQ0eq]
                have hden : 0 < s - c := by
                  have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
                  linarith [h1.2, hmin3, hs]
                rw [div_le_iff₀ hden]; linarith
              have hnot2 : ¬ (s / 5 < c ∧ c < min b (s / 3)) := by
                intro hh; linarith [hh.1, hc5]
              have h1true : s / 7 < c ∧ c < s / 5 := ⟨h1.1, hc5⟩
              simp only [if_pos h1true, if_neg hnot2, if_pos hcondc, if_pos hcq]
              rw [hQ0eq]
              simp only [CA, q, zero_add, add_zero]
              exact (six_one_div_mul_c (a * b * c * (s - c)) _).symm
            · have hc5' : s / 5 < c := lt_of_le_of_ne (not_lt.mp hc5) (by exact fun h => hcne (by rw [h]))
              -- Wait not_lt hc5 : c ≥ s/5; hc : c ≠ s/5
              have hcq : ¬ c / (1 - a - b - c) ≤ 1 / 4 := by
                rw [hQ0eq]
                have hden : 0 < s - c := by
                  have hmin3 : min b (s / 3) ≤ s / 3 := min_le_right _ _
                  linarith [h1.2, hmin3, hs]
                have hgt : (1 / 4 : ℝ) < c / (s - c) := by
                  rw [lt_div_iff₀ hden]; linarith
                linarith
              have hnot1 : ¬ (s / 7 < c ∧ c < s / 5) := by
                intro hh; linarith [hh.2, hc5']
              have h2true : s / 5 < c ∧ c < min b (s / 3) := ⟨hc5', h1.2⟩
              simp only [if_neg hnot1, if_pos h2true, if_pos hcondc, if_neg hcq]
              rw [hQ0eq]
              simp only [CB, zl, q, zero_add, add_zero]
              exact (six_one_div_mul_c (a * b * c * (s - c)) _).symm
          · have h1false : ¬ (s / 7 < c ∧ c < s / 5) := by
              intro hh
              apply hcondc
              exact (hcond_s c).mpr ⟨by linarith [hh.1, hs], lt_of_lt_of_le hh.2 (le_of_lt hUgts)⟩
            have h2false : ¬ (s / 5 < c ∧ c < min b (s / 3)) := by
              intro hh
              apply hcondc
              exact (hcond_s c).mpr ⟨by linarith [hh.1, hs], hh.2⟩
            simp only [if_neg h1false, if_neg h2false, if_neg hcondc]
            simp)
    · have hzero : (fun c : ℝ =>
          let Q0 : ℝ := 1 - a - b - c
          let q : ℝ := 3 * (c / Q0) - 1 / 2
          let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
          if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
              (1 - a - b - c) / 6 < c then
            1 / (a * b * c * Q0) *
              (if c / Q0 ≤ 1 / 4 then
                (21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800
                  + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100
                  + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600
                  + 9 * (2 * q) ^ 4 / 10)
               else
                (21087 * (1 / 2 : ℝ) ^ 10 / 112000 - 348203 * (1 / 2 : ℝ) ^ 9 / 604800
                  + 657887 * (1 / 2 : ℝ) ^ 8 / 537600 - 2617 * (1 / 2 : ℝ) ^ 7 / 2100
                  + 7751 * (1 / 2 : ℝ) ^ 6 / 5760 - 683 * (1 / 2 : ℝ) ^ 5 / 600
                  + 9 * (1 / 2 : ℝ) ^ 4 / 10)
                + 6 * ((1 / 2 : ℝ) ^ 3 / 2 - 7 * (1 / 2 : ℝ) ^ 4 / 16
                    + 5 * (1 / 2 : ℝ) ^ 5 / 8 - 97 * (1 / 2 : ℝ) ^ 6 / 160
                    + 781 * (1 / 2 : ℝ) ^ 7 / 1120) *
                  (2 * zl + (347 / 420) * zl ^ 3)) else 0) = fun _ => 0 := by
        funext c
        rw [if_neg]
        intro hh
        have hc := (hcond c).mp hh
        have hc' : s / 7 < c ∧ c < min b (s / 3) := by
          simpa only [hsdef] using hc
        exact hLU (lt_of_lt_of_le hc'.1 (le_of_lt hc'.2))
      rw [hzero]
      change MeasureTheory.Integrable (0 : ℝ → ℝ) MeasureTheory.volume
      exact MeasureTheory.integrable_zero (α := ℝ) (ε' := ℝ) MeasureTheory.volume
  · have hzero : (fun c : ℝ =>
        let Q0 : ℝ := 1 - a - b - c
        let q : ℝ := 3 * (c / Q0) - 1 / 2
        let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
        if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
            (1 - a - b - c) / 6 < c then
          1 / (a * b * c * Q0) *
            (if c / Q0 ≤ 1 / 4 then
              (21087 * (2 * q) ^ 10 / 112000 - 348203 * (2 * q) ^ 9 / 604800
                + 657887 * (2 * q) ^ 8 / 537600 - 2617 * (2 * q) ^ 7 / 2100
                + 7751 * (2 * q) ^ 6 / 5760 - 683 * (2 * q) ^ 5 / 600
                + 9 * (2 * q) ^ 4 / 10)
             else
              (21087 * (1 / 2 : ℝ) ^ 10 / 112000 - 348203 * (1 / 2 : ℝ) ^ 9 / 604800
                + 657887 * (1 / 2 : ℝ) ^ 8 / 537600 - 2617 * (1 / 2 : ℝ) ^ 7 / 2100
                + 7751 * (1 / 2 : ℝ) ^ 6 / 5760 - 683 * (1 / 2 : ℝ) ^ 5 / 600
                + 9 * (1 / 2 : ℝ) ^ 4 / 10)
              + 6 * ((1 / 2 : ℝ) ^ 3 / 2 - 7 * (1 / 2 : ℝ) ^ 4 / 16
                  + 5 * (1 / 2 : ℝ) ^ 5 / 8 - 97 * (1 / 2 : ℝ) ^ 6 / 160
                  + 781 * (1 / 2 : ℝ) ^ 7 / 1120) *
                (2 * zl + (347 / 420) * zl ^ 3)) else 0) = fun _ => 0 := by
      funext c
      rw [if_neg]
      rintro ⟨hc0, hcb, hba', ha2', ha3', habc, hc6⟩
      exact hbase ⟨by linarith [hc0, hcb], hba', ha2', ha3'⟩
    rw [hzero]
    change MeasureTheory.Integrable (0 : ℝ → ℝ) MeasureTheory.volume
    exact MeasureTheory.integrable_zero (α := ℝ) (ε' := ℝ) MeasureTheory.volume



private lemma integrable_congr_ae_finset_ba {f g : ℝ → ℝ} (s : Finset ℝ)
    (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    (h : ∀ x, x ∉ (s : Set ℝ) → f x = g x) :
    MeasureTheory.Integrable g MeasureTheory.volume := by
  have hnull : MeasureTheory.volume (s : Set ℝ) = 0 := s.countable_toSet.measure_zero _
  have hmem : ∀ᵐ x ∂MeasureTheory.volume, x ∉ (s : Set ℝ) := by
    rw [MeasureTheory.ae_iff]; simpa using hnull
  exact hf.congr (by filter_upwards [hmem] with x hx; exact (h x hx))

private lemma six_qb_cont_ba {a L U : ℝ} (h : ∀ b ∈ Set.Icc L U, 1 - a - 2 * b ≠ 0) :
    ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) := by
  have hnum : ContinuousOn (fun b : ℝ => 3 * b) (Set.Icc L U) := by fun_prop
  have hden : ContinuousOn (fun b : ℝ => 1 - a - 2 * b) (Set.Icc L U) := by fun_prop
  exact (hnum.div hden h).sub continuousOn_const

private lemma six_JA_cont_ba {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => 44093 * f x ^ 4 / 40000 - 4079 * f x ^ 3 / 30000
      + 87 * f x ^ 2 / 10000 + f x / 5000) t := by
  have h4 := ((hf.pow 4).const_mul (44093 : ℝ)).div_const 40000
  have h3 := ((hf.pow 3).const_mul (4079 : ℝ)).div_const 30000
  have h2 := ((hf.pow 2).const_mul (87 : ℝ)).div_const 10000
  have h1 := hf.div_const 5000
  have h := ((h4.sub h3).add h2).add h1
  convert h using 1

private lemma six_JB_cont_ba {f : ℝ → ℝ} {t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun x : ℝ => -1913 * f x ^ 5 / 25000 + 13019 * f x ^ 4 / 40000
      - 1126 * f x ^ 3 / 1875 + 6583 * f x ^ 2 / 10000 - 1867 * f x / 10000
      + 633337 / 38400000) t := by
  have h5 := ((hf.pow 5).const_mul (1913 : ℝ)).div_const 25000
  have h4 := ((hf.pow 4).const_mul (13019 : ℝ)).div_const 40000
  have h3 := ((hf.pow 3).const_mul (1126 : ℝ)).div_const 1875
  have h2 := ((hf.pow 2).const_mul (6583 : ℝ)).div_const 10000
  have h1 := (hf.const_mul (1867 : ℝ)).div_const 10000
  have h0 : ContinuousOn (fun _ : ℝ => (633337 / 38400000 : ℝ)) t := continuousOn_const
  have h := ((((h5.neg.add h4).sub h3).add h2).sub h1).add h0
  convert h using 1
  funext x
  simp only [Pi.add_apply, zero_add, add_zero, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
  ring

private lemma six_b_fA_cont_ba {a L U : ℝ} (ha : 0 < a)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
      - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
      + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
      + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000) / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) :=
    six_qb_cont_ba (fun b hb => (hpos b hb).2.1.ne')
  have hcont := six_JA_cont_ba hqcont
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  have hdiv := hcont.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2.2).ne')
  convert hdiv using 1

private lemma six_b_fB_cont_ba {a L U : ℝ} (ha : 0 < a)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
      + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
      - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
      + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
      - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
      + 633337 / 38400000) / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hqcont : ContinuousOn (fun b : ℝ => 3 * b / (1 - a - 2 * b) - 1 / 2) (Set.Icc L U) :=
    six_qb_cont_ba (fun b hb => (hpos b hb).2.1.ne')
  have hcont := six_JB_cont_ba hqcont
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  have hdiv := hcont.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2.2).ne')
  convert hdiv using 1

private lemma six_b_fC_cont_ba {a L U JB1 : ℝ} (ha : 0 < a) (hJB1 : 0 < JB1)
    (hpos : ∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - b) :
    ContinuousOn (fun b : ℝ => JB1 / (a * b * (1 - a - b))) (Set.Icc L U) := by
  have hden : ContinuousOn (fun b : ℝ => a * b * (1 - a - b)) (Set.Icc L U) := by fun_prop
  exact continuousOn_const.div hden (fun b hb => by
    have hp := hpos b hb
    exact (mul_pos (mul_pos ha hp.1) hp.2).ne')

private lemma one_div_mul_c2 (D X : ℝ) : 1 / D * X = X / D := by
  rw [div_eq_mul_inv (1 : ℝ) D, one_mul, div_eq_mul_inv X D, mul_comm]

set_option maxHeartbeats 2000000 in
private lemma six_Bbound_integrable (a : ℝ) :
    MeasureTheory.Integrable (fun b : ℝ =>
      if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
        1 / (a * b * (1 - a - b)) *
          (if b ≤ (1 - a) / 6 then
            (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
              - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
              + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
              + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
           else if b ≤ (1 - a) / 4 then
            (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
              + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
              - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
              + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
              - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
              + 633337 / 38400000)
           else 5242169 / 38400000) else 0) MeasureTheory.volume := by
  by_cases hbase : 1 / 9 < a ∧ a < 1 / 3
  · obtain ⟨ha19, ha13⟩ := hbase
    have ha0 : 0 < a := by linarith
    have ha12 : a < 1 / 2 := by linarith
    have h3a : 3 * a < 1 := by linarith
    let Lb : ℝ := (1 - a) / 8
    let T1 : ℝ := (1 - a) / 6
    let T2 : ℝ := (1 - a) / 4
    let FA : ℝ → ℝ := fun b => (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
        - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
        + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
        + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000) / (a * b * (1 - a - b))
    let FB : ℝ → ℝ := fun b => (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
        + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
        - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
        + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
        - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
        + 633337 / 38400000) / (a * b * (1 - a - b))
    let FC : ℝ → ℝ := fun b => (5242169 / 38400000) / (a * b * (1 - a - b))
    have hFAcont_I : ∀ {L U : ℝ}, L ≤ U →
        (∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) →
        ContinuousOn FA (Set.Icc L U) := by
      intro L U hLU hpos
      exact six_b_fA_cont_ba ha0 hpos
    have hFBcont_I : ∀ {L U : ℝ}, L ≤ U →
        (∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - 2 * b ∧ 0 < 1 - a - b) →
        ContinuousOn FB (Set.Icc L U) := by
      intro L U hLU hpos
      exact six_b_fB_cont_ba ha0 hpos
    have hFCcont_I : ∀ {L U : ℝ}, L ≤ U →
        (∀ b ∈ Set.Icc L U, 0 < b ∧ 0 < 1 - a - b) →
        ContinuousOn FC (Set.Icc L U) := by
      intro L U hLU hpos
      exact six_b_fC_cont_ba (JB1 := 5242169 / 38400000) ha0 (by norm_num) hpos
    by_cases ha17 : a ≤ 1 / 7
    · have hLU : Lb ≤ a := by simp only [Pi.add_apply, zero_add, add_zero, Lb]; linarith
      have hcont : ContinuousOn FA (Set.Icc Lb a) := hFAcont_I hLU (by
        intro b hb
        have hL0 : 0 < Lb := by simp only [Pi.add_apply, zero_add, add_zero, Lb]; linarith
        refine ⟨by linarith [hb.1], ?_, ?_⟩
        · have hb2 : b ≤ a := hb.2; linarith
        · have hb2 : b ≤ a := hb.2; linarith)
      have hint := six_integrable_Ioo hLU hcont
      refine integrable_congr_ae_finset_ba ∅ hint (by
        intro b hbs
        by_cases h : Lb < b ∧ b < a
        · have hb6 : b ≤ (1 - a) / 6 := by
            simp only [Pi.add_apply, zero_add, add_zero, Lb] at h; linarith [h.2, ha17]
          have hcond : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b := by
            refine ⟨?_, h.2, ha12, h3a, ?_⟩
            · simp only [Pi.add_apply, zero_add, add_zero, Lb] at h
              have hL0 : 0 < (1 - a) / 8 := by linarith
              linarith [h.1]
            · simpa only [Lb] using h.1
          simp only [Pi.add_apply, zero_add, add_zero, if_pos h, if_pos hcond, if_pos hb6, FA]
          exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
        · have hnc : ¬ (0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b) := by
            intro hh; exact h ⟨by simpa only [Lb] using hh.2.2.2.2, hh.2.1⟩
          simp only [Pi.add_apply, zero_add, add_zero, if_neg h, if_neg hnc])
    · by_cases ha15 : a ≤ 1 / 5
      · have hLbT1 : Lb ≤ T1 := by simp only [Lb, T1]; linarith
        have hLbT1_lt : Lb < T1 := by simp only [Lb, T1]; linarith
        have hT1a : T1 ≤ a := by simp only [T1]; linarith
        have haT2 : a ≤ T2 := by simp only [Pi.add_apply, zero_add, add_zero, T2]; linarith
        have hcontA : ContinuousOn FA (Set.Icc Lb T1) := hFAcont_I hLbT1 (by
          intro b hb
          have hL0 : 0 < Lb := by simp only [Pi.add_apply, zero_add, add_zero, Lb]; linarith
          refine ⟨by linarith [hb.1], ?_, ?_⟩
          · have hb2 : b ≤ T1 := hb.2
            simp only [Pi.add_apply, zero_add, add_zero, T1] at hb2; linarith
          · have hb2 : b ≤ T1 := hb.2
            simp only [Pi.add_apply, zero_add, add_zero, T1] at hb2; linarith)
        have hcontB : ContinuousOn FB (Set.Icc T1 a) := hFBcont_I hT1a (by
          intro b hb
          have h10 : 0 < T1 := by simp only [Pi.add_apply, zero_add, add_zero, T1]; linarith
          refine ⟨by linarith [hb.1], ?_, ?_⟩
          · have hb2 : b ≤ a := hb.2
            linarith
          · have hb2 : b ≤ a := hb.2
            linarith)
        have hintA := six_integrable_Ioo hLbT1 hcontA
        have hintB := six_integrable_Ioo hT1a hcontB
        have hintAB := hintA.add hintB
        refine integrable_congr_ae_finset_ba {T1} hintAB (by
          intro b hbT1
          have hbT1ne : b ≠ T1 := by simpa using hbT1
          by_cases h : Lb < b ∧ b < a
          · have hcond : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b := by
              refine ⟨?_, h.2, ha12, h3a, ?_⟩
              · simp only [Lb] at h
                have hL0 : 0 < (1 - a) / 8 := by linarith
                linarith [h.1]
              · simpa only [Lb] using h.1
            by_cases hb1 : b < T1
            · have hb6 : b ≤ (1 - a) / 6 := le_of_lt hb1
              have h1 : Lb < b ∧ b < T1 := ⟨h.1, hb1⟩
              have h2 : ¬ (T1 < b ∧ b < a) := by intro hh; linarith [hh.1, hb1]
              simp only [Pi.add_apply, zero_add, add_zero, if_pos h1, if_neg h2, if_pos hcond, if_pos hb6, FA]
              exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
            · have hb1' : T1 < b := lt_of_le_of_ne (not_lt.mp hb1) (by intro hh; exact hbT1ne hh.symm)
              have hb6 : ¬ b ≤ (1 - a) / 6 := by simp only [Pi.add_apply, zero_add, add_zero, T1] at hb1'; linarith
              have hb4 : b ≤ (1 - a) / 4 := by simp only [Pi.add_apply, zero_add, add_zero, T2] at haT2; linarith [h.2, haT2]
              have h1 : ¬ (Lb < b ∧ b < T1) := by intro hh; linarith [hh.2, hb1']
              have h2 : T1 < b ∧ b < a := ⟨hb1', h.2⟩
              simp only [Pi.add_apply, zero_add, add_zero, if_neg h1, if_pos h2, if_pos hcond, if_neg hb6, if_pos hb4, FB]
              exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
          · have hnc : ¬ (0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b) := by
              intro hh; exact h ⟨by simpa only [Lb] using hh.2.2.2.2, hh.2.1⟩
            have h1 : ¬ (Lb < b ∧ b < T1) := by
              intro hh; exact h ⟨hh.1, lt_of_lt_of_le hh.2 hT1a⟩
            have h2 : ¬ (T1 < b ∧ b < a) := by
              intro hh; exact h ⟨lt_trans hLbT1_lt hh.1, hh.2⟩
            simp only [Pi.add_apply, zero_add, add_zero, if_neg h1, if_neg h2, if_neg hnc])
      · have ha15' : 1 / 5 < a := lt_of_not_ge ha15
        have hLbT1 : Lb ≤ T1 := by simp only [Lb, T1]; linarith
        have hLbT1_lt : Lb < T1 := by simp only [Lb, T1]; linarith
        have hT1T2 : T1 ≤ T2 := by simp only [T1, T2]; linarith
        have hT2a : T2 ≤ a := by simp only [Pi.add_apply, zero_add, add_zero, T2]; linarith
        have hcontA : ContinuousOn FA (Set.Icc Lb T1) := hFAcont_I hLbT1 (by
          intro b hb
          have hL0 : 0 < Lb := by simp only [Pi.add_apply, zero_add, add_zero, Lb]; linarith
          refine ⟨by linarith [hb.1], ?_, ?_⟩
          · have hb2 : b ≤ T1 := hb.2; simp only [Pi.add_apply, zero_add, add_zero, T1] at hb2; linarith
          · have hb2 : b ≤ T1 := hb.2; simp only [Pi.add_apply, zero_add, add_zero, T1] at hb2; linarith)
        have hcontB : ContinuousOn FB (Set.Icc T1 T2) := hFBcont_I hT1T2 (by
          intro b hb
          have h10 : 0 < T1 := by simp only [Pi.add_apply, zero_add, add_zero, T1]; linarith
          refine ⟨by linarith [hb.1], ?_, ?_⟩
          · have hb2 : b ≤ T2 := hb.2; simp only [Pi.add_apply, zero_add, add_zero, T2] at hb2; linarith
          · have hb2 : b ≤ T2 := hb.2; simp only [Pi.add_apply, zero_add, add_zero, T2] at hb2; linarith)
        have hcontC : ContinuousOn FC (Set.Icc T2 a) := hFCcont_I hT2a (by
          intro b hb
          have h20 : 0 < T2 := by simp only [Pi.add_apply, zero_add, add_zero, T2]; linarith
          have hb2 : b ≤ a := hb.2
          exact ⟨by linarith [hb.1], by linarith⟩)
        have hintA := six_integrable_Ioo hLbT1 hcontA
        have hintB := six_integrable_Ioo hT1T2 hcontB
        have hintC := six_integrable_Ioo hT2a hcontC
        have hintABC := hintA.add (hintB.add hintC)
        refine integrable_congr_ae_finset_ba {T1, T2} hintABC (by
          intro b hb12
          have hbT1ne : b ≠ T1 := by
            intro hh; apply hb12; simp [hh]
          have hbT2ne : b ≠ T2 := by
            intro hh; apply hb12; simp [hh]
          by_cases h : Lb < b ∧ b < a
          · have hcond : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b := by
              refine ⟨?_, h.2, ha12, h3a, ?_⟩
              · simp only [Lb] at h
                have hL0 : 0 < (1 - a) / 8 := by linarith
                linarith [h.1]
              · simpa only [Lb] using h.1
            by_cases hb1 : b < T1
            · have hb6 : b ≤ (1 - a) / 6 := le_of_lt hb1
              have h1 : Lb < b ∧ b < T1 := ⟨h.1, hb1⟩
              have h2 : ¬ (T1 < b ∧ b < T2) := by intro hh; linarith [hh.1, hb1]
              have h3 : ¬ (T2 < b ∧ b < a) := by intro hh; linarith [hh.1, hb1, hT1T2]
              simp only [Pi.add_apply, zero_add, add_zero, if_pos h1, if_neg h2, if_neg h3, if_pos hcond, if_pos hb6, FA]
              exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
            · have hb1' : T1 < b := lt_of_le_of_ne (not_lt.mp hb1) (by intro hh; exact hbT1ne hh.symm)
              by_cases hb2 : b < T2
              · have hb6 : ¬ b ≤ (1 - a) / 6 := by simp only [Pi.add_apply, zero_add, add_zero, T1] at hb1'; linarith
                have hb4 : b ≤ (1 - a) / 4 := le_of_lt hb2
                have h1 : ¬ (Lb < b ∧ b < T1) := by intro hh; linarith [hh.2, hb1']
                have h2 : T1 < b ∧ b < T2 := ⟨hb1', hb2⟩
                have h3 : ¬ (T2 < b ∧ b < a) := by intro hh; linarith [hh.1, hb2]
                simp only [Pi.add_apply, zero_add, add_zero, if_neg h1, if_pos h2, if_neg h3, if_pos hcond, if_neg hb6, if_pos hb4, FB]
                exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
              · have hb2' : T2 < b := lt_of_le_of_ne (not_lt.mp hb2) (by intro hh; exact hbT2ne hh.symm)
                have hb6 : ¬ b ≤ (1 - a) / 6 := by simp only [Pi.add_apply, zero_add, add_zero, T1] at hb1'; linarith
                have hb4 : ¬ b ≤ (1 - a) / 4 := by simp only [Pi.add_apply, zero_add, add_zero, T2] at hb2'; linarith
                have h1 : ¬ (Lb < b ∧ b < T1) := by intro hh; linarith [hh.2, hb1']
                have h2 : ¬ (T1 < b ∧ b < T2) := by intro hh; linarith [hh.2, hb2']
                have h3 : T2 < b ∧ b < a := ⟨hb2', h.2⟩
                simp only [Pi.add_apply, zero_add, add_zero, if_neg h1, if_neg h2, if_pos h3, if_pos hcond, if_neg hb6, if_neg hb4]
                exact (one_div_mul_c2 (a * b * (1 - a - b)) _).symm
          · have hnc : ¬ (0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b) := by
              intro hh; exact h ⟨by simpa only [Lb] using hh.2.2.2.2, hh.2.1⟩
            have h1 : ¬ (Lb < b ∧ b < T1) := by
              intro hh; exact h ⟨hh.1, lt_of_lt_of_le hh.2 (le_trans hT1T2 hT2a)⟩
            have h2 : ¬ (T1 < b ∧ b < T2) := by
              intro hh; exact h ⟨lt_trans hLbT1_lt hh.1, lt_of_lt_of_le hh.2 hT2a⟩
            have h3 : ¬ (T2 < b ∧ b < a) := by
              intro hh; exact h ⟨lt_of_lt_of_le hLbT1_lt (le_trans hT1T2 (le_of_lt hh.1)), hh.2⟩
            simp only [Pi.add_apply, zero_add, add_zero, if_neg h1, if_neg h2, if_neg h3, if_neg hnc])
  · have hzero : (fun b : ℝ =>
        if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
          1 / (a * b * (1 - a - b)) *
            (if b ≤ (1 - a) / 6 then
              (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
                - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
                + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
                + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
             else if b ≤ (1 - a) / 4 then
              (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
                + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
                - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
                + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
                - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
                + 633337 / 38400000)
             else 5242169 / 38400000) else 0) = fun _ => 0 := by
      funext b
      rw [if_neg]
      rintro ⟨hb0, hba, ha2, ha3, hb8⟩
      apply hbase
      constructor
      · by_contra hle
        push_neg at hle
        linarith
      · by_contra hle
        push_neg at hle
        linarith
    rw [hzero]
    change MeasureTheory.Integrable (0 : ℝ → ℝ) MeasureTheory.volume
    exact MeasureTheory.integrable_zero (α := ℝ) (ε' := ℝ) MeasureTheory.volume


set_option maxHeartbeats 2000000 in
private lemma six_Abound_integrable :
    MeasureTheory.Integrable (fun a : ℝ =>
      if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then
        (53749367 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 9 / 300000000
          - 492257513 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 8 / 800000000
          + 90008057 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 7 / 100000000
          - 29497813 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 6 / 37500000
          + 48557369 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 5 / 100000000
          - 6596259 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 4 / 100000000
          + 118481 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 3 / 25000000
          + 4293 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 2 / 25000000) / (a * (1 - a))
      else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then
        (-6995841 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 10 / 625000000
          + 134001389 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 9 / 1500000000
          - 1334611271 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 8 / 4000000000
          + 2748550841 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 7 / 3500000000
          - 234637717 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 6 / 187500000
          + 222651561323 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 5 / 160000000000
          - 142220687707 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 4 / 128000000000
          + 60470625041 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 3 / 96000000000
          - 190067459 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 2 / 1000000000
          + 906305247 * ((9 * a - 1) / (2 * (1 - 3 * a))) / 32000000000
          - 5657782702849 / 3440640000000000) / (a * (1 - a))
      else if 1 / 5 ≤ a ∧ a < 1 / 3 then
        ((29099603083093 / 1146880000000000)
          + (5242169 / 38400000) * Real.log
              ((1 + (5 * a - 1) / (a + 1)) / (1 - (5 * a - 1) / (a + 1)))) / (a * (1 - a))
      else 0) MeasureTheory.volume := by
  let KA : ℝ → ℝ := fun q => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
    + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
    + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
    + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000
  let KB : ℝ → ℝ := fun q => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
    - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
    - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
    - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
    - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
    - 5657782702849 / 3440640000000000
  let qa : ℝ → ℝ := fun a => (9 * a - 1) / (2 * (1 - 3 * a))
  let t : ℝ → ℝ := fun a => (5 * a - 1) / (a + 1)
  let KB1 : ℝ := 29099603083093 / 1146880000000000
  let JB1 : ℝ := 5242169 / 38400000
  let FA : ℝ → ℝ := fun a => KA (qa a) / (a * (1 - a))
  let FB : ℝ → ℝ := fun a => KB (qa a) / (a * (1 - a))
  let FC : ℝ → ℝ := fun a => (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
  change MeasureTheory.Integrable (fun a : ℝ =>
    if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then FA a
    else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then FB a
    else if 1 / 5 ≤ a ∧ a < 1 / 3 then FC a
    else 0) MeasureTheory.volume
  have hKAcont : Continuous KA := by
    simp only [KA]; fun_prop
  have hKBcont : Continuous KB := by
    simp only [KB]; fun_prop
  have hFAcont : ContinuousOn FA (Set.Icc (1 / 9) (1 / 7)) := by
    have hqacont : ContinuousOn (fun a : ℝ => (9 * a - 1) / (2 * (1 - 3 * a)))
        (Set.Icc (1 / 9) (1 / 7)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < 2 * (1 - 3 * a) := by linarith [ha.2]
        positivity
    have hq' : ContinuousOn qa (Set.Icc (1 / 9) (1 / 7)) := by
      simpa only [qa] using hqacont
    have hnum : ContinuousOn (fun a : ℝ => KA (qa a)) (Set.Icc (1 / 9) (1 / 7)) :=
      hKAcont.comp_continuousOn hq'
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 9) (1 / 7)) := by fun_prop
    exact hnum.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hFBcont : ContinuousOn FB (Set.Icc (1 / 7) (1 / 5)) := by
    have hqacont : ContinuousOn (fun a : ℝ => (9 * a - 1) / (2 * (1 - 3 * a)))
        (Set.Icc (1 / 7) (1 / 5)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < 2 * (1 - 3 * a) := by linarith [ha.2]
        positivity
    have hq' : ContinuousOn qa (Set.Icc (1 / 7) (1 / 5)) := by
      simpa only [qa] using hqacont
    have hnum : ContinuousOn (fun a : ℝ => KB (qa a)) (Set.Icc (1 / 7) (1 / 5)) :=
      hKBcont.comp_continuousOn hq'
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 7) (1 / 5)) := by fun_prop
    exact hnum.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hFCcont : ContinuousOn FC (Set.Icc (1 / 5) (1 / 3)) := by
    have htcont : ContinuousOn t (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro a ha
        have : 0 < a + 1 := by linarith [ha.1]
        positivity
    have ht_bounds : ∀ a ∈ Set.Icc (1 / 5) (1 / 3), 0 ≤ t a ∧ t a ≤ 1 / 2 := by
      intro a ha
      have hap : 0 < a + 1 := by linarith [ha.1]
      constructor
      · simp only [t]
        apply div_nonneg <;> linarith [ha.1]
      · simp only [t]
        rw [div_le_iff₀ hap]
        linarith [ha.2]
    have hratio_cont : ContinuousOn (fun a : ℝ => (1 + t a) / (1 - t a))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.div
      · exact continuousOn_const.add htcont
      · exact continuousOn_const.sub htcont
      · intro a ha
        have hb := ht_bounds a ha
        have : 0 < 1 - t a := by linarith [hb.2]
        linarith
    have hlog_cont : ContinuousOn (fun a : ℝ => Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) := by
      apply ContinuousOn.log hratio_cont
      intro a ha
      have hb := ht_bounds a ha
      have h1 : 0 < 1 - t a := by linarith [hb.2]
      have h2 : 0 < 1 + t a := by linarith [hb.1]
      exact (div_pos h2 h1).ne'
    have hnumcont : ContinuousOn (fun a : ℝ => KB1 + JB1 * Real.log ((1 + t a) / (1 - t a)))
        (Set.Icc (1 / 5) (1 / 3)) :=
      continuousOn_const.add (hlog_cont.const_mul JB1)
    have hden : ContinuousOn (fun a : ℝ => a * (1 - a)) (Set.Icc (1 / 5) (1 / 3)) := by fun_prop
    exact hnumcont.div hden (by
      intro a ha
      have : 0 < a * (1 - a) := by
        have : 0 < a := by linarith [ha.1]
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      exact this.ne')
  have hintA := six_integrable_Ioo (by norm_num : (1 / 9 : ℝ) ≤ 1 / 7) hFAcont
  have hintB := six_integrable_Ioo (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5) hFBcont
  have hintC := six_integrable_Ioo (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3) hFCcont
  have hintSum : MeasureTheory.Integrable
      (fun a : ℝ => (if 1 / 9 < a ∧ a < 1 / 7 then FA a else 0)
        + (if 1 / 7 < a ∧ a < 1 / 5 then FB a else 0)
        + (if 1 / 5 < a ∧ a < 1 / 3 then FC a else 0)) MeasureTheory.volume :=
    (hintA.add hintB).add hintC
  refine integrable_congr_ae_finset_ba {1 / 7, 1 / 5} hintSum (by
    intro a haexc
    have ha17 : a ≠ 1 / 7 := by intro h; apply haexc; simp [h]
    have ha15 : a ≠ 1 / 5 := by intro h; apply haexc; simp [h]
    by_cases h1 : a < 1 / 9
    · have hc1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by intro hh; linarith [h1, hh.1]
      have hc2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by intro hh; linarith [h1, hh.1]
      have hc3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by intro hh; linarith [h1, hh.1]
      have hi1 : ¬ (1 / 9 < a ∧ a < 1 / 7) := by intro hh; linarith [h1, hh.1]
      have hi2 : ¬ (1 / 7 < a ∧ a < 1 / 5) := by intro hh; linarith [h1, hh.1]
      have hi3 : ¬ (1 / 5 < a ∧ a < 1 / 3) := by intro hh; linarith [h1, hh.1]
      simp only [Pi.add_apply, zero_add, add_zero, if_neg hc1, if_neg hc2, if_neg hc3,
        if_neg hi1, if_neg hi2, if_neg hi3]
    · have ha9 : 1 / 9 ≤ a := le_of_not_gt h1
      by_cases heq9 : a = 1 / 9
      · subst heq9
        have hc1 : 1 / 9 ≤ (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) ≤ 1 / 7 := by norm_num
        have hc2 : ¬ (1 / 7 ≤ (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) ≤ 1 / 5) := by norm_num
        have hc3 : ¬ (1 / 5 ≤ (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) < 1 / 3) := by norm_num
        have hi1 : ¬ (1 / 9 < (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) < 1 / 7) := by norm_num
        have hi2 : ¬ (1 / 7 < (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) < 1 / 5) := by norm_num
        have hi3 : ¬ (1 / 5 < (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) < 1 / 3) := by norm_num
        have hFA0 : FA (1 / 9) = 0 := by
          simp only [FA, qa]
          have hq0 : (9 * (1 / 9 : ℝ) - 1) / (2 * (1 - 3 * (1 / 9))) = 0 := by norm_num
          rw [hq0]
          have hKA0 : KA 0 = 0 := by
            simp only [KA]; norm_num
          rw [hKA0]; simp
        simp only [Pi.add_apply, zero_add, add_zero, if_pos hc1, if_neg hc2, if_neg hc3,
          if_neg hi1, if_neg hi2, if_neg hi3, hFA0]
      · have ha9' : 1 / 9 < a := lt_of_le_of_ne ha9 (Ne.symm heq9)
        by_cases h17 : a < 1 / 7
        · have hc1 : 1 / 9 ≤ a ∧ a ≤ 1 / 7 := ⟨ha9, le_of_lt h17⟩
          have hc2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by intro hh; linarith [h17, hh.1]
          have hc3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by intro hh; linarith [h17, hh.1]
          have hi1 : 1 / 9 < a ∧ a < 1 / 7 := ⟨ha9', h17⟩
          have hi2 : ¬ (1 / 7 < a ∧ a < 1 / 5) := by intro hh; linarith [h17, hh.1]
          have hi3 : ¬ (1 / 5 < a ∧ a < 1 / 3) := by intro hh; linarith [h17, hh.1]
          simp only [Pi.add_apply, zero_add, add_zero, if_pos hc1, if_neg hc2, if_neg hc3,
            if_pos hi1, if_neg hi2, if_neg hi3]
        · have ha7le : 1 / 7 ≤ a := le_of_not_gt h17
          by_cases heq7 : a = 1 / 7
          · exact absurd heq7 ha17
          · have ha7' : 1 / 7 < a := lt_of_le_of_ne ha7le (Ne.symm heq7)
            by_cases h15 : a < 1 / 5
            · have hc1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by intro hh; linarith [ha7', hh.2]
              have hc2 : 1 / 7 ≤ a ∧ a ≤ 1 / 5 := ⟨ha7le, le_of_lt h15⟩
              have hc3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by intro hh; linarith [h15, hh.1]
              have hi1 : ¬ (1 / 9 < a ∧ a < 1 / 7) := by intro hh; linarith [ha7', hh.2]
              have hi2 : 1 / 7 < a ∧ a < 1 / 5 := ⟨ha7', h15⟩
              have hi3 : ¬ (1 / 5 < a ∧ a < 1 / 3) := by intro hh; linarith [h15, hh.1]
              simp only [Pi.add_apply, zero_add, add_zero, if_neg hc1, if_pos hc2, if_neg hc3,
                if_neg hi1, if_pos hi2, if_neg hi3]
            · have ha5le : 1 / 5 ≤ a := le_of_not_gt h15
              by_cases heq5 : a = 1 / 5
              · exact absurd heq5 ha15
              · have ha5' : 1 / 5 < a := lt_of_le_of_ne ha5le (Ne.symm heq5)
                by_cases h13 : a < 1 / 3
                · have hc1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by intro hh; linarith [ha5', hh.2]
                  have hc2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by intro hh; linarith [ha5', hh.2]
                  have hc3 : 1 / 5 ≤ a ∧ a < 1 / 3 := ⟨ha5le, h13⟩
                  have hi1 : ¬ (1 / 9 < a ∧ a < 1 / 7) := by intro hh; linarith [ha5', hh.2]
                  have hi2 : ¬ (1 / 7 < a ∧ a < 1 / 5) := by intro hh; linarith [ha5', hh.2]
                  have hi3 : 1 / 5 < a ∧ a < 1 / 3 := ⟨ha5', h13⟩
                  simp only [Pi.add_apply, zero_add, add_zero, if_neg hc1, if_neg hc2, if_pos hc3,
                    if_neg hi1, if_neg hi2, if_pos hi3]
                · have ha3le : 1 / 3 ≤ a := le_of_not_gt h13
                  have hc1 : ¬ (1 / 9 ≤ a ∧ a ≤ 1 / 7) := by intro hh; linarith [ha3le, hh.2]
                  have hc2 : ¬ (1 / 7 ≤ a ∧ a ≤ 1 / 5) := by intro hh; linarith [ha3le, hh.2]
                  have hc3 : ¬ (1 / 5 ≤ a ∧ a < 1 / 3) := by intro hh; linarith [ha3le, hh.2]
                  have hi1 : ¬ (1 / 9 < a ∧ a < 1 / 7) := by intro hh; linarith [ha3le, hh.2]
                  have hi2 : ¬ (1 / 7 < a ∧ a < 1 / 5) := by intro hh; linarith [ha3le, hh.2]
                  have hi3 : ¬ (1 / 5 < a ∧ a < 1 / 3) := by intro hh; linarith [ha3le, hh.2]
                  simp only [Pi.add_apply, zero_add, add_zero, if_neg hc1, if_neg hc2, if_neg hc3,
                    if_neg hi1, if_neg hi2, if_neg hi3])



private lemma six_h_integral_Ioo_indicator (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a < x ∧ x < b then f x else 0) = ∫ x in a..b, f x := by
  have hfun : (fun x : ℝ => if a < x ∧ x < b then f x else 0) = (Set.Ioo a b).indicator f := by
    ext x
    by_cases h : a < x ∧ x < b <;> simp [Set.indicator, Set.mem_Ioo, h]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma six_h_integral_inv_sq_Ioo {L U : ℝ} (hL : 0 < L) (hLU : L < U) :
    (∫ e : ℝ, if L < e ∧ e < U then (e ^ 2)⁻¹ else 0) = L⁻¹ - U⁻¹ := by
  rw [six_h_integral_Ioo_indicator L U (fun e : ℝ => (e ^ 2)⁻¹) hLU.le]
  have hderiv : ∀ x ∈ Set.uIcc L U, HasDerivAt (fun y : ℝ => -(y)⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hLU.le] at hx
    have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
    have h := (hasDerivAt_id x).inv hx0
    convert h.neg using 1
    · ext y; simp
    · simp [id_eq]; field_simp
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume L U := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hLU.le]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    nlinarith [hx.1, hL]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  ring

/-- The innermost t7 integral of the cardinality-six model integrand in closed form. -/
private lemma six_h_inner_t7_eq (t1 t2 t3 t4 t5 t6 : ℝ) :
    (∫ t7 : ℝ, if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0)
    = if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
        3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
        (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
          (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0 := by
  by_cases hbase : 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1
  · obtain ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩ := hbase
    have h50 : 0 < t5 := by linarith
    have h40 : 0 < t4 := by linarith
    have h30 : 0 < t3 := by linarith
    have h20 : 0 < t2 := by linarith
    have h10 : 0 < t1 := by linarith
    set L : ℝ := (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 with hLdef
    have hLpos : 0 < L := by
      rw [hLdef]
      linarith
    have hcond : ∀ e : ℝ, (0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e) ↔ (L < e ∧ e < t6) := by
      intro e
      constructor
      · rintro ⟨_, he6, _, _, _, _, _, _, _, _, _, hsum⟩
        refine ⟨?_, he6⟩
        rw [hLdef]
        linarith
      · rintro ⟨hLe, he6⟩
        refine ⟨by linarith, he6, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, ?_⟩
        have h3L : 3 * L = 1 - t1 - t2 - t3 - t4 - t5 - t6 := by rw [hLdef]; ring
        linarith
    have hfun : (fun e : ℝ => if 0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧
        t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
        t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e then
          (t1 * t2 * t3 * t4 * t5 * t6 * e ^ 2)⁻¹ else 0)
        = fun e : ℝ => if L < e ∧ e < t6 then
            (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ * (e ^ 2)⁻¹ else 0 := by
      funext e
      by_cases he : L < e ∧ e < t6
      · rw [if_pos ((hcond e).mpr he), if_pos he]
        rw [← mul_inv]
      · rw [if_neg (fun h => he ((hcond e).mp h)), if_neg he]
    rw [hfun]
    have hfactor : (∫ e : ℝ, if L < e ∧ e < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ * (e ^ 2)⁻¹ else 0)
        = (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (∫ e : ℝ, if L < e ∧ e < t6 then (e ^ 2)⁻¹ else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with e
      by_cases he : L < e ∧ e < t6 <;> simp [he]
    rw [hfactor]
    by_cases hL6 : L < t6
    · rw [six_h_integral_inv_sq_Ioo hLpos hL6,
        if_pos ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, hL6⟩]
    · have hzero : (fun e : ℝ => if L < e ∧ e < t6 then (e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
        funext e
        rw [if_neg (fun h => hL6 (lt_trans h.1 h.2))]
      rw [hzero, MeasureTheory.integral_zero, mul_zero, if_neg (fun h => hL6 h.2.2.2.2.2.2.2.2.2.2)]
  · have hzero : (fun e : ℝ => if 0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧
        t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
        t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e then
          (t1 * t2 * t3 * t4 * t5 * t6 * e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
      funext e
      rw [if_neg]
      intro h
      obtain ⟨he0, he6, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, _⟩ := h
      exact hbase ⟨by linarith, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    obtain ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, _⟩ := h
    exact hbase ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩

open Classical in
/-- LEAF: the seven-variable model integral of the cardinality-six chains stays below the rational
share of the available tail constant that the assembly reserves for the base rank. -/


private lemma six_J_nonneg {P e : ℝ} (hP : 0 < P) (he0 : P / 5 ≤ e) (he1 : e ≤ P / 3) :
    0 ≤ 3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
      - 4 / (e * (P - e)) := by
  set z : ℝ := (5 * e - P) / (P + e) with hzdef
  have hepos : 0 < e := by linarith
  have hPme : 0 < P - e := by linarith
  have hP2e : 0 < P - 2 * e := by linarith
  have hPe : 0 < P + e := by linarith
  have hz0 : 0 ≤ z := by
    rw [hzdef]; apply div_nonneg <;> linarith
  have hz1 : z ≤ 1 / 2 := by
    rw [hzdef, div_le_iff₀ hPe]; linarith
  have h1pz : 1 + z = 6 * e / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have h1mz : 1 - z = 2 * (P - 2 * e) / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have h2mz : 2 - z = 3 * (P - e) / (P + e) := by
    rw [hzdef]; field_simp [hPe.ne']; ring
  have hzlog : (1 + z) / (1 - z) = 3 * e / (P - 2 * e) := by
    rw [h1pz, h1mz]
    field_simp [hPe.ne', hP2e.ne']
    ring
  have hJe : 3 / (e * (P - e)) * Real.log (3 * e / (P - 2 * e)) + 1 / e ^ 2
        - 4 / (e * (P - e)) =
      36 / (P + e) ^ 2 *
        (3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z)) + 1 / (1 + z) ^ 2
          - 2 / ((2 - z) * (1 + z))) := by
    rw [hzlog, h2mz, h1pz]
    field_simp [hP.ne', hepos.ne', hPme.ne', hP2e.ne', hPe.ne']
    ring
  rw [hJe]
  exact mul_nonneg (by positivity) (six_h_nonneg hz0 hz1)

set_option maxHeartbeats 2000000 in
private lemma six_E5_eq_Ed (a b c d : ℝ) :
    (if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < d then
          (1 / (a * b * c * d)) * (6 / (1 - a - b - c - d)) *
            (((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)) else 0)
      = (if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          (1 - a - b - c) / 6 < d then
            6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
              / (a * b * c * d * (1 - a - b - c - d)) else 0) := by
  by_cases h : 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
      (1 - a - b - c) / 6 < d
  · have hkeep := h
    obtain ⟨hd0, hdc, hcb, hba, ha2, ha3, habc, hdQ⟩ := h
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hc0 : 0 < c := by linarith
    have hQ0 : 0 < 1 - a - b - c := by linarith
    have hQd : 0 < 1 - a - b - c - d := by linarith
    have hDne : a * b * c * d * (1 - a - b - c - d) ≠ 0 :=
      (mul_pos (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hd0) hQd).ne'
    simp only [if_pos hkeep]
    field_simp [hDne]
  · simp only [if_neg h]

private lemma six_E5_integrable (a b c : ℝ) :
    MeasureTheory.Integrable (fun d : ℝ =>
      if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
          (1 - a - b - c) / 6 < d then
            (1 / (a * b * c * d)) * (6 / (1 - a - b - c - d)) *
              (((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
                - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
                + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
                - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
                + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)) else 0)
      MeasureTheory.volume := by
  have hEd := six_Ed_integrable a b c
  refine hEd.congr ?_
  filter_upwards with d
  exact (six_E5_eq_Ed a b c d).symm

private lemma six_E5_integral_eq_Ed (a b c : ℝ) :
    (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d then
          (1 / (a * b * c * d)) * (6 / (1 - a - b - c - d)) *
            (((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)) else 0)
      = (∫ d : ℝ, if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
          a + b + 3 * c < 1 ∧ (1 - a - b - c) / 6 < d then
            6 * ((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
              - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
              + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
              - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
              + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120)
              / (a * b * c * d * (1 - a - b - c - d)) else 0) := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with d
  exact six_E5_eq_Ed a b c d

set_option maxHeartbeats 4000000 in
private lemma six_B5_eq_Bbound : ∀ a b : ℝ,
    (let s : ℝ := 1 - a - b
     let qf : ℝ → ℝ := fun c => 3 * c / (s - c) - 1 / 2
     let JA : ℝ → ℝ := fun q => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
       + 87 * q ^ 2 / 10000 + q / 5000
     let JB : ℝ → ℝ := fun q => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
       - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
       + 633337 / 38400000
     if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
       (1 / (a * b * s)) *
         (if b ≤ s / 5 then JA (qf b) else if b ≤ s / 3 then JB (qf b) else JB 1) else 0)
    = (if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
        1 / (a * b * (1 - a - b)) *
          (if b ≤ (1 - a) / 6 then
            (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
              - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
              + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
              + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
           else if b ≤ (1 - a) / 4 then
            (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
              + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
              - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
              + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
              - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
              + 633337 / 38400000)
           else 5242169 / 38400000) else 0) := by
  intro a b
  dsimp only
  by_cases hbase : 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b
  · rw [if_pos hbase, if_pos hbase]
    have h6iff : (b ≤ (1 - a - b) / 5) ↔ (b ≤ (1 - a) / 6) := by
      constructor <;> intro h <;> linarith
    have h4iff : (b ≤ (1 - a - b) / 3) ↔ (b ≤ (1 - a) / 4) := by
      constructor <;> intro h <;> linarith
    have hqeq : (3 * b / (1 - a - b - b) - 1 / 2)
        = (3 * b / (1 - a - 2 * b) - 1 / 2) := by ring
    by_cases h6 : b ≤ (1 - a) / 6
    · have h6' : b ≤ (1 - a - b) / 5 := h6iff.mpr h6
      rw [if_pos h6', if_pos h6, hqeq]
    · have h6' : ¬ (b ≤ (1 - a - b) / 5) := by rwa [h6iff]
      rw [if_neg h6', if_neg h6]
      by_cases h4 : b ≤ (1 - a) / 4
      · have h4' : b ≤ (1 - a - b) / 3 := h4iff.mpr h4
        rw [if_pos h4', if_pos h4, hqeq]
      · have h4' : ¬ (b ≤ (1 - a - b) / 3) := by rwa [h4iff]
        rw [if_neg h4', if_neg h4]
        rw [six_JB_one_val]
  · rw [if_neg hbase, if_neg hbase]

set_option maxHeartbeats 6000000 in
lemma six_budget_main :
    (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0)
    ≤ 9 / 250 := by
  let J5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e =>
    if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        a + b + c + d + 3 * e < 1 ∧ (1 - a - b - c - d) / 5 < e then
      (a * b * c * d)⁻¹ *
        (3 / (e * (1 - a - b - c - d - e)) *
            Real.log (3 * e / (1 - a - b - c - d - 2 * e)) +
          1 / e ^ 2 - 4 / (e * (1 - a - b - c - d - e)))
    else 0
  have hrew : (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e := by
    simp only [six_h_inner_t7_eq, six_inner_t6_eq]
    rfl
  rw [hrew]
  let Q6 : ℝ → ℝ := fun z => z ^ 3 / 2 - 7 * z ^ 4 / 16 + 5 * z ^ 5 / 8
    - 97 * z ^ 6 / 160 + 781 * z ^ 7 / 1120
  let R : ℝ → ℝ := fun z => 21087 * z ^ 10 / 112000 - 348203 * z ^ 9 / 604800
    + 657887 * z ^ 8 / 537600 - 2617 * z ^ 7 / 2100 + 7751 * z ^ 6 / 5760
    - 683 * z ^ 5 / 600 + 9 * z ^ 4 / 10
  let JA : ℝ → ℝ := fun q => 44093 * q ^ 4 / 40000 - 4079 * q ^ 3 / 30000
    + 87 * q ^ 2 / 10000 + q / 5000
  let JB : ℝ → ℝ := fun q => -1913 * q ^ 5 / 25000 + 13019 * q ^ 4 / 40000
    - 1126 * q ^ 3 / 1875 + 6583 * q ^ 2 / 10000 - 1867 * q / 10000
    + 633337 / 38400000
  let KA : ℝ → ℝ := fun q => 53749367 * q ^ 9 / 300000000 - 492257513 * q ^ 8 / 800000000
    + 90008057 * q ^ 7 / 100000000 - 29497813 * q ^ 6 / 37500000
    + 48557369 * q ^ 5 / 100000000 - 6596259 * q ^ 4 / 100000000
    + 118481 * q ^ 3 / 25000000 + 4293 * q ^ 2 / 25000000
  let KB : ℝ → ℝ := fun q => -6995841 * q ^ 10 / 625000000 + 134001389 * q ^ 9 / 1500000000
    - 1334611271 * q ^ 8 / 4000000000 + 2748550841 * q ^ 7 / 3500000000
    - 234637717 * q ^ 6 / 187500000 + 222651561323 * q ^ 5 / 160000000000
    - 142220687707 * q ^ 4 / 128000000000 + 60470625041 * q ^ 3 / 96000000000
    - 190067459 * q ^ 2 / 1000000000 + 906305247 * q / 32000000000
    - 5657782702849 / 3440640000000000
  let KB1 : ℝ := 29099603083093 / 1146880000000000
  let JB1 : ℝ := 5242169 / 38400000
  let qa : ℝ → ℝ := fun a => (9 * a - 1) / (2 * (1 - 3 * a))
  let t : ℝ → ℝ := fun a => (5 * a - 1) / (a + 1)
  let E5 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d =>
    if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < d then
      (1 / (a * b * c * d)) * (6 / (1 - a - b - c - d)) *
        (((min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 3 / 2
          - 7 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 4 / 16
          + 5 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 5 / 8
          - 97 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 6 / 160
          + 781 * (min (6 * d / (1 - a - b - c) - 1) (1 / 2)) ^ 7 / 1120))
    else 0
  let Ed : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d =>
    if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < d then
      6 * Q6 (min (6 * d / (1 - a - b - c) - 1) (1 / 2))
        / (a * b * c * d * (1 - a - b - c - d))
    else 0
  let C5 : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    let Q0 : ℝ := 1 - a - b - c
    let q : ℝ := 3 * c / Q0 - 1 / 2
    let zl : ℝ := (4 * q - 1) / (2 * (q + 2))
    if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        (1 - a - b - c) / 6 < c then
      1 / (a * b * c * Q0) *
        (if c / Q0 ≤ 1 / 4 then R (2 * q)
         else R (1 / 2) + 6 * Q6 (1 / 2) * (2 * zl + (347 / 420) * zl ^ 3))
    else 0
  let B5 : ℝ → ℝ → ℝ := fun a b =>
    let s : ℝ := 1 - a - b
    let qf : ℝ → ℝ := fun c => 3 * c / (s - c) - 1 / 2
    if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
      (1 / (a * b * s)) *
        (if b ≤ s / 5 then JA (qf b) else if b ≤ s / 3 then JB (qf b) else JB 1)
    else 0
  let Bbound : ℝ → ℝ → ℝ := fun a b =>
    if 0 < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ (1 - a) / 8 < b then
      1 / (a * b * (1 - a - b)) *
        (if b ≤ (1 - a) / 6 then
          (44093 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 4079 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 30000
            + 87 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            + (3 * b / (1 - a - 2 * b) - 1 / 2) / 5000)
         else if b ≤ (1 - a) / 4 then
          (-1913 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 5 / 25000
            + 13019 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 4 / 40000
            - 1126 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 3 / 1875
            + 6583 * (3 * b / (1 - a - 2 * b) - 1 / 2) ^ 2 / 10000
            - 1867 * (3 * b / (1 - a - 2 * b) - 1 / 2) / 10000
            + 633337 / 38400000)
         else 5242169 / 38400000)
    else 0
  let A5 : ℝ → ℝ := fun a =>
    if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then KA (qa a) / (a * (1 - a))
    else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then KB (qa a) / (a * (1 - a))
    else if 1 / 5 ≤ a ∧ a < 1 / 3 then
      (KB1 + JB1 * Real.log ((1 + t a) / (1 - t a))) / (a * (1 - a))
    else 0
  have hJ5_nonneg : ∀ a b c d e, 0 ≤ J5 a b c d e := by
    intro a b c d e
    simp only [J5]
    by_cases h : 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ a + b + c + d + 3 * e < 1 ∧ (1 - a - b - c - d) / 5 < e
    · rw [if_pos h]
      obtain ⟨he0, hed, hdc, hcb, hba, ha2, ha3, habc, habcd, heP⟩ := h
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      have hc0 : 0 < c := by linarith
      have hd0 : 0 < d := by linarith
      have hP : 0 < 1 - a - b - c - d := by linarith
      have hJ := six_J_nonneg hP (le_of_lt heP) (by linarith)
      exact mul_nonneg (by positivity) hJ
    · rw [if_neg h]
  have hL5_nonneg : ∀ a b c d, 0 ≤ ∫ e : ℝ, J5 a b c d e := by
    intro a b c d
    exact MeasureTheory.integral_nonneg (fun e => hJ5_nonneg a b c d e)
  have hL5_le : ∀ a b c d, (∫ e : ℝ, J5 a b c d e) ≤ E5 a b c d := by
    intro a b c d
    simpa only [J5, E5] using six_e_outer_le a b c d
  have hE5int : ∀ a b c, MeasureTheory.Integrable (fun d : ℝ => E5 a b c d) MeasureTheory.volume := by
    intro a b c
    simpa only [E5] using six_E5_integrable a b c
  have hEdint : ∀ a b c, MeasureTheory.Integrable (fun d : ℝ => Ed a b c d) MeasureTheory.volume := by
    intro a b c
    simpa only [Ed, Q6] using six_Ed_integrable a b c
  have hE5eqEd : ∀ a b c d, E5 a b c d = Ed a b c d := by
    intro a b c d
    simpa only [E5, Ed, Q6] using six_E5_eq_Ed a b c d
  have hE5eqint : ∀ a b c, (∫ d : ℝ, E5 a b c d) = ∫ d : ℝ, Ed a b c d := by
    intro a b c
    have h := six_E5_integral_eq_Ed a b c
    simpa only [E5, Ed, Q6] using h
  have hC5int : ∀ a b, MeasureTheory.Integrable (fun c : ℝ => C5 a b c) MeasureTheory.volume := by
    intro a b
    have h := six_Cd_integrable a b
    simpa only [C5, Q6, R, ← mul_div_assoc] using h
  have hB5_eq_Bbound : ∀ a b, B5 a b = Bbound a b := by
    intro a b
    have h := six_B5_eq_Bbound a b
    simpa only [B5, Bbound, JA, JB] using h
  have hBboundint : ∀ a, MeasureTheory.Integrable (fun b : ℝ => Bbound a b) MeasureTheory.volume := by
    intro a
    simpa only [Bbound] using six_Bbound_integrable a
  have hB5int : ∀ a, MeasureTheory.Integrable (fun b : ℝ => B5 a b) MeasureTheory.volume := by
    intro a
    have h := hBboundint a
    refine h.congr ?_
    filter_upwards with b
    exact (hB5_eq_Bbound a b).symm
  have hA5int : MeasureTheory.Integrable A5 MeasureTheory.volume := by
    have h := six_Abound_integrable
    have hfun : (fun a : ℝ =>
      if 1 / 9 ≤ a ∧ a ≤ 1 / 7 then
        (53749367 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 9 / 300000000
          - 492257513 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 8 / 800000000
          + 90008057 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 7 / 100000000
          - 29497813 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 6 / 37500000
          + 48557369 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 5 / 100000000
          - 6596259 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 4 / 100000000
          + 118481 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 3 / 25000000
          + 4293 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 2 / 25000000) / (a * (1 - a))
      else if 1 / 7 ≤ a ∧ a ≤ 1 / 5 then
        (-6995841 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 10 / 625000000
          + 134001389 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 9 / 1500000000
          - 1334611271 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 8 / 4000000000
          + 2748550841 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 7 / 3500000000
          - 234637717 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 6 / 187500000
          + 222651561323 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 5 / 160000000000
          - 142220687707 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 4 / 128000000000
          + 60470625041 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 3 / 96000000000
          - 190067459 * ((9 * a - 1) / (2 * (1 - 3 * a))) ^ 2 / 1000000000
          + 906305247 * ((9 * a - 1) / (2 * (1 - 3 * a))) / 32000000000
          - 5657782702849 / 3440640000000000) / (a * (1 - a))
      else if 1 / 5 ≤ a ∧ a < 1 / 3 then
        ((29099603083093 / 1146880000000000)
          + (5242169 / 38400000) * Real.log
              ((1 + (5 * a - 1) / (a + 1)) / (1 - (5 * a - 1) / (a + 1)))) / (a * (1 - a))
      else 0) = A5 := by
      funext a
      simp only [A5, KA, KB, qa, t, KB1, JB1]
    rw [← hfun]
    exact h
  have hL4_nonneg : ∀ a b c, 0 ≤ ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e := by
    intro a b c
    exact MeasureTheory.integral_nonneg (fun d => hL5_nonneg a b c d)
  have hL4_le : ∀ a b c, (∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ C5 a b c := by
    intro a b c
    have h1 : (∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ ∫ d : ℝ, E5 a b c d := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards with d
        exact hL5_nonneg a b c d
      · exact hE5int a b c
      · filter_upwards with d
        exact hL5_le a b c d
    have h2 : (∫ d : ℝ, E5 a b c d) = ∫ d : ℝ, Ed a b c d := hE5eqint a b c
    have h3 : (∫ d : ℝ, Ed a b c d) ≤ C5 a b c := by
      have hd := six_d_outer_le a b c
      dsimp only at hd
      simpa only [Ed, C5, Q6, R, ← mul_div_assoc] using hd
    exact h1.trans (h2.trans_le h3)
  have hL3_le : ∀ a b, (∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ B5 a b := by
    intro a b
    have h1 : (∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ ∫ c : ℝ, C5 a b c := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards with c
        exact hL4_nonneg a b c
      · exact hC5int a b
      · filter_upwards with c
        exact hL4_le a b c
    have h2 : (∫ c : ℝ, C5 a b c) ≤ B5 a b := by
      have hc := six_c_outer_le a b
      dsimp only at hc
      simpa only [C5, B5, Q6, R, JA, JB] using hc
    exact h1.trans h2
  have hL2_nonneg : ∀ a, 0 ≤ ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e := by
    intro a
    exact MeasureTheory.integral_nonneg (fun b => MeasureTheory.integral_nonneg (fun c => hL4_nonneg a b c))
  have hL2_le : ∀ a, (∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ A5 a := by
    intro a
    have h1 : (∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ ∫ b : ℝ, B5 a b := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards with b
        exact MeasureTheory.integral_nonneg (fun c => hL4_nonneg a b c)
      · exact hB5int a
      · filter_upwards with b
        exact hL3_le a b
    have hB5eqint : (∫ b : ℝ, B5 a b) = ∫ b : ℝ, Bbound a b := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with b
      exact hB5_eq_Bbound a b
    have h2 : (∫ b : ℝ, Bbound a b) ≤ A5 a := by
      have hb := six_b_outer_le a
      dsimp only at hb
      rw [six_JB_one_val] at hb
      simpa only [Bbound, A5, KA, KB, qa, t, KB1, JB1] using hb
    exact h1.trans (hB5eqint.trans_le h2)
  have hL1_le : (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤
      (29099603083093 / 1146880000000000) * (356531573683 / 2306601562500)
        + (29099603083093 / 1146880000000000) * (7 / 10)
        + (5242169 / 38400000) * (679271971 / 1898437500) := by
    have h1 : (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, J5 a b c d e) ≤ ∫ a : ℝ, A5 a := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards with a
        exact hL2_nonneg a
      · exact hA5int
      · filter_upwards with a
        exact hL2_le a
    have h2 : (∫ a : ℝ, A5 a) ≤
        (29099603083093 / 1146880000000000) * (356531573683 / 2306601562500)
          + (29099603083093 / 1146880000000000) * (7 / 10)
          + (5242169 / 38400000) * (679271971 / 1898437500) := by
      have ha := six_a_outer_le
      dsimp only at ha
      simpa only [A5, KA, KB, qa, t, KB1, JB1] using ha
    exact h1.trans h2
  have hfin := mul_le_mul_of_nonneg_left hL1_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hnum : (1 / 2 : ℝ) * ((29099603083093 / 1146880000000000) * (356531573683 / 2306601562500)
        + (29099603083093 / 1146880000000000) * (7 / 10)
        + (5242169 / 38400000) * (679271971 / 1898437500)) ≤ 9 / 250 := by norm_num
  exact hfin.trans hnum

end LeanLab.Cai2002
