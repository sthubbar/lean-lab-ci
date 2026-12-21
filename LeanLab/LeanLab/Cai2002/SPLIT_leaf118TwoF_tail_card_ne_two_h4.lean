import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two_h3
import LeanLab.RieselVaughan1983.EulerGammaSharp


open Finset Real

noncomputable section
namespace LeanLab.Cai2002


section Helper0040

open MeasureTheory intervalIntegral Real

lemma l118tnB_log_le_poly {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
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


lemma l118tnB_log_le_poly_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * z + z ^ 3 := by
  have h := l118tnB_log_le_poly hz0 hz1
  have hz3 : 0 ≤ z ^ 3 := by positivity
  linarith

lemma l118tnB_log_three_le : Real.log 3 ≤ 10987 / 10000 := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  have hsum : (∑ i ∈ Finset.range 4, (1 / 5 : ℝ) ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 + (1 / 5 : ℝ) ^ 7 / 7 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have hratio : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hratio] at h
  have h32 : Real.log (3 / 2) ≤ 40547 / 100000 := by
    linarith
  have hlog3 : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9]

lemma l118tnB_log_101_lt : Real.log 101 < 461537 / 100000 := by
  have h1 := Real.log_div_le_sum_range_add (x := (5 / 197 : ℝ)) (by norm_num) (by norm_num) 1
  have hsum1 : (∑ i ∈ Finset.range 1, (5 / 197 : ℝ) ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      (5 / 197 : ℝ) := by norm_num [Finset.sum_range_succ]
  rw [hsum1] at h1
  have hratio : (1 + (5 / 197 : ℝ)) / (1 - 5 / 197) = 101 / 96 := by norm_num
  rw [hratio] at h1
  have h10196 : Real.log (101 / 96) < 508 / 10000 := by
    have hb : 2 * ((1 / 2 : ℝ) * Real.log (101 / 96)) ≤ 508 / 10000 := by
      have h2 : (1 / 2 : ℝ) * Real.log (101 / 96) ≤
          (5 / 197 : ℝ) + (5 / 197 : ℝ) ^ (2 * 1 + 1) / (1 - (5 / 197 : ℝ) ^ 2) := by
        simpa using h1
      linarith
    linarith
  have h3 := l118tnB_log_three_le
  have hlog2 := Real.log_two_lt_d9
  have h101 : Real.log 101 = Real.log (101 / 96) + 5 * Real.log 2 + Real.log 3 := by
    calc Real.log 101 = Real.log ((101 / 96) * 2 ^ 5 * 3) := by norm_num
      _ = Real.log (101 / 96) + Real.log (2 ^ 5) + Real.log 3 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ = Real.log (101 / 96) + 5 * Real.log 2 + Real.log 3 := by
        rw [Real.log_pow]; norm_num
  linarith

lemma l118tnB_gamma_gt_572 : (572 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 100
  rw [Real.eulerMascheroniSeq] at hseq
  have hH : (518737 / 100000 : ℝ) < (harmonic 100 : ℝ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog := l118tnB_log_101_lt
  push_cast at hseq
  norm_num at hseq ⊢
  linarith

lemma l118tnB_exp_gamma_ge : (177 / 100 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have hγ := l118tnB_gamma_gt_572
  have hexp_mono : Real.exp (572 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.exp_le_exp.mpr hγ.le
  have hsum := Real.sum_le_exp_of_nonneg (x := (572 / 1000 : ℝ)) (by norm_num) 7
  have hbound : (177 / 100 : ℝ) ≤
      ∑ i ∈ Finset.range 7, ((572 / 1000 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  linarith

lemma l118tnB_integral_Ioo_indicator (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a < x ∧ x < b then f x else 0) = ∫ x in a..b, f x := by
  have hfun : (fun x : ℝ => if a < x ∧ x < b then f x else 0) = (Set.Ioo a b).indicator f := by
    ext x
    by_cases h : a < x ∧ x < b <;> simp [Set.indicator, Set.mem_Ioo, h]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

lemma l118tnB_integral_inv_sq_Ioo {L U : ℝ} (hL : 0 < L) (hLU : L < U) :
    (∫ e : ℝ, if L < e ∧ e < U then (e ^ 2)⁻¹ else 0) = L⁻¹ - U⁻¹ := by
  rw [l118tnB_integral_Ioo_indicator L U (fun e : ℝ => (e ^ 2)⁻¹) hLU.le]
  have hderiv : ∀ x ∈ Set.uIcc L U, HasDerivAt (fun y : ℝ => -(y)⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hLU.le] at hx
    have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
    have h := (hasDerivAt_id x).inv hx0
    convert h.neg using 1
    · ext y; simp
    · simp [id_eq]; field_simp
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume L U := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hLU.le]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    nlinarith [hx.1, hL]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  ring



lemma l118tnB_integral_d_exact {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (hcA : c < A) (hAc : A < 4 * c) :
    (∫ d in A / 4..c, (3 / (d * (A - d)) - 1 / d ^ 2)) =
      (3 / A) * Real.log (3 * c / (A - c)) + 1 / c - 4 / A := by
  let F : ℝ → ℝ := fun d => (3 / A) * (Real.log d - Real.log (A - d)) + 1 / d
  have hderiv : ∀ d ∈ Set.uIcc (A / 4) c,
      HasDerivAt F (3 / (d * (A - d)) - 1 / d ^ 2) d := by
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
    have hAd : A - d ≠ 0 := by nlinarith [hd.2, hcA]
    have h1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / d) d := by
      simpa [one_div] using Real.hasDerivAt_log hd0
    have h2 : HasDerivAt (fun x : ℝ => Real.log (A - x)) (1 / (A - d) * (-1)) d := by
      have hsub : HasDerivAt (fun x : ℝ => A - x) (-1) d := by
        simpa using (hasDerivAt_id d).const_sub A
      have := hsub.log hAd
      convert this using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / d ^ 2) d := by
      have := (hasDerivAt_id d).inv hd0
      convert this using 1
      · ext x; simp [one_div]
      · simp [id_eq, hd0]
    have h := (h1.sub h2).const_mul (3 / A)
    have htot := h.add h3
    convert htot using 1
    · field_simp [hA.ne', hd0, hAd]
      ring
  have hint : IntervalIntegrable (fun d : ℝ => 3 / (d * (A - d)) - 1 / d ^ 2) volume (A / 4) c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    have hcont1 : ContinuousOn (fun d : ℝ => 3 / (d * (A - d))) (Set.Icc (A / 4) c) := by
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro d hd
      have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
      have hAd : A - d ≠ 0 := by nlinarith [hd.2, hcA]
      positivity
    have hcont2 : ContinuousOn (fun d : ℝ => 1 / d ^ 2) (Set.Icc (A / 4) c) := by
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro d hd
      have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
      positivity
    exact hcont1.sub hcont2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp only [F]
  have hlogA : Real.log (A / 4) - Real.log (A - A / 4) = - Real.log 3 := by
    have h1 : A - A / 4 = 3 * (A / 4) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_div]
    · ring
    · positivity
    · norm_num
  rw [hlogA]
  have hlogc : Real.log c - Real.log (A - c) = Real.log (c / (A - c)) := by
    rw [Real.log_div hc.ne' (by linarith)]
  have harg : c / (A - c) = 3 * c / (3 * (A - c)) := by field_simp
  have hlog3c : Real.log (3 * c / (A - c)) = Real.log c - Real.log (A - c) + Real.log 3 := by
    have h : 3 * c / (A - c) = 3 * (c / (A - c)) := by ring
    rw [h, Real.log_mul (by norm_num) (by positivity)]
    rw [Real.log_div hc.ne' (by linarith)]
    ring
  rw [hlog3c]
  field_simp [hA.ne', hc.ne', (by linarith : A - c ≠ 0)]
  ring



lemma l118tnB_inner_e_eq (a b c d : ℝ) :
    (∫ e : ℝ, (if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e then
          (a * b * c * d * e ^ 2)⁻¹ else 0))
    = if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
         (1 - a - b - c - d) / 3 < d then
        (a * b * c * d)⁻¹ * (((1 - a - b - c - d) / 3)⁻¹ - d⁻¹) else 0 := by
  by_cases hbase : 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1
  · rcases hbase with ⟨hd0, hdc, hcb, hba, ha2, ha3, habc⟩
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hc0 : 0 < c := by linarith
    set L : ℝ := (1 - a - b - c - d) / 3 with hLdef
    have hLpos : 0 < L := by
      rw [hLdef]
      have heq : 1 - a - b - c - d = (1 - a - b - 3 * c) + 2 * c - d := by ring
      rw [heq]
      nlinarith
    have hcond : ∀ e : ℝ, (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) ↔ (L < e ∧ e < d) := by
      intro e
      constructor
      · rintro ⟨he0, hed, _, _, _, _, _, _, hsum⟩
        refine ⟨?_, hed⟩
        rw [hLdef]
        linarith
      · rintro ⟨hLe, hed⟩
        refine ⟨?_, hed, hdc, hcb, hba, ha2, ha3, habc, ?_⟩
        · have : 0 < L := hLpos
          linarith
        · have h3L : 3 * L = 1 - a - b - c - d := by rw [hLdef]; ring
          linarith
    have hfun : (fun e : ℝ => if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e then
          (a * b * c * d * e ^ 2)⁻¹ else 0)
        = fun e : ℝ => if L < e ∧ e < d then (a * b * c * d)⁻¹ * (e ^ 2)⁻¹ else 0 := by
      funext e
      by_cases he : L < e ∧ e < d
      · rw [if_pos ((hcond e).mpr he), if_pos he]
        field_simp [ha0.ne', hb0.ne', hc0.ne', hd0.ne']
      · rw [if_neg (fun h => he ((hcond e).mp h)), if_neg he]
    rw [hfun]
    have hfactor : (∫ e : ℝ, if L < e ∧ e < d then (a * b * c * d)⁻¹ * (e ^ 2)⁻¹ else 0)
        = (a * b * c * d)⁻¹ * (∫ e : ℝ, if L < e ∧ e < d then (e ^ 2)⁻¹ else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with e
      by_cases he : L < e ∧ e < d <;> simp [he]
    rw [hfactor]
    by_cases hLd : L < d
    · rw [l118tnB_integral_inv_sq_Ioo hLpos hLd, if_pos ⟨hd0, hdc, hcb, hba, ha2, ha3, habc, hLd⟩]
    · have hzero : (fun e : ℝ => if L < e ∧ e < d then (e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
        funext e
        rw [if_neg (fun h => hLd (lt_trans h.1 h.2))]
      rw [hzero, MeasureTheory.integral_zero, mul_zero, if_neg (fun h => hLd h.2.2.2.2.2.2.2)]
  · have hzero : (fun e : ℝ => if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e then
          (a * b * c * d * e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
      funext e
      rw [if_neg]
      intro h
      exact hbase ⟨by linarith [h.1, h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    exact hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩



lemma l118tnB_inner_d_eq (a b c : ℝ) :
    (∫ d : ℝ, (if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c - d) / 3 < d then
          (a * b * c * d)⁻¹ * (((1 - a - b - c - d) / 3)⁻¹ - d⁻¹) else 0))
    = if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
         1 - a - b - c < 4 * c then
        (1 / (a * b * c)) * ((3 / (1 - a - b - c)) *
          Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c))
      else 0 := by
  by_cases hbase : 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1
  · rcases hbase with ⟨hc0, hcb, hba, ha2, ha3, habc⟩
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    set A : ℝ := 1 - a - b - c with hAdef
    have hApos : 0 < A := by
      rw [hAdef]
      have heq : 1 - a - b - c = (1 - a - b - 3 * c) + 2 * c := by ring
      rw [heq]; nlinarith
    have hcA : c < A := by
      rw [hAdef]
      have heq : 1 - a - b - c = (1 - a - b - 3 * c) + 2 * c := by ring
      rw [heq]; nlinarith
    have hcond : ∀ d : ℝ, (0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c - d) / 3 < d) ↔ (A / 4 < d ∧ d < c) := by
      intro d
      constructor
      · rintro ⟨hd0, hdc, _, _, _, _, _, hLd⟩
        refine ⟨?_, hdc⟩
        linarith
      · rintro ⟨hdA, hdc⟩
        refine ⟨?_, hdc, hcb, hba, ha2, ha3, habc, ?_⟩
        · nlinarith [hApos]
        · have hEq : 1 - a - b - c - d = A - d := by rw [hAdef]
          rw [hEq]
          linarith
    have hfun : (fun d : ℝ => if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c - d) / 3 < d then
          (a * b * c * d)⁻¹ * (((1 - a - b - c - d) / 3)⁻¹ - d⁻¹) else 0)
        = fun d : ℝ => if A / 4 < d ∧ d < c then
            (1 / (a * b * c)) * (3 / (d * (A - d)) - 1 / d ^ 2) else 0 := by
      funext d
      by_cases hd : A / 4 < d ∧ d < c
      · rw [if_pos ((hcond d).mpr hd), if_pos hd]
        rw [show (1 - a - b - c - d) / 3 = (A - d) / 3 by rw [hAdef]]
        have hd0 : d ≠ 0 := by nlinarith [hd.1, hApos]
        have hAd : A - d ≠ 0 := by nlinarith [hd.2, hcA]
        field_simp [ha0.ne', hb0.ne', hc0.ne', hApos.ne', hd0, hAd]
      · rw [if_neg (fun h => hd ((hcond d).mp h)), if_neg hd]
    rw [hfun]
    have hfactor : (∫ d : ℝ, if A / 4 < d ∧ d < c then
          (1 / (a * b * c)) * (3 / (d * (A - d)) - 1 / d ^ 2) else 0)
        = (1 / (a * b * c)) * (∫ d : ℝ, if A / 4 < d ∧ d < c then
            (3 / (d * (A - d)) - 1 / d ^ 2) else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with d
      by_cases hd : A / 4 < d ∧ d < c <;> simp [hd]
    rw [hfactor]
    by_cases hAc : A < 4 * c
    · rw [if_pos ⟨hc0, hcb, hba, ha2, ha3, habc, by rwa [hAdef]⟩]
      have hA4c : A / 4 < c := by linarith
      rw [l118tnB_integral_Ioo_indicator (A / 4) c (fun d : ℝ => 3 / (d * (A - d)) - 1 / d ^ 2) hA4c.le]
      rw [l118tnB_integral_d_exact hApos hc0 hcA hAc]
      congr 2
      rw [hAdef]; ring
    · have hzero : (fun d : ℝ => if A / 4 < d ∧ d < c then
          (3 / (d * (A - d)) - 1 / d ^ 2) else 0) = fun _ : ℝ => 0 := by
        funext d
        rw [if_neg]
        intro hd
        linarith [hd.1, hd.2]
      rw [hzero, MeasureTheory.integral_zero, mul_zero]
      rw [if_neg]
      intro h
      have h' : 1 - a - b - c < 4 * c := h.2.2.2.2.2.2
      have hA : A < 4 * c := by rw [hAdef]; exact h'
      exact hAc hA
  · have hzero : (fun d : ℝ => if 0 < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ (1 - a - b - c - d) / 3 < d then
          (a * b * c * d)⁻¹ * (((1 - a - b - c - d) / 3)⁻¹ - d⁻¹) else 0) = fun _ : ℝ => 0 := by
      funext d
      rw [if_neg]
      intro h
      exact hbase ⟨by linarith [h.1, h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    exact hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩


lemma l118tnB_inner_c_eq (a b : ℝ) :
    (∫ c : ℝ, (if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        1 - a - b - c < 4 * c then
          (1 / (a * b * c)) * ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
            1 / c - 4 / (1 - a - b - c)) else 0))
    = if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          (1 / (a * b * c)) * ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
            1 / c - 4 / (1 - a - b - c)) else 0 := by
  let f : ℝ → ℝ := fun c =>
    (1 / (a * b * c)) * ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
      1 / c - 4 / (1 - a - b - c))
  by_cases hout : 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a
  · rcases hout with ⟨ha0, ha1, hb0, hba⟩
    have hPpos : 0 < 1 - a - b := by linarith
    have hLb : (1 - a - b) / 5 < b := by linarith
    have hLP : (1 - a - b) / 5 < (1 - a - b) / 3 := by linarith
    have hlt : (1 - a - b) / 5 < min b ((1 - a - b) / 3) := lt_min hLb hLP
    rw [if_pos ⟨ha0, ha1, hb0, hba⟩]
    have hcond : ∀ c : ℝ, (0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧ a + b + 3 * c < 1 ∧
        1 - a - b - c < 4 * c) ↔ ((1 - a - b) / 5 < c ∧ c < min b ((1 - a - b) / 3)) := by
      intro c
      constructor
      · rintro ⟨hc0, hcb, hba', ha2, ha3, habc, hc4⟩
        refine ⟨?_, lt_min hcb ?_⟩
        · linarith
        · linarith
      · rintro ⟨hcL, hcU⟩
        have hcb : c < b := lt_of_lt_of_le hcU (min_le_left _ _)
        have hcP : c < (1 - a - b) / 3 := lt_of_lt_of_le hcU (min_le_right _ _)
        refine ⟨by linarith, hcb, hba, by linarith, by linarith, by linarith, by linarith⟩
    have hfun : (fun c : ℝ => if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 - a - b - c < 4 * c then f c else 0)
        = (Set.Ioo ((1 - a - b) / 5) (min b ((1 - a - b) / 3))).indicator f := by
      ext c
      by_cases hc : (1 - a - b) / 5 < c ∧ c < min b ((1 - a - b) / 3)
      · rw [if_pos ((hcond c).mpr hc), Set.indicator_of_mem (by exact ⟨hc.1, hc.2⟩)]
      · rw [if_neg (fun h => hc ((hcond c).mp h)), Set.indicator_of_notMem (by intro h; exact hc ⟨h.1, h.2⟩)]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
    rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · rw [if_neg hout]
    have hzero : (fun c : ℝ => if 0 < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 - a - b - c < 4 * c then f c else 0) = fun _ : ℝ => 0 := by
      funext c
      rw [if_neg]
      intro h
      apply hout
      rcases h with ⟨hc0, hcb, hba, ha2, ha3, habc, hc4⟩
      refine ⟨?_, by linarith, ?_, hba⟩
      · -- a > 1/7 from (1-a)/6 < b
        have h1 : 1 - a - b < 5 * c := by linarith
        have h2 : 5 * c < 5 * b := by linarith
        have h3 : 1 - a - b < 5 * b := by linarith
        linarith
      · linarith
    rw [hzero, MeasureTheory.integral_zero]

lemma l118tnB_outer_ab_eq (H : ℝ → ℝ → ℝ) :
    (∫ a : ℝ, ∫ b : ℝ, if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then H a b else 0)
    = ∫ a in (1 / 7 : ℝ)..(1 / 3), ∫ b in (1 - a) / 6..a, H a b := by
  have hstep : ∀ a : ℝ,
      (∫ b : ℝ, if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then H a b else 0)
      = if 1 / 7 < a ∧ a < 1 / 3 then ∫ b in (1 - a) / 6..a, H a b else 0 := by
    intro a
    by_cases ha : 1 / 7 < a ∧ a < 1 / 3
    · rw [if_pos ha]
      have hlt : (1 - a) / 6 < a := by linarith [ha.1]
      have hcond : ∀ b : ℝ, (1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a) ↔
          b ∈ Set.Ioo ((1 - a) / 6) a := by
        intro b
        constructor
        · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨ha.1, ha.2, h1, h2⟩
      have hfun : (fun b : ℝ => if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then H a b else 0)
          = (Set.Ioo ((1 - a) / 6) a).indicator (H a) := by
        ext b
        by_cases hb : b ∈ Set.Ioo ((1 - a) / 6) a
        · rw [if_pos ((hcond b).mpr hb), Set.indicator_of_mem hb]
        · rw [if_neg (fun h => hb ((hcond b).mp h)), Set.indicator_of_notMem hb]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
      rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    · rw [if_neg ha]
      have hzero : (fun b : ℝ => if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then H a b else 0)
          = fun _ : ℝ => 0 := by
        funext b
        rw [if_neg]
        intro h
        exact ha ⟨h.1, h.2.1⟩
      rw [hzero, MeasureTheory.integral_zero]
  simp_rw [hstep]
  rw [l118tnB_integral_Ioo_indicator (1 / 7) (1 / 3)
    (fun a => ∫ b in (1 - a) / 6..a, H a b) (by norm_num)]

lemma l118tnB_I5_eq_3d :
    (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ,
      if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e then
          (a * b * c * d * e ^ 2)⁻¹ else 0)
    = ∫ a in (1 / 7 : ℝ)..(1 / 3), ∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
              1 / c - 4 / (1 - a - b - c)) / (a * b * c) := by
  simp_rw [l118tnB_inner_e_eq]
  simp_rw [l118tnB_inner_d_eq]
  simp_rw [l118tnB_inner_c_eq]
  rw [l118tnB_outer_ab_eq]
  simp_rw [div_eq_mul_inv]
  congr 1 with a
  congr 1 with b
  congr 1 with c
  ring


lemma l118tnB_log_le_poly_one' {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * z + z ^ 3 := by
  have h := Real.log_div_le_sum_range_add (x := z) hz0 (by linarith) 4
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
      2 * z + z ^ 3 := by
    have hexp : 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / (1 - z ^ 2)) =
        2 * z + 2 * z ^ 3 / 3 + 2 * z ^ 5 / 5 + 2 * z ^ 7 / 7 + 2 * z ^ 9 / (1 - z ^ 2) := by
      ring
    rw [hexp]
    nlinarith [h5, h7, h9, pow_nonneg hz0 3]
  exact h2.trans hcomb

lemma l118tnB_J_exact_le_bound {P c : ℝ} (hP : 0 < P) (hc0 : P / 5 ≤ c) (hc1 : c ≤ P / 3) :
    (3 / (P - c)) * Real.log (3 * c / (P - 2 * c)) + 1 / c - 4 / (P - c)
    ≤ (3 / (P - c)) * (2 * ((5 * c - P) / (P + c)) + ((5 * c - P) / (P + c)) ^ 3)
        + 1 / c - 4 / (P - c) := by
  have hz0 : 0 ≤ (5 * c - P) / (P + c) := by
    apply div_nonneg
    · linarith
    · linarith
  have hden : 0 < P + c := by linarith
  have hz1 : (5 * c - P) / (P + c) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hlog := l118tnB_log_le_poly_one' hz0 hz1
  have hratio : (1 + (5 * c - P) / (P + c)) / (1 - (5 * c - P) / (P + c)) =
      3 * c / (P - 2 * c) := by
    have hP2 : P - 2 * c ≠ 0 := by linarith
    field_simp [hden.ne', hP2]
    ring_nf
    have h2 : P * 2 - c * 4 = 2 * (P - c * 2) := by ring
    rw [h2, mul_inv]
    norm_num
    ring
  rw [hratio] at hlog
  have hPc : 0 < P - c := by linarith
  have hfac : 0 ≤ 3 / (P - c) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hfac
  linarith

end Helper0040


section BudgetHelpers

lemma l118tnB_log_three_halves_le : Real.log (3 / 2) ≤ 4055 / 10000 := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 3
  have hsum : (∑ i ∈ Finset.range 3, (1 / 5 : ℝ) ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have hratio : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hratio] at h
  norm_num at h ⊢
  linarith

lemma l118tnB_log_five_thirds_ge : 5108 / 10000 ≤ Real.log (5 / 3) := by
  have h := Real.sum_range_le_log_div (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 3
  have hsum : (∑ i ∈ Finset.range 3, (1 / 4 : ℝ) ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 3 / 3 + (1 / 4 : ℝ) ^ 5 / 5 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have hratio : (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) = 5 / 3 := by norm_num
  rw [hratio] at h
  norm_num at h ⊢
  linarith

lemma l118tnB_h_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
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

lemma l118tnB_h_le_up {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    3 / (2 * (2 - z) * (1 + z)) * Real.log ((1 + z) / (1 - z))
      + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))
    ≤ (3 / 2) * z ^ 2 - (2 / 3) * z ^ 3 := by
  have hlog := l118tnB_log_le_poly hz0 hz1
  have hD1 : 0 < 2 - z := by linarith
  have hD2 : 0 < 1 + z := by linarith
  have hcoef : 0 ≤ 3 / (2 * (2 - z) * (1 + z)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlog hcoef
  have hQ : 0 ≤ 560 * z ^ 3 - 1260 * z ^ 2 - 2721 * z + 1619 := by
    have hfac : 560 * z ^ 3 - 1260 * z ^ 2 - 2721 * z + 1619 - 27 / 2
        = (z - 1 / 2) * (560 * z ^ 2 - 980 * z - 3211) := by ring
    have hb : 560 * z ^ 2 - 980 * z - 3211 ≤ 0 := by nlinarith [sq_nonneg z]
    have hm := mul_nonneg (by linarith : 0 ≤ 1 / 2 - z)
      (by linarith : 0 ≤ 3211 + 980 * z - 560 * z ^ 2)
    nlinarith
  have hkey : 3 / (2 * (2 - z) * (1 + z)) * (2 * z + (347 / 420) * z ^ 3)
      + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))
      ≤ (3 / 2) * z ^ 2 - (2 / 3) * z ^ 3 := by
    have hid : (3 / 2) * z ^ 2 - (2 / 3) * z ^ 3
        - (3 / (2 * (2 - z) * (1 + z)) * (2 * z + (347 / 420) * z ^ 3)
          + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z)))
        = z ^ 3 * (560 * z ^ 3 - 1260 * z ^ 2 - 2721 * z + 1619)
            / (840 * (2 - z) * (1 + z) ^ 2) := by
      field_simp [hD1.ne', hD2.ne']
      ring
    have hpos : 0 ≤ z ^ 3 * (560 * z ^ 3 - 1260 * z ^ 2 - 2721 * z + 1619)
        / (840 * (2 - z) * (1 + z) ^ 2) := by positivity
    linarith
  linarith


lemma l118tnB_J_eq_form {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hP : 0 < 1 - a - b) (hc0 : (1 - a - b) / 5 ≤ c) (hc1 : c ≤ (1 - a - b) / 3) :
    let P := 1 - a - b
    let z := (5 * c - P) / (P + c)
    ((3 / (P - c)) * Real.log (3 * c / (P - 2 * c)) + 1 / c - 4 / (P - c)) / (a * b * c)
    = 36 / (a * b * (P + c) ^ 2) *
        (3 / (2 * (2 - z) * (1 + z)) * Real.log (3 * c / (P - 2 * c))
          + 1 / (1 + z) ^ 2 - 2 / ((2 - z) * (1 + z))) := by
  dsimp only
  set P := 1 - a - b with hPdef
  have hPc : 0 < P + c := by rw [hPdef]; linarith
  have hPc_sub : 0 < P - c := by rw [hPdef]; nlinarith
  have hP2c : 0 < P - 2 * c := by rw [hPdef]; nlinarith
  have e1 : 2 - (5 * c - P) / (P + c) = 3 * (P - c) / (P + c) := by
    field_simp [hPc.ne']; ring
  have e2 : 1 + (5 * c - P) / (P + c) = 6 * c / (P + c) := by
    field_simp [hPc.ne']; ring
  rw [e1, e2]
  have h1 : 3 * (P - c) / (P + c) ≠ 0 := by positivity
  have h2 : 6 * c / (P + c) ≠ 0 := by positivity
  have h3 : 2 * P - 2 * c ≠ 0 := by nlinarith
  field_simp [ha.ne', hb.ne', hc.ne', hPc.ne', hPc_sub.ne', hP2c.ne', h1, h2, h3]
  ring

lemma l118tnB_ratio_eq {a b c : ℝ} (hP : 0 < 1 - a - b)
    (hc0 : (1 - a - b) / 5 ≤ c) (hc1 : c ≤ (1 - a - b) / 3) :
    (1 + (5 * c - (1 - a - b)) / ((1 - a - b) + c))
        / (1 - (5 * c - (1 - a - b)) / ((1 - a - b) + c))
      = 3 * c / ((1 - a - b) - 2 * c) := by
  set P := 1 - a - b with hPdef
  have hPpos : 0 < P := by rw [hPdef]; exact hP
  have hcpos : 0 < c := by nlinarith
  have hPc : 0 < P + c := by linarith
  have hP2c : 0 < P - 2 * c := by nlinarith
  have e1 : 1 + (5 * c - P) / (P + c) = 6 * c / (P + c) := by
    field_simp [hPc.ne']; ring
  have e2 : 1 - (5 * c - P) / (P + c) = 2 * (P - 2 * c) / (P + c) := by
    field_simp [hPc.ne']; ring
  rw [e1, e2]
  field_simp [hPc.ne', hP2c.ne']
  ring

lemma l118tnB_J_le_Gderiv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hP : 0 < 1 - a - b) (hc0 : (1 - a - b) / 5 ≤ c) (hc1 : c ≤ (1 - a - b) / 3) :
    ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c)
    ≤ 36 / (a * b * ((1 - a - b) + c) ^ 2) *
        ((3 / 2) * ((5 * c - (1 - a - b)) / ((1 - a - b) + c)) ^ 2
          - (2 / 3) * ((5 * c - (1 - a - b)) / ((1 - a - b) + c)) ^ 3) := by
  have hJe := l118tnB_J_eq_form ha hb hc hP hc0 hc1
  dsimp only at hJe
  rw [hJe]
  have hPc : 0 < (1 - a - b) + c := by linarith
  have hz0 : 0 ≤ (5 * c - (1 - a - b)) / ((1 - a - b) + c) := by
    apply div_nonneg <;> linarith
  have hz1 : (5 * c - (1 - a - b)) / ((1 - a - b) + c) ≤ 1 / 2 := by
    rw [div_le_iff₀ hPc]
    linarith
  have h := l118tnB_h_le_up hz0 hz1
  rw [l118tnB_ratio_eq hP hc0 hc1] at h
  have hfac : 0 ≤ 36 / (a * b * ((1 - a - b) + c) ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left h hfac

lemma l118tnB_J_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hP : 0 < 1 - a - b) (hc0 : (1 - a - b) / 5 ≤ c) (hc1 : c ≤ (1 - a - b) / 3) :
    0 ≤ ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c) := by
  rw [l118tnB_J_eq_form ha hb hc hP hc0 hc1]
  have hPc : 0 < (1 - a - b) + c := by linarith
  have hz0 : 0 ≤ (5 * c - (1 - a - b)) / ((1 - a - b) + c) := by
    apply div_nonneg <;> linarith
  have hz1 : (5 * c - (1 - a - b)) / ((1 - a - b) + c) ≤ 1 / 2 := by
    rw [div_le_iff₀ hPc]
    linarith
  have h := l118tnB_h_nonneg hz0 hz1
  rw [l118tnB_ratio_eq hP hc0 hc1] at h
  exact mul_nonneg (by positivity) h

lemma l118tnB_G_hasDerivAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < 1 - a - b)
    (hc0 : (1 - a - b) / 5 ≤ c) (hc1 : c ≤ (1 - a - b) / 3) :
    HasDerivAt (fun x : ℝ => 6 / (a * b * (1 - a - b)) *
        (((5 * x - (1 - a - b)) / ((1 - a - b) + x)) ^ 3 / 2
          - (((5 * x - (1 - a - b)) / ((1 - a - b) + x)) ^ 4) / 6))
      (36 / (a * b * ((1 - a - b) + c) ^ 2) *
        ((3 / 2) * ((5 * c - (1 - a - b)) / ((1 - a - b) + c)) ^ 2
          - (2 / 3) * ((5 * c - (1 - a - b)) / ((1 - a - b) + c)) ^ 3)) c := by
  set P := 1 - a - b with hPdef
  have hPpos : 0 < P := by rw [hPdef]; exact hP
  have hPc : 0 < P + c := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 5 * x - P) 5 c := by
    simpa using ((hasDerivAt_id c).const_mul (5 : ℝ)).sub_const P
  have hden : HasDerivAt (fun x : ℝ => P + x) 1 c := by
    simpa using (hasDerivAt_id c).const_add P
  have hz : HasDerivAt (fun x : ℝ => (5 * x - P) / (P + x)) (6 * P / (P + c) ^ 2) c := by
    have h := hnum.div hden hPc.ne'
    convert h using 1
    field_simp [hPc.ne']
    ring
  have hH : HasDerivAt (fun z : ℝ => z ^ 3 / 2 - z ^ 4 / 6)
      ((3 / 2) * ((5 * c - P) / (P + c)) ^ 2 - (2 / 3) * ((5 * c - P) / (P + c)) ^ 3)
      ((5 * c - P) / (P + c)) := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * ((5 * c - P) / (P + c)) ^ 2)
        ((5 * c - P) / (P + c)) := by
      simpa using hasDerivAt_pow 3 ((5 * c - P) / (P + c))
    have h2 : HasDerivAt (fun z : ℝ => z ^ 4) (4 * ((5 * c - P) / (P + c)) ^ 3)
        ((5 * c - P) / (P + c)) := by
      simpa using hasDerivAt_pow 4 ((5 * c - P) / (P + c))
    convert (h1.div_const 2).sub (h2.div_const 6) using 1 <;> ring
  have hcomp := hH.comp c hz
  have hmul := hcomp.const_mul (6 / (a * b * P))
  convert hmul using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha.ne', hb.ne', hPpos.ne', hPc.ne']
    ring

lemma l118tnB_integral_c_le {a b c1 : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < 1 - a - b)
    (hc0 : (1 - a - b) / 5 ≤ c1) (hc1 : c1 ≤ (1 - a - b) / 3) :
    (∫ c in ((1 - a - b) / 5)..c1,
        ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c))
    ≤ 6 / (a * b * (1 - a - b)) *
        (((5 * c1 - (1 - a - b)) / ((1 - a - b) + c1)) ^ 3 / 2
          - (((5 * c1 - (1 - a - b)) / ((1 - a - b) + c1)) ^ 4) / 6) := by
  set P := 1 - a - b with hPdef
  have hPpos : 0 < P := by rw [hPdef]; exact hP
  have hc01 : P / 5 ≤ c1 := by rw [hPdef]; exact hc0
  have hc13 : c1 ≤ P / 3 := by rw [hPdef]; exact hc1
  have hzcont : ContinuousOn (fun x : ℝ => (5 * x - P) / (P + x)) (Set.Icc (P / 5) c1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    linarith [hx.1]
  have hpoly : ContinuousOn (fun x : ℝ => (3 / 2 : ℝ) * ((5 * x - P) / (P + x)) ^ 2
      - (2 / 3 : ℝ) * ((5 * x - P) / (P + x)) ^ 3) (Set.Icc (P / 5) c1) := by
    exact (continuousOn_const.mul (hzcont.pow 2)).sub (continuousOn_const.mul (hzcont.pow 3))
  have hGcont : ContinuousOn (fun x : ℝ => 36 / (a * b * (P + x) ^ 2) *
      ((3 / 2) * ((5 * x - P) / (P + x)) ^ 2 - (2 / 3) * ((5 * x - P) / (P + x)) ^ 3))
      (Set.Icc (P / 5) c1) := by
    apply ContinuousOn.mul _ hpoly
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have : 0 < P := hPpos
    have hx0 : 0 ≤ x := by linarith [hx.1]
    positivity
  have hIntG : MeasureTheory.IntegrableOn (fun x : ℝ => 36 / (a * b * (P + x) ^ 2) *
      ((3 / 2) * ((5 * x - P) / (P + x)) ^ 2 - (2 / 3) * ((5 * x - P) / (P + x)) ^ 3))
      (Set.Ioc (P / 5) c1) MeasureTheory.volume :=
    hGcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hGcont_u : ContinuousOn (fun x : ℝ => 36 / (a * b * (P + x) ^ 2) *
      ((3 / 2) * ((5 * x - P) / (P + x)) ^ 2 - (2 / 3) * ((5 * x - P) / (P + x)) ^ 3))
      (Set.uIcc (P / 5) c1) := by
    rw [Set.uIcc_of_le hc01]
    exact hGcont
  rw [intervalIntegral.integral_of_le hc01]
  have hmono : (∫ c in Set.Ioc (P / 5) c1,
        ((3 / (P - c)) * Real.log (3 * c / (P - 2 * c)) + 1 / c - 4 / (P - c)) / (a * b * c))
      ≤ ∫ c in Set.Ioc (P / 5) c1,
        36 / (a * b * (P + c) ^ 2) *
          ((3 / 2) * ((5 * c - P) / (P + c)) ^ 2 - (2 / 3) * ((5 * c - P) / (P + c)) ^ 3) := by
    apply MeasureTheory.setIntegral_mono_of_nonneg
    · intro c hc
      have hc0' : P / 5 ≤ c := le_of_lt hc.1
      have hc1' : c ≤ P / 3 := le_trans hc.2 hc13
      have hcpos : 0 < c := by linarith
      have h := l118tnB_J_nonneg ha hb hcpos (by rw [← hPdef]; exact hPpos)
        (by rw [← hPdef]; exact hc0') (by rw [← hPdef]; exact hc1')
      simpa only [hPdef] using h
    · intro c hc
      have hc0' : P / 5 ≤ c := le_of_lt hc.1
      have hc1' : c ≤ P / 3 := le_trans hc.2 hc13
      have hcpos : 0 < c := by linarith
      have h := l118tnB_J_le_Gderiv ha hb hcpos (by rw [← hPdef]; exact hPpos)
        (by rw [← hPdef]; exact hc0') (by rw [← hPdef]; exact hc1')
      simpa only [hPdef] using h
    · exact hIntG
  refine hmono.trans ?_
  have hderiv : ∀ x ∈ Set.uIcc (P / 5) c1, HasDerivAt (fun y : ℝ => 6 / (a * b * P) *
      (((5 * y - P) / (P + y)) ^ 3 / 2 - (((5 * y - P) / (P + y)) ^ 4) / 6))
      (36 / (a * b * (P + x) ^ 2) *
        ((3 / 2) * ((5 * x - P) / (P + x)) ^ 2 - (2 / 3) * ((5 * x - P) / (P + x)) ^ 3)) x := by
    intro x hx
    rw [Set.uIcc_of_le hc01] at hx
    have h := l118tnB_G_hasDerivAt (a := a) (b := b) (c := x) ha hb
      (by rw [← hPdef]; exact hPpos)
      (by rw [← hPdef]; linarith [hx.1]) (by rw [← hPdef]; linarith [hx.2])
    simpa only [hPdef] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hGcont_u.intervalIntegrable
  rw [intervalIntegral.integral_of_le hc01] at hFTC
  rw [hFTC]
  have hzero : (5 * (P / 5) - P) / (P + P / 5) = 0 := by
    have : 5 * (P / 5) - P = 0 := by ring
    rw [this]; simp
  simp [hzero]

lemma l118tnB_chord_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    1 / ((1 + z) * (5 - z)) ≤ 1 / 5 - 14 * z / 135 := by
  have hd : 0 < (1 + z) * (5 - z) := by nlinarith
  rw [div_le_iff₀ hd]
  have hfac : (1 / 5 - 14 * z / 135) * ((1 + z) * (5 - z)) - 1
      = z * (1 - 2 * z) * (38 - 7 * z) / 135 := by ring
  have hpos : 0 ≤ z * (1 - 2 * z) * (38 - 7 * z) / 135 := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg hz0 (by linarith)) (by linarith)
    · norm_num
  linarith

lemma l118tnB_Hup_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3) :
    0 ≤ z ^ 3 / 2 - z ^ 4 / 6 := by
  have h : z ^ 3 / 2 - z ^ 4 / 6 = z ^ 3 * (3 - z) / 6 := by ring
  rw [h]
  apply div_nonneg
  · nlinarith [pow_nonneg hz0 3]
  · norm_num

lemma l118tnB_Hup_half : (1 / 2 : ℝ) ^ 3 / 2 - (1 / 2 : ℝ) ^ 4 / 6 = 5 / 96 := by norm_num

lemma l118tnB_Q_half : (1 / 2 : ℝ) ^ 4 / 40 - 23 * (1 / 2 : ℝ) ^ 5 / 1350
    + 7 * (1 / 2 : ℝ) ^ 6 / 2430 = 209 / 194400 := by norm_num

lemma l118tnB_Q_hasDerivAt (z : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 4 / 40 - 23 * t ^ 5 / 1350 + 7 * t ^ 6 / 2430)
      (z ^ 3 / 10 - 23 * z ^ 4 / 270 + 7 * z ^ 5 / 405) z := by
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * z ^ 3) z := by simpa using hasDerivAt_pow 4 z
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * z ^ 4) z := by simpa using hasDerivAt_pow 5 z
  have h6 : HasDerivAt (fun t : ℝ => t ^ 6) (6 * z ^ 5) z := by simpa using hasDerivAt_pow 6 z
  convert ((h4.div_const 40).sub (h5.const_mul (23 / 1350))).add (h6.const_mul (7 / 2430)) using 1
  · funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · ring_nf

lemma l118tnB_c_int_le_b {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < 1 - a - b)
    (hb0 : (1 - a) / 6 ≤ b) (hb1 : b ≤ (1 - a) / 4) :
    (∫ c in (1 - a - b) / 5..b,
        ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c))
    ≤ 216 / (a * (1 - a) ^ 2) *
        (((6 * b + a - 1) / (1 - a)) ^ 3 / 10
          - 23 * (((6 * b + a - 1) / (1 - a)) ^ 4) / 270
          + 7 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 405) := by
  have hc0 : (1 - a - b) / 5 ≤ b := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5)]
    linarith
  have hc1 : b ≤ (1 - a - b) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    linarith
  have hle := l118tnB_integral_c_le ha hb hP hc0 hc1
  refine hle.trans ?_
  have h1a : 0 < 1 - a := by nlinarith
  have hzb : (5 * b - (1 - a - b)) / ((1 - a - b) + b) = (6 * b + a - 1) / (1 - a) := by
    have hden : (1 - a - b) + b = 1 - a := by ring
    rw [hden]
    ring_nf
  rw [hzb]
  set z := (6 * b + a - 1) / (1 - a) with hzdef
  have hz0 : 0 ≤ z := by
    rw [hzdef]
    apply div_nonneg
    · nlinarith
    · linarith
  have hz1 : z ≤ 1 / 2 := by
    rw [hzdef, div_le_iff₀ h1a]
    linarith
  have hchord := l118tnB_chord_bound hz0 hz1
  have hH : 0 ≤ z ^ 3 / 2 - z ^ 4 / 6 := l118tnB_Hup_nonneg hz0 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hchord hH
  have hRe : (z ^ 3 / 2 - z ^ 4 / 6) * (1 / ((1 + z) * (5 - z)))
      = (z ^ 3 / 2 - z ^ 4 / 6) / ((1 + z) * (5 - z)) := by ring
  have hR : (z ^ 3 / 2 - z ^ 4 / 6) * (1 / 5 - 14 * z / 135)
      = z ^ 3 / 10 - 23 * z ^ 4 / 270 + 7 * z ^ 5 / 405 := by ring
  rw [hRe, hR] at hmul
  have hprod : (1 + z) * (5 - z) = 36 * b * (1 - a - b) / (1 - a) ^ 2 := by
    rw [hzdef]
    field_simp [h1a.ne']
    ring
  have hfac : 6 / (a * b * (1 - a - b)) * (z ^ 3 / 2 - z ^ 4 / 6)
      = 216 / (a * (1 - a) ^ 2) * ((z ^ 3 / 2 - z ^ 4 / 6) / ((1 + z) * (5 - z))) := by
    rw [hprod]
    field_simp [ha.ne', hb.ne', hP.ne', h1a.ne']
    ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

lemma l118tnB_c_int_le_P3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < 1 - a - b)
    (hb0 : (1 - a) / 4 ≤ b) (hb1 : b ≤ a) :
    (∫ c in (1 - a - b) / 5..(1 - a - b) / 3,
        ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c))
    ≤ 5 / (16 * a * b * (1 - a - b)) := by
  have hPpos : 0 < 1 - a - b := hP
  have hc0 : (1 - a - b) / 5 ≤ (1 - a - b) / 3 := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 3)]
    linarith
  have hle := l118tnB_integral_c_le ha hb hP hc0 le_rfl
  refine hle.trans ?_
  have hz : (5 * ((1 - a - b) / 3) - (1 - a - b)) / ((1 - a - b) + (1 - a - b) / 3) = 1 / 2 := by
    have hPne : (1 - a - b) ≠ 0 := by linarith
    field_simp [hPne]
    ring
  rw [hz, l118tnB_Hup_half]
  field_simp
  norm_num

lemma l118tnB_H1_continuousOn (a : ℝ) (ha : 0 < a) (h1a : 0 < 1 - a) (l u : ℝ) :
    ContinuousOn (fun b : ℝ => 216 / (a * (1 - a) ^ 2) *
      (((6 * b + a - 1) / (1 - a)) ^ 3 / 10
        - 23 * (((6 * b + a - 1) / (1 - a)) ^ 4) / 270
        + 7 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 405)) (Set.Icc l u) := by
  apply ContinuousOn.mul continuousOn_const
  have hz : ContinuousOn (fun b : ℝ => (6 * b + a - 1) / (1 - a)) (Set.Icc l u) := by
    apply ContinuousOn.div (by fun_prop) continuousOn_const
    intro b hb
    exact h1a.ne'
  have h3 : ContinuousOn (fun b : ℝ => ((6 * b + a - 1) / (1 - a)) ^ 3) (Set.Icc l u) := hz.pow 3
  have h4 : ContinuousOn (fun b : ℝ => ((6 * b + a - 1) / (1 - a)) ^ 4) (Set.Icc l u) := hz.pow 4
  have h5 : ContinuousOn (fun b : ℝ => ((6 * b + a - 1) / (1 - a)) ^ 5) (Set.Icc l u) := hz.pow 5
  have h : ContinuousOn (fun b : ℝ => ((6 * b + a - 1) / (1 - a)) ^ 3 * (1 / 10)
        - ((6 * b + a - 1) / (1 - a)) ^ 4 * (23 / 270)
        + ((6 * b + a - 1) / (1 - a)) ^ 5 * (7 / 405)) (Set.Icc l u) :=
    ((h3.mul continuousOn_const).sub (h4.mul continuousOn_const)).add (h5.mul continuousOn_const)
  convert h using 1
  ext b
  ring

lemma l118tnB_H2_continuousOn {a l u : ℝ} (ha : 0 < a) (h1a : 0 < 1 - a)
    (hl : 0 < l) (hu : u < 1 - a) :
    ContinuousOn (fun b : ℝ => 5 / (16 * a * b * (1 - a - b))) (Set.Icc l u) := by
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro b hb
  have hb1 : 0 < b := lt_of_lt_of_le hl hb.1
  have hb2 : 0 < 1 - a - b := by linarith [hb.2]
  positivity

lemma l118tnB_G1_hasDerivAt {a b : ℝ} (ha : 0 < a) (h1a : 0 < 1 - a) :
    HasDerivAt (fun b : ℝ => 36 / (a * (1 - a)) *
      (((6 * b + a - 1) / (1 - a)) ^ 4 / 40
        - 23 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 1350
        + 7 * (((6 * b + a - 1) / (1 - a)) ^ 6) / 2430))
      (216 / (a * (1 - a) ^ 2) *
        (((6 * b + a - 1) / (1 - a)) ^ 3 / 10
          - 23 * (((6 * b + a - 1) / (1 - a)) ^ 4) / 270
          + 7 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 405)) b := by
  have hz : HasDerivAt (fun b : ℝ => (6 * b + a - 1) / (1 - a)) (6 / (1 - a)) b := by
    have h1 : HasDerivAt (fun b : ℝ => 6 * b + a - 1) 6 b := by
      simpa using ((hasDerivAt_id b).const_mul (6 : ℝ)).add_const (a - 1)
    have h := h1.div_const (1 - a)
    convert h using 1
  have hQ := (l118tnB_Q_hasDerivAt ((6 * b + a - 1) / (1 - a))).comp b hz
  have hmul := hQ.const_mul (36 / (a * (1 - a)))
  convert hmul using 1
  · funext x
    simp only [Function.comp]
  · field_simp [ha.ne', h1a.ne']
    ring

lemma l118tnB_G2_hasDerivAt {a b : ℝ} (ha : 0 < a) (h1a : 0 < 1 - a) (hb : 0 < b)
    (hP : 0 < 1 - a - b) :
    HasDerivAt (fun b : ℝ => 5 / (16 * a * (1 - a)) * (Real.log b - Real.log (1 - a - b)))
      (5 / (16 * a * b * (1 - a - b))) b := by
  have hlog1 : HasDerivAt Real.log (1 / b) b := by
    simpa [one_div] using Real.hasDerivAt_log hb.ne'
  have hsub : HasDerivAt (fun b : ℝ => 1 - a - b) (-1) b := by
    simpa using (hasDerivAt_id b).const_sub (1 - a)
  have hlog2 := hsub.log hP.ne'
  have h := (hlog1.sub hlog2).const_mul (5 / (16 * a * (1 - a)))
  convert h using 1
  field_simp [ha.ne', h1a.ne', hb.ne', hP.ne']
  ring

lemma l118tnB_H1_H2_at_b0 {a : ℝ} (ha : 0 < a) (h1a : 0 < 1 - a) :
    216 / (a * (1 - a) ^ 2) *
        (((6 * ((1 - a) / 4) + a - 1) / (1 - a)) ^ 3 / 10
          - 23 * (((6 * ((1 - a) / 4) + a - 1) / (1 - a)) ^ 4) / 270
          + 7 * (((6 * ((1 - a) / 4) + a - 1) / (1 - a)) ^ 5) / 405)
      = 5 / (16 * a * ((1 - a) / 4) * (1 - a - (1 - a) / 4)) := by
  have hz : (6 * ((1 - a) / 4) + a - 1) / (1 - a) = 1 / 2 := by
    field_simp [h1a.ne']; ring
  rw [hz]
  field_simp [ha.ne', h1a.ne']
  norm_num

lemma l118tnB_integral_b_le {a : ℝ} (ha0 : 1 / 7 ≤ a) (ha1 : a ≤ 1 / 3) :
    (∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c))
    ≤ if a ≤ 1 / 5 then
        36 / (a * (1 - a)) *
          (((7 * a - 1) / (1 - a)) ^ 4 / 40
            - 23 * (((7 * a - 1) / (1 - a)) ^ 5) / 1350
            + 7 * (((7 * a - 1) / (1 - a)) ^ 6) / 2430)
      else
        36 / (a * (1 - a)) * (209 / 194400)
          + 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a)) := by
  have ha : 0 < a := by linarith
  have h1a : 0 < 1 - a := by linarith
  set b_lo := (1 - a) / 6 with hblo
  set b0 := (1 - a) / 4 with hb0def
  have hblo_le_b0 : b_lo ≤ b0 := by rw [hblo, hb0def]; linarith
  have hblo_le_a : b_lo ≤ a := by rw [hblo]; linarith
  have hb0_pos : 0 < b0 := by rw [hb0def]; linarith
  let J : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c)
  let C : ℝ → ℝ := fun b => ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3), J a b c
  let H1 : ℝ → ℝ := fun b => 216 / (a * (1 - a) ^ 2) *
        (((6 * b + a - 1) / (1 - a)) ^ 3 / 10
          - 23 * (((6 * b + a - 1) / (1 - a)) ^ 4) / 270
          + 7 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 405)
  let H2 : ℝ → ℝ := fun b => 5 / (16 * a * b * (1 - a - b))
  let H : ℝ → ℝ := fun b => if b ≤ (1 - a) / 4 then H1 b else H2 b
  have hC_nonneg : ∀ b ∈ Set.Ioc b_lo a, 0 ≤ C b := by
    intro b hb
    have hb_gt : b_lo < b := hb.1
    have hb_le : b ≤ a := hb.2
    have hbpos : 0 < b := by rw [hblo] at hb_gt; linarith
    have hPpos : 0 < 1 - a - b := by rw [hblo] at hb_gt; linarith
    have hlo : (1 - a - b) / 5 ≤ min b ((1 - a - b) / 3) := by
      apply le_min
      · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5)]
        rw [hblo] at hb_gt
        linarith
      · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 3)]
        linarith
    have hint := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hlo (f := fun c => J a b c) ?_
    · simpa [C] using hint
    · intro c hc
      have hc_lo : (1 - a - b) / 5 ≤ c := hc.1
      have hc_hi : c ≤ (1 - a - b) / 3 := le_trans hc.2 (min_le_right _ _)
      have hcpos : 0 < c := by
        have : 0 < (1 - a - b) / 5 := by positivity
        linarith
      exact l118tnB_J_nonneg ha hbpos hcpos hPpos hc_lo hc_hi
  have hC_le_H : ∀ b ∈ Set.Ioc b_lo a, C b ≤ H b := by
    intro b hb
    have hb_gt : b_lo < b := hb.1
    have hb_le : b ≤ a := hb.2
    have hbpos : 0 < b := by rw [hblo] at hb_gt; linarith
    have hPpos : 0 < 1 - a - b := by rw [hblo] at hb_gt; linarith
    have hb_ge : (1 - a) / 6 ≤ b := by rw [hblo] at hb_gt; exact hb_gt.le
    by_cases hle : b ≤ (1 - a) / 4
    · have hmin : min b ((1 - a - b) / 3) = b := by
        apply min_eq_left
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
        linarith
      have h := l118tnB_c_int_le_b ha hbpos hPpos hb_ge hle
      have hCeq : C b = ∫ c in (1 - a - b) / 5..b, J a b c := by
        simp [C, hmin]
      have hHeq : H b = H1 b := by simp [H, H1, hle]
      rw [hCeq, hHeq]
      exact h
    · push_neg at hle
      have hmin : min b ((1 - a - b) / 3) = (1 - a - b) / 3 := by
        apply min_eq_right
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
        linarith
      have h := l118tnB_c_int_le_P3 ha hbpos hPpos (le_of_lt hle) hb_le
      have hCeq : C b = ∫ c in (1 - a - b) / 5..(1 - a - b) / 3, J a b c := by
        simp [C, hmin]
      have hHeq : H b = H2 b := by simp [H, H2, if_neg (not_le.mpr hle)]
      rw [hCeq, hHeq]
      exact h
  have hH_int : MeasureTheory.IntegrableOn H (Set.Ioc b_lo a) MeasureTheory.volume := by
    by_cases hcase : a ≤ 1 / 5
    · have hb0a : a ≤ b0 := by rw [hb0def]; linarith
      have hcont := l118tnB_H1_continuousOn a ha h1a b_lo a
      have hint1 : MeasureTheory.IntegrableOn H1 (Set.Ioc b_lo a) MeasureTheory.volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      apply MeasureTheory.IntegrableOn.congr_fun hint1 _ measurableSet_Ioc
      intro b hb
      have hle : b ≤ (1 - a) / 4 := by rw [← hb0def]; exact le_trans hb.2 hb0a
      simp [H, H1, hle]
    · have ha_ge : 1 / 5 ≤ a := le_of_not_ge hcase
      have hb0_le_a : b0 ≤ a := by rw [hb0def]; linarith
      have hunion : Set.Ioc b_lo b0 ∪ Set.Ioc b0 a = Set.Ioc b_lo a := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          by_cases h : x ≤ b0
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨lt_of_not_ge h, h2⟩
      rw [← hunion]
      apply MeasureTheory.IntegrableOn.union
      · have hcont1 := l118tnB_H1_continuousOn a ha h1a b_lo b0
        have hint1 : MeasureTheory.IntegrableOn H1 (Set.Ioc b_lo b0) MeasureTheory.volume :=
          hcont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        apply MeasureTheory.IntegrableOn.congr_fun hint1 _ measurableSet_Ioc
        intro b hb
        have hle : b ≤ (1 - a) / 4 := by rw [← hb0def]; exact hb.2
        simp [H, H1, hle]
      · have hcont2 := l118tnB_H2_continuousOn (a := a) (l := b0) (u := a) ha h1a hb0_pos (by linarith)
        have hint2 : MeasureTheory.IntegrableOn H2 (Set.Ioc b0 a) MeasureTheory.volume :=
          hcont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        apply MeasureTheory.IntegrableOn.congr_fun hint2 _ measurableSet_Ioc
        intro b hb
        have hnb : ¬ b ≤ (1 - a) / 4 := by rw [← hb0def]; exact not_le.mpr hb.1
        simp [H, H2, hnb]
  have hLHS : (∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c))
      = ∫ b in Set.Ioc b_lo a, C b := by
    rw [← hblo]
    exact intervalIntegral.integral_of_le hblo_le_a
  rw [hLHS]
  refine (MeasureTheory.setIntegral_mono_of_nonneg hC_nonneg hC_le_H hH_int).trans ?_
  by_cases hcase : a ≤ 1 / 5
  · rw [if_pos hcase]
    have hcongr : ∫ b in Set.Ioc b_lo a, H b = ∫ b in b_lo..a, H1 b := by
      rw [← intervalIntegral.integral_of_le hblo_le_a]
      apply intervalIntegral.integral_congr
      intro b hb
      rw [Set.uIcc_of_le hblo_le_a] at hb
      have hb_a : b ≤ a := hb.2
      have hle : b ≤ (1 - a) / 4 := by
        have : a ≤ (1 - a) / 4 := by linarith
        exact le_trans hb_a this
      simp [H, H1, hle]
    rw [hcongr]
    have hcont_u : ContinuousOn H1 (Set.uIcc b_lo a) := by
      rw [Set.uIcc_of_le hblo_le_a]
      exact l118tnB_H1_continuousOn a ha h1a b_lo a
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b : ℝ => 36 / (a * (1 - a)) *
        (((6 * b + a - 1) / (1 - a)) ^ 4 / 40
          - 23 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 1350
          + 7 * (((6 * b + a - 1) / (1 - a)) ^ 6) / 2430))
      (f' := H1)
      (fun x hx => l118tnB_G1_hasDerivAt (a := a) (b := x) ha h1a)
      hcont_u.intervalIntegrable
    rw [hFTC]
    have hzlo : (6 * b_lo + a - 1) / (1 - a) = 0 := by
      rw [hblo]; field_simp [h1a.ne']; ring
    have hza : (6 * a + a - 1) / (1 - a) = (7 * a - 1) / (1 - a) := by ring
    rw [hzlo, hza]
    norm_num
  · rw [if_neg hcase]
    have ha_ge : 1 / 5 ≤ a := le_of_not_ge hcase
    have hb0_le_a : b0 ≤ a := by rw [hb0def]; linarith
    have hint_left : IntervalIntegrable H MeasureTheory.volume b_lo b0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hblo_le_b0).mpr
        (hH_int.mono_set (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
    have hint_right : IntervalIntegrable H MeasureTheory.volume b0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0_le_a).mpr
        (hH_int.mono_set (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
    rw [← intervalIntegral.integral_of_le hblo_le_a]
    rw [← hadd]
    have hcongr1 : ∫ b in b_lo..b0, H b = ∫ b in b_lo..b0, H1 b := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [Set.uIcc_of_le hblo_le_b0] at hb
      have hle : b ≤ (1 - a) / 4 := by rw [← hb0def]; exact hb.2
      simp [H, H1, hle]
    have hcongr2 : ∫ b in b0..a, H b = ∫ b in b0..a, H2 b := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [Set.uIcc_of_le hb0_le_a] at hb
      by_cases hxb : b = b0
      · subst hxb
        have hle0 : b0 ≤ (1 - a) / 4 := by rw [hb0def]
        have hHb0 : H b0 = H1 b0 := by simp [H, H1, hle0]
        rw [hHb0]
        exact l118tnB_H1_H2_at_b0 ha h1a
      · have hxb_gt : b0 < b := lt_of_le_of_ne hb.1 (Ne.symm hxb)
        have hnb : ¬ b ≤ (1 - a) / 4 := by rw [← hb0def]; exact not_le.mpr hxb_gt
        simp [H, H2, hnb]
    rw [hcongr1, hcongr2]
    have hcont1_u : ContinuousOn H1 (Set.uIcc b_lo b0) := by
      rw [Set.uIcc_of_le hblo_le_b0]
      exact l118tnB_H1_continuousOn a ha h1a b_lo b0
    have hFTC1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b : ℝ => 36 / (a * (1 - a)) *
        (((6 * b + a - 1) / (1 - a)) ^ 4 / 40
          - 23 * (((6 * b + a - 1) / (1 - a)) ^ 5) / 1350
          + 7 * (((6 * b + a - 1) / (1 - a)) ^ 6) / 2430))
      (f' := H1)
      (fun x hx => l118tnB_G1_hasDerivAt (a := a) (b := x) ha h1a)
      hcont1_u.intervalIntegrable
    rw [hFTC1]
    have hcont2_u : ContinuousOn H2 (Set.uIcc b0 a) := by
      rw [Set.uIcc_of_le hb0_le_a]
      exact l118tnB_H2_continuousOn (a := a) (l := b0) (u := a) ha h1a hb0_pos (by linarith)
    have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b : ℝ => 5 / (16 * a * (1 - a)) * (Real.log b - Real.log (1 - a - b)))
      (f' := H2)
      (fun x hx => by
        rw [Set.uIcc_of_le hb0_le_a] at hx
        exact l118tnB_G2_hasDerivAt ha h1a (by linarith [hx.1]) (by linarith [hx.2]))
      hcont2_u.intervalIntegrable
    rw [hFTC2]
    have hzlo : (6 * b_lo + a - 1) / (1 - a) = 0 := by
      rw [hblo]; field_simp [h1a.ne']; ring
    have hzb0 : (6 * b0 + a - 1) / (1 - a) = 1 / 2 := by
      rw [hb0def]; field_simp [h1a.ne']; ring
    rw [hzlo, hzb0]
    norm_num
    have hb0_eq : b0 = (1 - a) / 4 := hb0def
    have hA : 1 - a - a = 1 - 2 * a := by ring
    rw [hA]
    have hlogdiff : (Real.log a - Real.log (1 - 2 * a))
        - (Real.log b0 - Real.log (1 - a - b0)) = Real.log (3 * a / (1 - 2 * a)) := by
      have h1 : 0 < a := ha
      have h2 : 0 < 1 - 2 * a := by linarith
      have h3 : 0 < b0 := hb0_pos
      have h4 : 0 < 1 - a - b0 := by rw [hb0def]; linarith
      have h5 : 0 < 3 * a / (1 - 2 * a) := by positivity
      rw [← Real.log_div h1.ne' h2.ne', ← Real.log_div h3.ne' h4.ne', ← Real.log_div (by positivity) (by positivity)]
      congr 1
      rw [hb0def]; field_simp; ring
    rw [← hlogdiff]
    apply le_of_eq
    ring

lemma l118tnB_log_ratio_deriv {x : ℝ} (hx : 0 < x) (hx2 : 0 < 1 - 2 * x) :
    HasDerivAt (fun x : ℝ => Real.log (3 * x / (1 - 2 * x))) (1 / (x * (1 - 2 * x))) x := by
  have hnum : HasDerivAt (fun x : ℝ => 3 * x) 3 x := by
    simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    convert h using 1
    · ext y; simp
    · ring
  have hq : HasDerivAt (fun x : ℝ => 3 * x / (1 - 2 * x)) (3 / (1 - 2 * x) ^ 2) x := by
    have h := hnum.div hden hx2.ne'
    convert h using 1
    field_simp [hx2.ne']
    ring
  have hpos : 3 * x / (1 - 2 * x) ≠ 0 := by positivity
  have hlog := hq.log hpos
  convert hlog using 1
  field_simp [hx.ne', hx2.ne']

lemma l118tnB_f_le_line {a : ℝ} (ha0 : 1 / 5 ≤ a) (ha1 : a ≤ 1 / 3) :
    Real.log (3 * a / (1 - 2 * a)) ≤ (25 / 3) * (a - 1 / 5) := by
  let h : ℝ → ℝ := fun x => (25 / 3) * (x - 1 / 5) - Real.log (3 * x / (1 - 2 * x))
  have hderiv : ∀ x ∈ Set.Ioo (1 / 5 : ℝ) (1 / 3),
      HasDerivAt h (25 / 3 - 1 / (x * (1 - 2 * x))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => (25 / 3) * (x - 1 / 5)) (25 / 3) x := by
      have := ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)).const_mul (25 / 3 : ℝ)
      convert this using 1
      · ext y; simp
      · ring
    have h2 := l118tnB_log_ratio_deriv hx0 hx2
    exact h1.sub h2
  have hcont1 : ContinuousOn h (Set.Icc (1 / 5 : ℝ) (1 / 4)) := by
    apply ContinuousOn.sub
    · exact (continuous_const.mul ((continuous_id.sub continuous_const))).continuousOn
    · apply ContinuousOn.log _ _
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx; linarith [hx.2]
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
        positivity
  have hmono : MonotoneOn h (Set.Icc (1 / 5 : ℝ) (1 / 4)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont1
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
      have hprod : 3 / 25 ≤ x * (1 - 2 * x) := by
        have heq : x * (1 - 2 * x) - 3 / 25 = -2 * (x - 1 / 5) * (x - 3 / 10) := by ring
        have h1 : 0 ≤ x - 1 / 5 := by linarith [hx.1]
        have h2 : x - 3 / 10 ≤ 0 := by linarith [hx.2]
        nlinarith
      have hinv : 1 / (x * (1 - 2 * x)) ≤ 25 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 3)]
        nlinarith
      linarith
  have h_nonneg_left : ∀ x ∈ Set.Icc (1 / 5 : ℝ) (1 / 4), 0 ≤ h x := by
    intro x hx
    have hle := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
    have h0 : h (1 / 5) = 0 := by
      simp only [h]
      norm_num
    linarith
  have hcont2 : ContinuousOn h (Set.Icc (1 / 4 : ℝ) (1 / 3)) := by
    apply ContinuousOn.sub
    · exact (continuous_const.mul ((continuous_id.sub continuous_const))).continuousOn
    · apply ContinuousOn.log _ _
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx; linarith [hx.2]
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
        positivity
  have hderiv2 : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3),
      HasDerivAt (fun x : ℝ => 25 / 3 - 1 / (x * (1 - 2 * x)))
        (-(4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
    have hq : HasDerivAt (fun x : ℝ => x * (1 - 2 * x)) (1 - 4 * x) x := by
      have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ)))
      convert h using 1
      · ext y; simp
      · simp; ring
    have hqpos : x * (1 - 2 * x) ≠ 0 := by positivity
    have hinv := (hq.inv hqpos).const_sub (25 / 3)
    convert hinv using 1
    · ext y; simp
    · field_simp [hx0.ne', hx2.ne']
      ring
  have hconc : ConcaveOn ℝ (Set.Icc (1 / 4 : ℝ) (1 / 3)) h := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont2
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv2 x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
      have hden : 0 < x ^ 2 * (1 - 2 * x) ^ 2 := by positivity
      have hnum : 0 ≤ 4 * x - 1 := by linarith [hx.1]
      have hnn : 0 ≤ (4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2) := div_nonneg hnum hden.le
      have heq : -(4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2)
          = -((4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2)) := by ring
      rw [heq]
      linarith
  by_cases hcase : a ≤ 1 / 4
  · have hleft := h_nonneg_left a ⟨ha0, hcase⟩
    simpa only [h, sub_nonneg] using hleft
  · have ha_ge : 1 / 4 ≤ a := le_of_lt (lt_of_not_ge hcase)
    have hmin := hconc.min_le_of_mem_Icc (x := 1 / 4) (y := 1 / 3) (z := a)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨ha_ge, ha1⟩
    have hquarter : 0 ≤ h (1 / 4) := by
      simp only [h]
      have hlog := l118tnB_log_three_halves_le
      have hratio : 3 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4)) = 3 / 2 := by norm_num
      rw [hratio]
      linarith
    have hthird : 0 ≤ h (1 / 3) := by
      simp only [h]
      have hlog := l118tnB_log_three_le
      have hratio : 3 * (1 / 3 : ℝ) / (1 - 2 * (1 / 3)) = 3 := by norm_num
      rw [hratio]
      linarith
    have hmin0 : 0 ≤ min (h (1 / 4)) (h (1 / 3)) := le_min hquarter hthird
    have hnonneg : 0 ≤ h a := le_trans hmin0 hmin
    simpa only [h, sub_nonneg] using hnonneg

lemma l118tnB_P_hasDerivAt (z : ℝ) (hz : 0 < 1 + z) :
    HasDerivAt (fun z : ℝ => 7 * z ^ 6 / 405 - 484 * z ^ 5 / 3375 + 2183 * z ^ 4 / 5400
        - 2183 * z ^ 3 / 4050 + 2183 * z ^ 2 / 2700 - 2183 * z / 1350
        + 2183 / 1350 * Real.log (1 + z))
      (36 * (z ^ 4 / 40 - 23 * z ^ 5 / 1350 + 7 * z ^ 6 / 2430) / (1 + z)) z := by
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + z)) z := by
    have h := ((hasDerivAt_id z).const_add (1 : ℝ)).log hz.ne'
    convert h using 1
    · ext y; simp
    · simp
  have h6 : HasDerivAt (fun z : ℝ => z^6) (6*z^5) z := by simpa using hasDerivAt_pow 6 z
  have h5 : HasDerivAt (fun z : ℝ => z^5) (5*z^4) z := by simpa using hasDerivAt_pow 5 z
  have h4 : HasDerivAt (fun z : ℝ => z^4) (4*z^3) z := by simpa using hasDerivAt_pow 4 z
  have h3 : HasDerivAt (fun z : ℝ => z^3) (3*z^2) z := by simpa using hasDerivAt_pow 3 z
  have h2 : HasDerivAt (fun z : ℝ => z^2) (2*z) z := by simpa using hasDerivAt_pow 2 z
  have h1 : HasDerivAt (fun z : ℝ => z) 1 z := hasDerivAt_id z
  have hp := (((((h6.const_mul (7/405)).sub (h5.const_mul (484/3375))).add (h4.const_mul (2183/5400))).sub (h3.const_mul (2183/4050))).add (h2.const_mul (2183/2700))).sub (h1.const_mul (2183/1350))
  have htot := hp.add (hlog.const_mul (2183/1350))
  convert htot using 1
  · funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · field_simp [hz.ne']
    ring

lemma l118tnB_Phi1_continuousOn :
    ContinuousOn (fun a : ℝ => 36 / (a * (1 - a)) *
      (((7 * a - 1) / (1 - a)) ^ 4 / 40
        - 23 * (((7 * a - 1) / (1 - a)) ^ 5) / 1350
        + 7 * (((7 * a - 1) / (1 - a)) ^ 6) / 2430)) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := by
  have hz : ContinuousOn (fun a : ℝ => (7 * a - 1) / (1 - a)) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    linarith [hx.2]
  have h4 : ContinuousOn (fun a : ℝ => ((7 * a - 1) / (1 - a)) ^ 4) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := hz.pow 4
  have h5 : ContinuousOn (fun a : ℝ => ((7 * a - 1) / (1 - a)) ^ 5) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := hz.pow 5
  have h6 : ContinuousOn (fun a : ℝ => ((7 * a - 1) / (1 - a)) ^ 6) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := hz.pow 6
  have hpoly : ContinuousOn (fun a : ℝ => ((7 * a - 1) / (1 - a)) ^ 4 * (1 / 40)
        - ((7 * a - 1) / (1 - a)) ^ 5 * (23 / 1350)
        + ((7 * a - 1) / (1 - a)) ^ 6 * (7 / 2430)) (Set.Icc (1 / 7 : ℝ) (1 / 5)) :=
    ((h4.mul continuousOn_const).sub (h5.mul continuousOn_const)).add (h6.mul continuousOn_const)
  have hpre : ContinuousOn (fun a : ℝ => 36 / (a * (1 - a))) (Set.Icc (1 / 7 : ℝ) (1 / 5)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  apply ContinuousOn.mul hpre
  convert hpoly using 1
  ext a
  ring

lemma l118tnB_Phi2_continuousOn :
    ContinuousOn (fun a : ℝ => 36 / (a * (1 - a)) * (209 / 194400)
      + 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
  have hpre : ContinuousOn (fun a : ℝ => 36 / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hpre2 : ContinuousOn (fun a : ℝ => 5 / (16 * a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hlog : ContinuousOn (fun a : ℝ => Real.log (3 * a / (1 - 2 * a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
    apply ContinuousOn.log _ _
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; linarith [hx.2]
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : 0 < 1 - 2 * x := by linarith [hx.2]
      positivity
  exact (hpre.mul continuousOn_const).add (hpre2.mul hlog)

lemma l118tnB_Psi_continuousOn :
    ContinuousOn (fun a : ℝ => 36 / (a * (1 - a)) * (209 / 194400)
      + (125 / 48) * ((a - 1 / 5) / (a * (1 - a)))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
  have hpre : ContinuousOn (fun a : ℝ => 36 / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hrat : ContinuousOn (fun a : ℝ => (a - 1 / 5) / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  exact (hpre.mul continuousOn_const).add (continuousOn_const.mul hrat)

lemma l118tnB_Q2_hasDerivAt {a : ℝ} (ha : 0 < a) (h1a : 0 < 1 - a) :
    HasDerivAt (fun a : ℝ => 36 * (209 / 194400) * (Real.log a - Real.log (1 - a))
        + (125 / 48) * (-(1 / 5) * Real.log a - (4 / 5) * Real.log (1 - a)))
      (36 / (a * (1 - a)) * (209 / 194400) + (125 / 48) * ((a - 1 / 5) / (a * (1 - a)))) a := by
  have hlog1 : HasDerivAt Real.log (1 / a) a := by
    simpa [one_div] using Real.hasDerivAt_log ha.ne'
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - a)) a := by
    have h := hsub.log h1a.ne'
    convert h using 1
  have hpart1 : HasDerivAt (fun x : ℝ => Real.log x - Real.log (1 - x)) (1 / a + 1 / (1 - a)) a := by
    have h := hlog1.sub hlog2
    convert h using 1
    ring
  have hpart2 : HasDerivAt (fun x : ℝ => -(1 / 5) * Real.log x - (4 / 5) * Real.log (1 - x))
      (-(1 / 5) * (1 / a) - (4 / 5) * (-1 / (1 - a))) a := by
    exact (hlog1.const_mul (-(1 / 5))).sub (hlog2.const_mul (4 / 5))
  have h := (hpart1.const_mul (36 * (209 / 194400))).add (hpart2.const_mul (125 / 48))
  convert h using 1
  field_simp [ha.ne', h1a.ne']
  ring

lemma l118tnB_Phi1_anti_hasDerivAt {a : ℝ} (ha0 : 1 / 7 ≤ a) (ha1 : a ≤ 1 / 5) :
    HasDerivAt (fun a : ℝ =>
        7 * ((7 * a - 1) / (1 - a)) ^ 6 / 405 - 484 * ((7 * a - 1) / (1 - a)) ^ 5 / 3375
          + 2183 * ((7 * a - 1) / (1 - a)) ^ 4 / 5400
          - 2183 * ((7 * a - 1) / (1 - a)) ^ 3 / 4050
          + 2183 * ((7 * a - 1) / (1 - a)) ^ 2 / 2700
          - 2183 * ((7 * a - 1) / (1 - a)) / 1350
          + 2183 / 1350 * Real.log (1 + (7 * a - 1) / (1 - a)))
      (36 / (a * (1 - a)) *
        (((7 * a - 1) / (1 - a)) ^ 4 / 40
          - 23 * (((7 * a - 1) / (1 - a)) ^ 5) / 1350
          + 7 * (((7 * a - 1) / (1 - a)) ^ 6) / 2430)) a := by
  have ha : 0 < a := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hz_deriv : HasDerivAt (fun a : ℝ => (7 * a - 1) / (1 - a)) (6 / (1 - a) ^ 2) a := by
    have hnum : HasDerivAt (fun a : ℝ => 7 * a - 1) 7 a := by
      simpa using ((hasDerivAt_id a).const_mul (7 : ℝ)).sub_const (1 : ℝ)
    have hden : HasDerivAt (fun a : ℝ => 1 - a) (-1) a := by
      simpa using (hasDerivAt_id a).const_sub 1
    have h := hnum.div hden h1a.ne'
    convert h using 1
    field_simp [h1a.ne']
    ring
  have hz0 : 0 ≤ (7 * a - 1) / (1 - a) := by
    apply div_nonneg <;> linarith
  have hz1 : 1 + (7 * a - 1) / (1 - a) = 6 * a / (1 - a) := by
    field_simp [h1a.ne']; ring
  have h1zpos : 0 < 1 + (7 * a - 1) / (1 - a) := by
    rw [hz1]; positivity
  have hP := l118tnB_P_hasDerivAt ((7 * a - 1) / (1 - a)) h1zpos
  have hcomp := hP.comp a hz_deriv
  convert hcomp using 1
  · funext x
    simp only [Function.comp]
  · rw [hz1]
    field_simp [ha.ne', h1a.ne']

lemma l118tnB_integral_b_nonneg {a : ℝ} (ha0 : 1 / 7 ≤ a) (ha1 : a ≤ 1 / 3) :
    0 ≤ ∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c)) / (a * b * c) := by
  have ha : 0 < a := by linarith
  have hlo : (1 - a) / 6 ≤ a := by linarith
  apply intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hlo
  intro b hb
  have hb_ge : (1 - a) / 6 ≤ b := hb.1
  have hb_le : b ≤ a := hb.2
  have hbpos : 0 < b := by linarith
  have hPpos : 0 < 1 - a - b := by linarith
  have hclo : (1 - a - b) / 5 ≤ min b ((1 - a - b) / 3) := by
    apply le_min
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5)]
      linarith
    · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 3)]
      linarith
  apply intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hclo
  intro c hc
  have hc_lo : (1 - a - b) / 5 ≤ c := hc.1
  have hc_hi : c ≤ (1 - a - b) / 3 := le_trans hc.2 (min_le_right _ _)
  have hcpos : 0 < c := by
    have : 0 < (1 - a - b) / 5 := by positivity
    linarith
  exact l118tnB_J_nonneg ha hbpos hcpos hPpos hc_lo hc_hi

end BudgetHelpers

section SplitHelpers

open MeasureTheory intervalIntegral Real Filter Topology

open Classical in
lemma l118tnB_I5_piece_eq {l u : ℝ} (hl : 1 / 7 ≤ l) (hu : u ≤ 1 / 3) (hlu : l ≤ u) :
    (∫ a in Set.Ioc l u, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ,
      if 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧ 3 * a < 1 ∧
        a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e then
          (a * b * c * d * e ^ 2)⁻¹ else 0)
    = ∫ a in l..u, ∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
              1 / c - 4 / (1 - a - b - c)) / (a * b * c) := by
  simp_rw [l118tnB_inner_e_eq, l118tnB_inner_d_eq, l118tnB_inner_c_eq]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le hlu, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  intro a ha
  dsimp only
  have ha7 : 1 / 7 < a := lt_of_le_of_lt hl ha.1
  have ha3 : a < 1 / 3 := lt_of_lt_of_le ha.2 hu
  have hlt : (1 - a) / 6 < a := by linarith
  have hcond : ∀ b : ℝ, (1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a) ↔
      b ∈ Set.Ioo ((1 - a) / 6) a := by
    intro b
    constructor
    · rintro ⟨_, _, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ha7, ha3, h1, h2⟩
  have hfun : (fun b : ℝ => if 1 / 7 < a ∧ a < 1 / 3 ∧ (1 - a) / 6 < b ∧ b < a then
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          (1 / (a * b * c)) * ((3 / (1 - a - b - c)) *
            Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c))
      else 0) =
      (Set.Ioo ((1 - a) / 6) a).indicator (fun b =>
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          (1 / (a * b * c)) * ((3 / (1 - a - b - c)) *
            Real.log (3 * c / (1 - a - b - 2 * c)) + 1 / c - 4 / (1 - a - b - c))) := by
    ext b
    by_cases hb : b ∈ Set.Ioo ((1 - a) / 6) a
    · rw [if_pos ((hcond b).mpr hb), Set.indicator_of_mem hb]
    · rw [if_neg (fun h => hb ((hcond b).mp h)), Set.indicator_of_notMem hb]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  congr 1 with b
  congr 1 with c
  ring

lemma l118tnB_log_three_halves_le_405467 : Real.log (3 / 2) ≤ 405467 / 1000000 := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  have hsum : (∑ i ∈ Finset.range 4, (1 / 5 : ℝ) ^ (2 * (i : ℕ) + 1) / (2 * (i : ℕ) + 1)) =
      (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 3 / 3 + (1 / 5 : ℝ) ^ 5 / 5 + (1 / 5 : ℝ) ^ 7 / 7 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have hratio : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hratio] at h
  norm_num at h ⊢
  linarith

lemma l118tnB_f_le_line_three {a : ℝ} (ha0 : 1 / 4 ≤ a) (ha1 : a ≤ 1 / 3) :
    Real.log (3 * a / (1 - 2 * a)) ≤
      (25 / 3) * (a - 1 / 5) - (5 / 12 - 405467 / 1000000) := by
  let h : ℝ → ℝ := fun x => (25 / 3) * (x - 1 / 5) - Real.log (3 * x / (1 - 2 * x))
  have hderiv : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3),
      HasDerivAt h (25 / 3 - 1 / (x * (1 - 2 * x))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => (25 / 3) * (x - 1 / 5)) (25 / 3) x := by
      have := ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)).const_mul (25 / 3 : ℝ)
      convert this using 1
      · ext y
        simp
      · ring
    have h2 := l118tnB_log_ratio_deriv hx0 hx2
    exact h1.sub h2
  have hcont : ContinuousOn h (Set.Icc (1 / 4 : ℝ) (1 / 3)) := by
    apply ContinuousOn.sub
    · exact (continuous_const.mul ((continuous_id.sub continuous_const))).continuousOn
    · apply ContinuousOn.log _ _
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx
        linarith [hx.2]
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
        positivity
  have hderiv2 : ∀ x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3),
      HasDerivAt (fun x : ℝ => 25 / 3 - 1 / (x * (1 - 2 * x)))
        (-(4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
    have hq : HasDerivAt (fun x : ℝ => x * (1 - 2 * x)) (1 - 4 * x) x := by
      have h := (hasDerivAt_id x).mul
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ)))
      convert h using 1
      · ext y
        simp
      · simp
        ring
    have hqpos : x * (1 - 2 * x) ≠ 0 := by positivity
    have hinv := (hq.inv hqpos).const_sub (25 / 3)
    convert hinv using 1
    · ext y
      simp
    · field_simp [hx0.ne', hx2.ne']
      ring
  have hconc : ConcaveOn ℝ (Set.Icc (1 / 4 : ℝ) (1 / 3)) h := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv2 x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
      have hden : 0 < x ^ 2 * (1 - 2 * x) ^ 2 := by positivity
      have hnum : 0 ≤ 4 * x - 1 := by linarith [hx.1]
      have hnn : 0 ≤ (4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2) := div_nonneg hnum hden.le
      have heq : -(4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2) =
          -((4 * x - 1) / (x ^ 2 * (1 - 2 * x) ^ 2)) := by ring
      rw [heq]
      linarith
  have hmin := hconc.min_le_of_mem_Icc (x := 1 / 4) (y := 1 / 3) (z := a)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨ha0, ha1⟩
  have hquarter : (5 / 12 - 405467 / 1000000 : ℝ) ≤ h (1 / 4) := by
    simp only [h]
    have hlog := l118tnB_log_three_halves_le_405467
    have hratio : 3 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4)) = 3 / 2 := by norm_num
    rw [hratio]
    norm_num at hlog ⊢
    linarith
  have hthird : (5 / 12 - 405467 / 1000000 : ℝ) ≤ h (1 / 3) := by
    simp only [h]
    have hlog := l118tnB_log_three_le
    have hratio : 3 * (1 / 3 : ℝ) / (1 - 2 * (1 / 3)) = 3 := by norm_num
    rw [hratio]
    norm_num at hlog ⊢
    linarith
  have hmin0 : (5 / 12 - 405467 / 1000000 : ℝ) ≤ min (h (1 / 4)) (h (1 / 3)) :=
    le_min hquarter hthird
  have hnonneg := le_trans hmin0 hmin
  simp only [h] at hnonneg
  linarith

end SplitHelpers

open Classical in
/-- LEAF: the lower outer-variable piece, for `1/7 < t1 ≤ 1/5`, of the fivefold simplex integral is at most `1/100`. -/
theorem l118tnB_leaf118TwoF_card_four_simplex_piece_one :
    (∫ t1 in Set.Ioc (1 / 7) (1 / 5),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 1 / 100 := by
  rw [l118tnB_I5_piece_eq (l := (1 / 7 : ℝ)) (u := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)]
  let Φ1 : ℝ → ℝ := fun a => 36 / (a * (1 - a)) *
      (((7 * a - 1) / (1 - a)) ^ 4 / 40
        - 23 * (((7 * a - 1) / (1 - a)) ^ 5) / 1350
        + 7 * (((7 * a - 1) / (1 - a)) ^ 6) / 2430)
  let P : ℝ → ℝ := fun z => 7 * z ^ 6 / 405 - 484 * z ^ 5 / 3375 + 2183 * z ^ 4 / 5400
      - 2183 * z ^ 3 / 4050 + 2183 * z ^ 2 / 2700 - 2183 * z / 1350
      + 2183 / 1350 * Real.log (1 + z)
  have hB_le : ∀ a ∈ Set.Ioc (1 / 7 : ℝ) (1 / 5),
      (∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
            1 / c - 4 / (1 - a - b - c)) / (a * b * c)) ≤ Φ1 a := by
    intro a ha
    have h := l118tnB_integral_b_le (le_of_lt ha.1) (ha.2.trans (by norm_num))
    rw [if_pos ha.2] at h
    simpa only [Φ1] using h
  have hPhi_int : MeasureTheory.IntegrableOn Φ1 (Set.Ioc (1 / 7 : ℝ) (1 / 5))
      MeasureTheory.volume :=
    l118tnB_Phi1_continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI3_le : (∫ a in (1 / 7 : ℝ)..(1 / 5),
        ∫ b in (1 - a) / 6..a,
          ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
            ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
              1 / c - 4 / (1 - a - b - c)) / (a * b * c))
      ≤ ∫ a in (1 / 7 : ℝ)..(1 / 5), Φ1 a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5)]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5)]
    apply MeasureTheory.setIntegral_mono_of_nonneg ?_ hB_le hPhi_int
    intro a ha
    exact l118tnB_integral_b_nonneg (le_of_lt ha.1) (ha.2.trans (by norm_num))
  refine hI3_le.trans ?_
  have hpiece1 : (∫ a in (1 / 7 : ℝ)..(1 / 5), Φ1 a) = P (1 / 2) - P 0 := by
    have hcont_u : ContinuousOn Φ1 (Set.uIcc (1 / 7 : ℝ) (1 / 5)) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5)]
      exact l118tnB_Phi1_continuousOn
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ => P ((7 * a - 1) / (1 - a)))
      (f' := Φ1)
      (fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5)] at hx
        have h := l118tnB_Phi1_anti_hasDerivAt hx.1 hx.2
        simpa only [P, Φ1] using h)
      hcont_u.intervalIntegrable
    have hz15 : (7 * (1 / 5 : ℝ) - 1) / (1 - 1 / 5) = 1 / 2 := by norm_num
    have hz17 : (7 * (1 / 7 : ℝ) - 1) / (1 - 1 / 7) = 0 := by norm_num
    simpa only [hz15, hz17] using hFTC
  have hpiece1_val : (∫ a in (1 / 7 : ℝ)..(1 / 5), Φ1 a) ≤ 32377 / 10800000 := by
    have hval : P (1 / 2) = (2183 / 1350) * Real.log (3 / 2) - 281971 / 432000 := by
      simp only [P]
      norm_num
      ring
    have hP0 : P 0 = 0 := by simp only [P]; norm_num
    rw [hpiece1, hval, hP0, sub_zero]
    have hlog := l118tnB_log_three_halves_le
    have hmul : (2183 / 1350 : ℝ) * Real.log (3 / 2) ≤
        (2183 / 1350) * (4055 / 10000) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    have hconst : (2183 / 1350 : ℝ) * (4055 / 10000) - 281971 / 432000 =
        32377 / 10800000 := by norm_num
    linarith
  exact hpiece1_val.trans (by norm_num)

open Classical in
/-- LEAF: the middle outer-variable piece, for `1/5 < t1 ≤ 1/4`, of the fivefold simplex integral is at most `3/100`. -/
theorem l118tnB_leaf118TwoF_card_four_simplex_piece_two :
    (∫ t1 in Set.Ioc (1 / 5) (1 / 4),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 3 / 100 := by
  rw [l118tnB_I5_piece_eq (l := (1 / 5 : ℝ)) (u := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)]
  let Φ2 : ℝ → ℝ := fun a => 36 / (a * (1 - a)) * (209 / 194400)
      + 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a))
  let Q2 : ℝ → ℝ := fun a => 36 * (209 / 194400) * (Real.log a - Real.log (1 - a))
      + (125 / 48) * (-(1 / 5) * Real.log a - (4 / 5) * Real.log (1 - a))
  let Ψ : ℝ → ℝ := fun a => 36 / (a * (1 - a)) * (209 / 194400)
      + (125 / 48) * ((a - 1 / 5) / (a * (1 - a)))
  have hB_le : ∀ a ∈ Set.Ioc (1 / 5 : ℝ) (1 / 4),
      (∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
            1 / c - 4 / (1 - a - b - c)) / (a * b * c)) ≤ Φ2 a := by
    intro a ha
    have h := l118tnB_integral_b_le (a := a) (by linarith [ha.1]) (by linarith [ha.2])
    rw [if_neg (not_le.mpr ha.1)] at h
    simpa only [Φ2] using h
  have hsub : Set.Ioc (1 / 5 : ℝ) (1 / 4) ⊆ Set.Icc (1 / 5) (1 / 3) := by
    intro x hx
    exact ⟨le_of_lt hx.1, hx.2.trans (by norm_num)⟩
  have hPhi_int : MeasureTheory.IntegrableOn Φ2 (Set.Ioc (1 / 5 : ℝ) (1 / 4))
      MeasureTheory.volume :=
    l118tnB_Phi2_continuousOn.integrableOn_Icc.mono_set hsub
  have hPsi_int : MeasureTheory.IntegrableOn Ψ (Set.Ioc (1 / 5 : ℝ) (1 / 4))
      MeasureTheory.volume :=
    l118tnB_Psi_continuousOn.integrableOn_Icc.mono_set hsub
  have hI3_le : (∫ a in (1 / 5 : ℝ)..(1 / 4),
        ∫ b in (1 - a) / 6..a,
          ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
            ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
              1 / c - 4 / (1 - a - b - c)) / (a * b * c))
      ≤ ∫ a in (1 / 5 : ℝ)..(1 / 4), Φ2 a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)]
    apply MeasureTheory.setIntegral_mono_of_nonneg ?_ hB_le hPhi_int
    intro a ha
    exact l118tnB_integral_b_nonneg (by linarith [ha.1]) (by linarith [ha.2])
  refine hI3_le.trans ?_
  have hle_int : (∫ a in (1 / 5 : ℝ)..(1 / 4), Φ2 a)
      ≤ ∫ a in (1 / 5 : ℝ)..(1 / 4), Ψ a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)]
    apply MeasureTheory.setIntegral_mono_of_nonneg ?_ ?_ hPsi_int
    · intro a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have h1a : 0 < 1 - a := by linarith [ha.2]
      have h2a : 0 < 1 - 2 * a := by linarith [ha.2]
      have hratio : 1 ≤ 3 * a / (1 - 2 * a) := by
        rw [le_div_iff₀ h2a]
        linarith [ha.1]
      have hlog := Real.log_nonneg hratio
      have hterm1 : 0 ≤ 36 / (a * (1 - a)) * (209 / 194400) := by positivity
      have hterm2 : 0 ≤ 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a)) := by
        positivity
      simp only [Φ2]
      linarith
    · intro a ha
      have hline := l118tnB_f_le_line (le_of_lt ha.1) (by linarith [ha.2])
      have hfac : 0 < 5 / (16 * a * (1 - a)) := by
        have hapos : 0 < a := by linarith [ha.1]
        have h1apos : 0 < 1 - a := by linarith [ha.2]
        positivity
      have hmul := mul_le_mul_of_nonneg_left hline hfac.le
      have hapos : 0 < a := by linarith [ha.1]
      have h1apos : 0 < 1 - a := by linarith [ha.2]
      have hrew : 5 / (16 * a * (1 - a)) * (25 / 3 * (a - 1 / 5))
          = (125 / 48) * ((a - 1 / 5) / (a * (1 - a))) := by
        field_simp [hapos.ne', h1apos.ne']
        ring
      simp only [Φ2, Ψ]
      linarith [hmul, hrew]
  refine hle_int.trans ?_
  have hcontΨ_u : ContinuousOn Ψ (Set.uIcc (1 / 5 : ℝ) (1 / 4)) := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)]
    refine l118tnB_Psi_continuousOn.mono ?_
    intro x hx
    exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Q2) (f' := Ψ)
    (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have h := l118tnB_Q2_hasDerivAt hx0 hx1
      simpa only [Q2, Ψ] using h)
    hcontΨ_u.intervalIntegrable
  rw [hFTC2]
  have hQ2diff : Q2 (1 / 4) - Q2 (1 / 5) =
      (51043 / 5400) * Real.log 2 - (11459 / 5400) * Real.log 3 -
        (125 / 48) * Real.log 5 := by
    simp only [Q2]
    have hsub14 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have hsub15 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [hsub14, hsub15]
    have h14 : Real.log ((1 : ℝ) / 4) = -2 * Real.log 2 := by
      rw [show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [show (3 : ℝ) / 4 = 3 / 2 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have h15 : Real.log ((1 : ℝ) / 5) = -Real.log 5 := by
      rw [one_div, Real.log_inv]
    have h45 : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
      rw [show (4 : ℝ) / 5 = 2 ^ 2 / 5 by norm_num,
        Real.log_div (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [h14, h34, h15, h45]
    ring
  rw [hQ2diff]
  have hlog2 : Real.log 2 ≤ 69315 / 100000 :=
    le_of_lt (Real.log_two_lt_d9.trans (by norm_num))
  have hlog3 : (10986 / 10000 : ℝ) ≤ Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hlog53 : 5108 / 10000 ≤ Real.log (5 / 3) := l118tnB_log_five_thirds_ge
  have hlog5 : (5108 / 10000 + 10986 / 10000 : ℝ) ≤ Real.log 5 := by
    have hid : Real.log 5 = Real.log 3 + Real.log (5 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hid]
    linarith
  have h1 : (51043 / 5400 : ℝ) * Real.log 2 ≤ (51043 / 5400) * (69315 / 100000) :=
    mul_le_mul_of_nonneg_left hlog2 (by norm_num)
  have h2 : -(11459 / 5400 : ℝ) * Real.log 3 ≤
      -(11459 / 5400) * (10986 / 10000) :=
    mul_le_mul_of_nonpos_left hlog3 (by norm_num)
  have h3 : -(125 / 48 : ℝ) * Real.log 5 ≤
      -(125 / 48) * (5108 / 10000 + 10986 / 10000) :=
    mul_le_mul_of_nonpos_left hlog5 (by norm_num)
  linarith

open Classical in
/-- LEAF: the upper outer-variable piece, for `1/4 < t1 ≤ 1/3`, of the fivefold simplex integral is at most `11/100`. -/
theorem l118tnB_leaf118TwoF_card_four_simplex_piece_three :
    (∫ t1 in Set.Ioc (1 / 4) (1 / 3),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 11 / 100 := by
  rw [l118tnB_I5_piece_eq (l := (1 / 4 : ℝ)) (u := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)]
  let Φ2 : ℝ → ℝ := fun a => 36 / (a * (1 - a)) * (209 / 194400)
      + 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a))
  let Q2 : ℝ → ℝ := fun a => 36 * (209 / 194400) * (Real.log a - Real.log (1 - a))
      + (125 / 48) * (-(1 / 5) * Real.log a - (4 / 5) * Real.log (1 - a))
  let Q3 : ℝ → ℝ := fun a => Q2 a - (5 / 12 - 405467 / 1000000) * (5 / 16) *
      (Real.log a - Real.log (1 - a))
  let Θ : ℝ → ℝ := fun a => 36 / (a * (1 - a)) * (209 / 194400)
      + (125 / 48) * ((a - 1 / 5) / (a * (1 - a)))
      - (5 / 12 - 405467 / 1000000) * (5 / (16 * a * (1 - a)))
  have hB_le : ∀ a ∈ Set.Ioc (1 / 4 : ℝ) (1 / 3),
      (∫ b in (1 - a) / 6..a,
        ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
          ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
            1 / c - 4 / (1 - a - b - c)) / (a * b * c)) ≤ Φ2 a := by
    intro a ha
    have h := l118tnB_integral_b_le (a := a) (by linarith [ha.1]) ha.2
    rw [if_neg (by linarith [ha.1] : ¬a ≤ 1 / 5)] at h
    simpa only [Φ2] using h
  have hsub : Set.Ioc (1 / 4 : ℝ) (1 / 3) ⊆ Set.Icc (1 / 5) (1 / 3) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hPhi_int : MeasureTheory.IntegrableOn Φ2 (Set.Ioc (1 / 4 : ℝ) (1 / 3))
      MeasureTheory.volume :=
    l118tnB_Phi2_continuousOn.integrableOn_Icc.mono_set hsub
  have hsubIcc : Set.Icc (1 / 4 : ℝ) (1 / 3) ⊆ Set.Icc (1 / 5) (1 / 3) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hweight : ContinuousOn (fun a : ℝ => 5 / (16 * a * (1 - a)))
      (Set.Icc (1 / 4 : ℝ) (1 / 3)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hcontΘ : ContinuousOn Θ (Set.Icc (1 / 4 : ℝ) (1 / 3)) := by
    have hΨ := l118tnB_Psi_continuousOn.mono hsubIcc
    have hδ : ContinuousOn (fun a : ℝ =>
        (5 / 12 - 405467 / 1000000) * (5 / (16 * a * (1 - a))))
        (Set.Icc (1 / 4 : ℝ) (1 / 3)) := continuousOn_const.mul hweight
    change ContinuousOn ((fun a : ℝ => 36 / (a * (1 - a)) * (209 / 194400) +
      (125 / 48) * ((a - 1 / 5) / (a * (1 - a)))) - fun a : ℝ =>
        (5 / 12 - 405467 / 1000000) * (5 / (16 * a * (1 - a))))
      (Set.Icc (1 / 4 : ℝ) (1 / 3))
    exact hΨ.sub hδ
  have hTheta_int : MeasureTheory.IntegrableOn Θ (Set.Ioc (1 / 4 : ℝ) (1 / 3))
      MeasureTheory.volume :=
    hcontΘ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI3_le : (∫ a in (1 / 4 : ℝ)..(1 / 3),
        ∫ b in (1 - a) / 6..a,
          ∫ c in (1 - a - b) / 5..min b ((1 - a - b) / 3),
            ((3 / (1 - a - b - c)) * Real.log (3 * c / (1 - a - b - 2 * c)) +
              1 / c - 4 / (1 - a - b - c)) / (a * b * c))
      ≤ ∫ a in (1 / 4 : ℝ)..(1 / 3), Φ2 a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)]
    apply MeasureTheory.setIntegral_mono_of_nonneg ?_ hB_le hPhi_int
    intro a ha
    exact l118tnB_integral_b_nonneg (by linarith [ha.1]) ha.2
  refine hI3_le.trans ?_
  have hle_int : (∫ a in (1 / 4 : ℝ)..(1 / 3), Φ2 a)
      ≤ ∫ a in (1 / 4 : ℝ)..(1 / 3), Θ a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)]
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)]
    apply MeasureTheory.setIntegral_mono_of_nonneg ?_ ?_ hTheta_int
    · intro a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have h1a : 0 < 1 - a := by linarith [ha.2]
      have h2a : 0 < 1 - 2 * a := by linarith [ha.2]
      have hratio : 1 ≤ 3 * a / (1 - 2 * a) := by
        rw [le_div_iff₀ h2a]
        linarith [ha.1]
      have hlog := Real.log_nonneg hratio
      have hterm1 : 0 ≤ 36 / (a * (1 - a)) * (209 / 194400) := by positivity
      have hterm2 : 0 ≤ 5 / (16 * a * (1 - a)) * Real.log (3 * a / (1 - 2 * a)) := by
        positivity
      simp only [Φ2]
      linarith
    · intro a ha
      have hline := l118tnB_f_le_line_three (le_of_lt ha.1) ha.2
      have hfac : 0 < 5 / (16 * a * (1 - a)) := by
        have hapos : 0 < a := by linarith [ha.1]
        have h1apos : 0 < 1 - a := by linarith [ha.2]
        positivity
      have hmul := mul_le_mul_of_nonneg_left hline hfac.le
      have hapos : 0 < a := by linarith [ha.1]
      have h1apos : 0 < 1 - a := by linarith [ha.2]
      have hrew : 5 / (16 * a * (1 - a)) *
          ((25 / 3) * (a - 1 / 5) - (5 / 12 - 405467 / 1000000)) =
          (125 / 48) * ((a - 1 / 5) / (a * (1 - a))) -
            (5 / 12 - 405467 / 1000000) * (5 / (16 * a * (1 - a))) := by
        field_simp [hapos.ne', h1apos.ne']
        ring
      simp only [Φ2, Θ]
      linarith [hmul, hrew]
  refine hle_int.trans ?_
  have hcontΘ_u : ContinuousOn Θ (Set.uIcc (1 / 4 : ℝ) (1 / 3)) := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)]
    exact hcontΘ
  have hFTC3 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Q3) (f' := Θ)
    (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hQ := l118tnB_Q2_hasDerivAt hx0 hx1
      have hlog1 : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx0.ne'
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
        have h := hsub.log hx1.ne'
        convert h using 1
      have hR : HasDerivAt (fun y : ℝ => Real.log y - Real.log (1 - y))
          (1 / (x * (1 - x))) x := by
        have h := hlog1.sub hlog2
        convert h using 1
        field_simp [hx0.ne', hx1.ne']
        ring
      have htot := hQ.sub (hR.const_mul ((5 / 12 - 405467 / 1000000) * (5 / 16)))
      convert htot using 1
      simp only [Θ]
      field_simp [hx0.ne', hx1.ne'])
    hcontΘ_u.intervalIntegrable
  rw [hFTC3]
  have hQ3diff : Q3 (1 / 3) - Q3 (1 / 4) =
      -(633041609 / 86400000) * Real.log 2 + (408041609 / 86400000) * Real.log 3 := by
    simp only [Q3, Q2]
    have hsub13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have hsub14 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [hsub13, hsub14]
    have h13 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    have h23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h14 : Real.log ((1 : ℝ) / 4) = -2 * Real.log 2 := by
      rw [show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    have h34 : Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [show (3 : ℝ) / 4 = 3 / 2 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      norm_num
    rw [h13, h23, h14, h34]
    ring
  rw [hQ3diff]
  have h2lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlog15 : Real.log (3 / 2) ≤ 405467 / 1000000 := l118tnB_log_three_halves_le_405467
  have hlog3u : Real.log 3 ≤ 69315 / 100000 + 405467 / 1000000 := by
    have hid : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hid]
    have h2u : Real.log 2 ≤ 69315 / 100000 :=
      le_of_lt (Real.log_two_lt_d9.trans (by norm_num))
    linarith
  have h1 : -(633041609 / 86400000 : ℝ) * Real.log 2 ≤
      -(633041609 / 86400000) * (6931471803 / 10000000000) :=
    mul_le_mul_of_nonpos_left h2lo (by norm_num)
  have h2 : (408041609 / 86400000 : ℝ) * Real.log 3 ≤
      (408041609 / 86400000) * (69315 / 100000 + 405467 / 1000000) :=
    mul_le_mul_of_nonneg_left hlog3u (by norm_num)
  linarith

open Classical in
/-- LEAF: the numerical estimate `exp(gamma) - 3/2 - 1/8 ≥ 3/20`, written as `3/40 ≤ (exp(gamma) - 3/2 - 1/8)/2`. -/
theorem l118tnB_leaf118TwoF_card_four_simplex_exp_gamma :
    3 / 40 ≤ (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 := by
  have hγ := LeanLab.RieselVaughan1983.gamma_gt_sharp
  have hexp : Real.exp (57721 / 100000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.exp_le_exp.mpr hγ.le
  have hsum := Real.sum_le_exp_of_nonneg (x := (57721 / 100000 : ℝ)) (by norm_num) 7
  have hbound : (1775 / 1000 : ℝ) ≤
      ∑ i ∈ Finset.range 7, ((57721 / 100000 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  linarith

lemma l118tnB_integral_Ioc_le_sum_three (G : ℝ → ℝ) (hG : ∀ t1, 0 ≤ G t1)
    {a0 a1 a2 a3 : ℝ} (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) :
    (∫ t1 in Set.Ioc a0 a3, G t1) ≤
      (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
        (∫ t1 in Set.Ioc a2 a3, G t1) := by
  have h13 : a1 ≤ a3 := le_trans h12 h23
  by_cases h : MeasureTheory.IntegrableOn G (Set.Ioc a0 a3) MeasureTheory.volume
  · have h01s : Set.Ioc a0 a1 ⊆ Set.Ioc a0 a3 := fun x hx => ⟨hx.1, le_trans hx.2 h13⟩
    have h13s : Set.Ioc a1 a3 ⊆ Set.Ioc a0 a3 := fun x hx => ⟨lt_of_le_of_lt h01 hx.1, hx.2⟩
    have h12s : Set.Ioc a1 a2 ⊆ Set.Ioc a0 a3 :=
      fun x hx => ⟨lt_of_le_of_lt h01 hx.1, le_trans hx.2 h23⟩
    have h23s : Set.Ioc a2 a3 ⊆ Set.Ioc a0 a3 :=
      fun x hx => ⟨lt_of_le_of_lt (le_trans h01 h12) hx.1, hx.2⟩
    have hi01 : MeasureTheory.IntegrableOn G (Set.Ioc a0 a1) MeasureTheory.volume := h.mono_set h01s
    have hi13 : MeasureTheory.IntegrableOn G (Set.Ioc a1 a3) MeasureTheory.volume := h.mono_set h13s
    have hi12 : MeasureTheory.IntegrableOn G (Set.Ioc a1 a2) MeasureTheory.volume := h.mono_set h12s
    have hi23 : MeasureTheory.IntegrableOn G (Set.Ioc a2 a3) MeasureTheory.volume := h.mono_set h23s
    have hd1 : Disjoint (Set.Ioc a0 a1) (Set.Ioc a1 a3) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge hx.2) hx'.1
    have hd2 : Disjoint (Set.Ioc a1 a2) (Set.Ioc a2 a3) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge hx.2) hx'.1
    have heq : (∫ t1 in Set.Ioc a0 a3, G t1) =
        (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
          (∫ t1 in Set.Ioc a2 a3, G t1) := by
      calc (∫ t1 in Set.Ioc a0 a3, G t1)
          = ∫ t1 in Set.Ioc a0 a1 ∪ Set.Ioc a1 a3, G t1 := by
              rw [Set.Ioc_union_Ioc_eq_Ioc h01 h13]
        _ = (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a3, G t1) :=
              MeasureTheory.setIntegral_union hd1 measurableSet_Ioc hi01 hi13
        _ = (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
              (∫ t1 in Set.Ioc a2 a3, G t1) := by
              rw [← Set.Ioc_union_Ioc_eq_Ioc h12 h23,
                MeasureTheory.setIntegral_union hd2 measurableSet_Ioc hi12 hi23]
              ring
    exact le_of_eq heq
  · rw [MeasureTheory.integral_undef h]
    exact add_nonneg (add_nonneg (MeasureTheory.integral_nonneg (fun t1 => hG t1))
      (MeasureTheory.integral_nonneg (fun t1 => hG t1)))
      (MeasureTheory.integral_nonneg (fun t1 => hG t1))

open Classical in
theorem l118tnB_leaf118TwoF_card_four_simplex_budget_split :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    F ≤ (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 := by
  dsimp only
  let G : ℝ → ℝ := fun t1 =>
    ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0
  change (1 / 2) * (∫ t1 : ℝ, G t1) ≤
    (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2
  have hG_nonneg : ∀ t1 : ℝ, 0 ≤ G t1 := by
    intro t1
    dsimp only [G]
    refine MeasureTheory.integral_nonneg (fun t2 => ?_)
    refine MeasureTheory.integral_nonneg (fun t3 => ?_)
    refine MeasureTheory.integral_nonneg (fun t4 => ?_)
    refine MeasureTheory.integral_nonneg (fun t5 => ?_)
    split_ifs with ht
    · have ht5 : 0 < t5 := ht.1
      have ht4 : 0 < t4 := by linarith [ht.2.1]
      have ht3 : 0 < t3 := by linarith [ht.2.2.1]
      have ht2 : 0 < t2 := by linarith [ht.2.2.2.1]
      have ht1 : 0 < t1 := by linarith [ht.2.2.2.2.1]
      exact inv_nonneg.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg ht1.le ht2.le) ht3.le) ht4.le)
        (sq_nonneg t5))
    · exact le_rfl
  have hG_zero : ∀ t1 : ℝ, t1 ∉ Set.Ioc (1 / 7) (1 / 3) → G t1 = 0 := by
    intro t1 ht
    have hP : ∀ t2 t3 t4 t5 : ℝ,
        ¬ (0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5) := by
      intro t2 t3 t4 t5 h
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · have h21 : t2 < t1 := h.2.2.2.2.1
        have h31 : t3 < t1 := lt_trans h.2.2.2.1 h21
        have h41 : t4 < t1 := lt_trans h.2.2.1 h31
        have h51 : t5 < t1 := lt_trans h.2.1 h41
        linarith [h.2.2.2.2.2.2.2.2]
      · have h31 : 3 * t1 < 1 := h.2.2.2.2.2.2.1
        linarith
    dsimp only [G]
    have h5 : ∀ t2 t3 t4 : ℝ,
        (∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2 t3 t4
      rw [show (fun t5 : ℝ => if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else (0 : ℝ)) = fun _ => (0 : ℝ) from
        funext (fun t5 => by rw [ite_eq_right (hP t2 t3 t4 t5)])]
      simp
    have h4 : ∀ t2 t3 : ℝ,
        (∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2 t3
      rw [show (fun t4 : ℝ => ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = fun _ => (0 : ℝ) from funext (fun t4 => h5 t2 t3 t4)]
      simp
    have h3 : ∀ t2 : ℝ,
        (∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2
      rw [show (fun t3 : ℝ => ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = fun _ => (0 : ℝ) from funext (fun t3 => h4 t2 t3)]
      simp
    rw [show (fun t2 : ℝ => ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0) = fun _ => (0 : ℝ) from funext (fun t2 => h3 t2)]
    simp
  have hsupp : (∫ t1 : ℝ, G t1) = ∫ t1 in Set.Ioc (1 / 7) (1 / 3), G t1 := by
    have hind : ∀ x : ℝ, G x = Set.indicator (Set.Ioc (1 / 7) (1 / 3)) G x := by
      intro x
      by_cases hx : x ∈ Set.Ioc (1 / 7) (1 / 3)
      · rw [Set.indicator_of_mem hx G]
      · rw [Set.indicator_of_notMem hx G, hG_zero x hx]
    calc (∫ t1 : ℝ, G t1)
        = ∫ t1 : ℝ, Set.indicator (Set.Ioc (1 / 7) (1 / 3)) G t1 :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => hind x))
      _ = ∫ t1 in Set.Ioc (1 / 7) (1 / 3), G t1 :=
            MeasureTheory.integral_indicator measurableSet_Ioc
  have h1 : ∫ t1 in Set.Ioc (1 / 7) (1 / 5), G t1 ≤ 1 / 100 :=
    l118tnB_leaf118TwoF_card_four_simplex_piece_one
  have h2 : ∫ t1 in Set.Ioc (1 / 5) (1 / 4), G t1 ≤ 3 / 100 :=
    l118tnB_leaf118TwoF_card_four_simplex_piece_two
  have h3 : ∫ t1 in Set.Ioc (1 / 4) (1 / 3), G t1 ≤ 11 / 100 :=
    l118tnB_leaf118TwoF_card_four_simplex_piece_three
  have hsplit := l118tnB_integral_Ioc_le_sum_three G hG_nonneg
    (show (1 / 7 : ℝ) ≤ 1 / 5 by norm_num)
    (show (1 / 5 : ℝ) ≤ 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num)
  have hsum : ∫ t1 : ℝ, G t1 ≤ 3 / 20 := by
    linarith [hsupp, hsplit, h1, h2, h3]
  have hconst := l118tnB_leaf118TwoF_card_four_simplex_exp_gamma
  linarith [hsum, hconst]


open Classical in
/-- Rank-five half of the tail bound: assembled from the proved rank-five simplex approximation
and its numerical budget, both transplanted from the proved LeanLab modules on main. -/
theorem l118tn_tail_card_four_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
  obtain ⟨D0, h0⟩ := l118tnA_leaf118TwoF_card_four_simplex_approx_split K hK ε hε
  have hnum := l118tnB_leaf118TwoF_card_four_simplex_budget_split
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hmain := h0 D hD PP hPP g hg hA
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hnum (ε / 2)) hV
  calc
    _ ≤ (∏ p ∈ PP, (1 - g p)) *
        (((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2) + ε / 2) :=
      hmain.trans hmul
    _ = _ := by ring

end LeanLab.Cai2002

