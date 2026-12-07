/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Lemma3WeightedGeometry786
import LeanLab.Song2020.Lemma3Normalization786
import LeanLab.Song2020.Lemma3SingularSeries786
import LeanLab.Zhan1991.FullPeriod1122
import LeanLab.Zhan1991.SingIntTailProof1122d

namespace LeanLab.Song2020.Lemma3SingularIntegral786

open LeanLab.Zhan1991

noncomputable section

/-- Song page 3, Lemma 3 and Zhan page 271. Abel summation with the decreasing
inverse log weights gives a pointwise bound on the entire lattice model. -/
theorem vSum_uniform_decay786 (n : ℕ) (y β : ℝ) (hβ : 0 < |β|) (hβ₂ : |β| ≤ 1 / 2) :
    ‖vSum n y β‖ ≤ 1 / (2 * |β| * Real.log 2) := by
  let a := ⌈(n : ℝ) / 3 - y⌉₊
  let b := ⌊(n : ℝ) / 3 + y⌋₊
  let a' := max a 2
  let c (m : ℕ) := ee ((m : ℝ) * β)
  let w (m : ℕ) := 1 / Real.log (m : ℝ)
  let B := 1 / (2 * |β|)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hws (m : ℕ) (hm : a' ≤ m) : 0 < Real.log (m : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num)
      (by exact_mod_cast (le_max_right a 2).trans hm))
  have hwdec (m : ℕ) (hm : a' ≤ m) : w (m + 1) ≤ w m :=
    one_div_le_one_div_of_le (hws m hm)
      (Real.log_le_log (by exact_mod_cast (show 0 < m by dsimp [a'] at hm; omega))
        (by exact_mod_cast Nat.le_succ m))
  change ‖∑ m ∈ Finset.Icc a b, c m / (Real.log m : ℂ)‖ ≤ _
  have hreindex :
      ∑ m ∈ Finset.Icc a b, c m / (Real.log m : ℂ) =
        ∑ m ∈ Finset.Ico a' (b + 1), (w m : ℂ) * c m := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    have hsub : Finset.Icc a' b ⊆ Finset.Icc a b :=
      Finset.Icc_subset_Icc (le_max_left a 2) le_rfl
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m _
      simp only [w, Complex.ofReal_div, Complex.ofReal_one]
      ring
    · intro m hm hnot
      have hm' := Finset.mem_Icc.mp hm
      have hm2 : m < 2 := by
        by_contra! h
        exact hnot (Finset.mem_Icc.mpr ⟨max_le hm'.1 h, hm'.2⟩)
      interval_cases m <;> simp
  rw [hreindex]
  by_cases hab : b < a'
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hab' : a' ≤ b := by omega
  have hpref (m : ℕ) (_hm : m ≤ b + 1) : ‖∑ j ∈ Finset.Ico a' m, c j‖ ≤ B := by
    cases m with
    | zero => simp [B, hβ.le]
    | succ m =>
      rw [Finset.Ico_add_one_right_eq_Icc]
      exact sitail_geom a' m hβ hβ₂
  have hbound := RouteS1Abel.norm_sum_Ico_mul_le (fun m => (w m : ℂ)) c a' (b + 1) B hpref
  have htel :
      ∑ m ∈ Finset.Ico a' b, ‖((w (m + 1) : ℝ) : ℂ) - (w m : ℂ)‖ = w a' - w b := by
    calc
      _ = ∑ m ∈ Finset.Ico a' b, -(w (m + 1) - w m) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hwdec m (Finset.mem_Ico.mp hm).1))]
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_Ico_eq_sub _ hab',
          Finset.sum_range_sub, Finset.sum_range_sub]
        ring
  rw [Nat.add_sub_cancel, htel, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (hws b hab'))] at hbound
  rw [show w b + (w a' - w b) = w a' by ring] at hbound
  have hw₂ : w a' ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le hlog2
      (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_right a 2))
  calc
    _ ≤ w a' * B := hbound
    _ ≤ (1 / Real.log 2) * B := mul_le_mul_of_nonneg_right hw₂ (by positivity)
    _ = _ := by dsimp [B]; ring

/-- Song page 3, Lemma 3 and Zhan page 271. Cutting a full period at radius w
costs at most an inverse square in w, uniformly in the lattice window. -/
theorem singInt_tail_uniform786 (n : ℕ) (y w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    |(∫ x in (-(1 / 2 : ℝ))..(-w), singIntegrand n y x).re +
      (∫ x in w..(1 / 2), singIntegrand n y x).re| ≤
      (1 / (2 * Real.log 2)) ^ 3 / w ^ 2 := by
  let C := (1 / (2 * Real.log 2)) ^ 3
  let g (x : ℝ) := C * x ^ (-3 : ℤ)
  let f := singIntegrand n y
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by positivity
  have hpoint (β : ℝ) (hβ : 0 < |β|) (hβ₂ : |β| ≤ 1 / 2) :
      ‖f β‖ ≤ C * |β| ^ (-3 : ℤ) := by
    rw [show f β = vSum n y β ^ 3 * ee (-(n : ℝ) * β) from rfl,
      norm_mul, norm_pow, sitail_norm_ee, mul_one]
    calc
      _ ≤ (1 / (2 * |β| * Real.log 2)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (vSum_uniform_decay786 n y β hβ hβ₂) 3
      _ = _ := by
        rw [zpow_neg]
        change _ = C * (|β| ^ (3 : ℕ))⁻¹
        rw [← inv_pow]
        dsimp [C]
        ring
  have hpoint' (x : ℝ) (hx : x ∈ Set.Ioc w (1 / 2)) : ‖f x‖ ≤ g x ∧ ‖f (-x)‖ ≤ g x := by
    have hx0 := hw0.trans hx.1
    have hxabs : |x| = x := abs_of_pos hx0
    simpa only [abs_neg, hxabs] using
      And.intro (hpoint x (by simpa only [hxabs] using hx0) (by simpa only [hxabs] using hx.2))
        (hpoint (-x) (by simpa only [abs_neg, hxabs] using hx0)
          (by simpa only [abs_neg, hxabs] using hx.2))
  have h0 : (0 : ℝ) ∉ Set.uIcc w (1 / 2) := by
    rw [Set.uIcc_of_le hw]
    exact fun h => hw0.not_ge h.1
  have hzint : IntervalIntegrable (fun x : ℝ => x ^ (-3 : ℤ)) MeasureTheory.volume w (1 / 2) :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h0)
  have hgint : IntervalIntegrable g MeasureTheory.volume w (1 / 2) := hzint.const_mul C
  have hpos : ‖∫ x in w..(1 / 2), f x‖ ≤ ∫ x in w..(1 / 2), g x :=
    intervalIntegral.norm_integral_le_of_norm_le hw
      (Filter.Eventually.of_forall fun x hx => (hpoint' x hx).1) hgint
  have hneg : ‖∫ x in (-(1 / 2 : ℝ))..(-w), f x‖ ≤ ∫ x in w..(1 / 2), g x := by
    rw [← intervalIntegral.integral_comp_neg (a := w) (b := 1 / 2) (f := f)]
    exact intervalIntegral.norm_integral_le_of_norm_le hw
      (Filter.Eventually.of_forall fun x hx => (hpoint' x hx).2) hgint
  have hz : ∫ x in w..(1 / 2), x ^ (-3 : ℤ) = (1 / w ^ 2 - 4) / 2 := by
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩), show ((-3 : ℤ) + 1) = -2 by norm_num,
      zpow_neg, zpow_neg, zpow_two, zpow_two]
    push_cast
    field_simp
    ring
  have hg : 2 * (∫ x in w..(1 / 2), g x) ≤ C / w ^ 2 := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul, hz, show
      2 * (C * ((1 / w ^ 2 - 4) / 2)) = C / w ^ 2 - 4 * C by ring]
    linarith
  calc
    _ ≤ |(∫ x in (-(1 / 2 : ℝ))..(-w), f x).re| +
        |(∫ x in w..(1 / 2), f x).re| := abs_add_le _ _
    _ ≤ ‖∫ x in (-(1 / 2 : ℝ))..(-w), f x‖ + ‖∫ x in w..(1 / 2), f x‖ :=
      add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    _ ≤ 2 * (∫ x in w..(1 / 2), g x) := by linarith
    _ ≤ _ := hg

/-- Song page 3, Lemma 3 and Zhan page 271. The singular integral has the
uniform main term at any cutoff between the square-log radius and a half. -/
theorem singInt_eval_uniform786 : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : ℝ,
    (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
    ∀ w : ℝ, Real.log (n : ℝ) ^ 2 / y ≤ w → w ≤ 1 / 2 →
    |singInt n y w - 3 * y ^ 2 / Real.log (n : ℝ) ^ 3| ≤
      C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  obtain ⟨K, N₁, heval⟩ := Lemma3WeightedGeometry786.weighted_lattice_uniform786
  let A := (1 / (2 * Real.log 2)) ^ 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by positivity
  refine ⟨K + A, max 2 N₁, fun n hn y hy hy3 w hw hw₂ => ?_⟩
  let L := Real.log (n : ℝ)
  have hn₂ : 2 ≤ n := (le_max_left 2 N₁).trans hn
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hL : 0 < L := Real.log_pos (by linarith)
  have hy0 : 0 < y := (Real.rpow_pos_of_pos (by linarith : 0 < (n : ℝ)) _).trans_le hy
  have hw₀ : 0 < w := (div_pos (pow_pos hL _) hy0).trans_le hw
  have hint (a b : ℝ) : IntervalIntegrable (singIntegrand n y) MeasureTheory.volume a b :=
    (singIntegrand_continuous n y).intervalIntegrable a b
  have hsplit :
      weightedTriples n y =
        (∫ x in (-(1 / 2 : ℝ))..(-w), singIntegrand n y x).re + singInt n y w +
        (∫ x in w..(1 / 2), singIntegrand n y x).re := by
    rw [← fullPeriodIdentity_proof n y, show singInt n y w =
      (∫ x in (-w)..w, singIntegrand n y x).re by rfl, ← Complex.add_re, ← Complex.add_re,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have htail := singInt_tail_uniform786 n y w hw₀ hw₂
  have hmodel := heval n ((le_max_right 2 N₁).trans hn) y hy hy3
  have htail' : A / w ^ 2 ≤ A * (y ^ 2 / L ^ 4) := by
    have hs := pow_le_pow_left₀ (show 0 ≤ L ^ 2 / y by positivity) hw 2
    calc
      _ ≤ A / (L ^ 2 / y) ^ 2 := div_le_div_of_nonneg_left hA (by positivity) hs
      _ = _ := by field_simp
  have hsub : singInt n y w - weightedTriples n y =
      -((∫ x in (-(1 / 2 : ℝ))..(-w), singIntegrand n y x).re +
        (∫ x in w..(1 / 2), singIntegrand n y x).re) := by linarith
  have herr : |singInt n y w - weightedTriples n y| ≤ A * (y ^ 2 / L ^ 4) := by
    rw [hsub, abs_neg]
    exact htail.trans htail'
  exact (abs_sub_le (singInt n y w) (weightedTriples n y) (3 * y ^ 2 / L ^ 3)).trans
    ((add_le_add herr hmodel).trans_eq (by change _ = (K + A) * (y ^ 2 / L ^ 4); ring))

/-- Song page 3, Lemma 3 and Zhan page 271. The finite rational arc model
has Song's main term with a uniform fourth-logarithm error. -/
theorem rational_arc_model_error786 :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, Odd n →
      ∀ y : ℝ, (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ∀ w : ℝ, Real.log (n : ℝ) ^ 2 / y ≤ w → w ≤ 1 / 2 →
      |singTrunc n (Real.log (n : ℝ) ^ d) * singInt n y w - State1562.mainTerm n y| ≤
        C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  obtain ⟨d₀, hd₀, htrunc⟩ := Lemma3SingularSeries786.singular3_truncation_error786
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  obtain ⟨K, X, hK⟩ := htrunc d hd
  obtain ⟨J, N₁, hJ⟩ := singInt_eval_uniform786
  obtain ⟨N₂, hN₂⟩ := Lemma3MinorArcs786.seven_eighths_log_budget786 0 0
  let S₁ := State1562.singular3 1
  refine ⟨(S₁ + |K|) * |J| + 3 * |K|, max (max N₁ N₂) ⌈X⌉₊, ?_⟩
  intro n hn hnodd y hy hy3 w hw hw₂
  let L := Real.log (n : ℝ)
  let s := singTrunc n (L ^ d)
  let t := singInt n y w
  let S := State1562.singular3 n
  let M := 3 * y ^ 2 / L ^ 3
  have hL1 := (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn))).2.1
  have hL0 : 0 < L := by linarith
  have hX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right (max N₁ N₂) ⌈X⌉₊).trans hn)
  have hs : |s - S| ≤ |K| / L := (hK n hnodd hX).trans
    (div_le_div_of_nonneg_right (le_abs_self K) hL0.le)
  have ht : |t - M| ≤ |J| * (y ^ 2 / L ^ 4) :=
    (hJ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)) y hy hy3 w hw hw₂).trans
      (mul_le_mul_of_nonneg_right (le_abs_self J) (by positivity))
  obtain ⟨b, hb, hlower⟩ := State1562.singular_lower
  have hS0 : 0 ≤ S := hb.le.trans (hlower n hnodd)
  have hS : S ≤ S₁ := Lemma3Normalization786.singular3_le_at_one786 n hnodd
  have hsB : |s| ≤ S₁ + |K| := by
    calc
      _ = |S + (s - S)| := congrArg abs (by ring)
      _ ≤ |S| + |s - S| := abs_add_le _ _
      _ ≤ S₁ + |K| := add_le_add (by rwa [abs_of_nonneg hS0])
        (hs.trans (div_le_self (abs_nonneg K) hL1))
  have hM0 : 0 ≤ M := by positivity
  change |s * t - S * M| ≤ _
  rw [show s * t - S * M = s * (t - M) + (s - S) * M by ring]
  calc
    _ ≤ |s| * |t - M| + |s - S| * M := by
      simpa only [abs_mul, abs_of_nonneg hM0] using abs_add_le (s * (t - M)) ((s - S) * M)
    _ ≤ (S₁ + |K|) * (|J| * (y ^ 2 / L ^ 4)) + (|K| / L) * M :=
      add_le_add (mul_le_mul hsB ht (abs_nonneg _) ((abs_nonneg _).trans hsB))
        (mul_le_mul_of_nonneg_right hs hM0)
    _ = _ := by dsimp [M]; ring

end

end LeanLab.Song2020.Lemma3SingularIntegral786
