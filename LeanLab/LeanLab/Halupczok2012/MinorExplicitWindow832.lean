import LeanLab.Halupczok2012.MinorZeroCount832
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
The explicit formula in a relative window in Perelli Pintz 1993 page 48.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

/-- A zero of a good character has norm at least the rectangle width,
provided the tested height is at least that width. -/
theorem good_character_zero_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N Y ε A w : ℝ} (hw : w ≤ rectWidth ε A N) (hY : w ≤ Y)
    (hgood : ¬ badChar N Y ε A χ) {ρ : ℂ}
    (hz : χ.LFunction ρ = 0) (hβ : 0 < ρ.re) (hβ' : ρ.re < 1) : w ≤ ‖ρ‖ := by
  by_contra! hsmall
  have href := LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hz hβ hβ'
  have hs : (1 : ℂ) - ρ ≠ 1 := by
    intro e
    have hr := congrArg Complex.re e
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  have hc := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj χ⁻¹ hs
  rw [inv_inv, href, map_zero] at hc
  apply hgood
  refine ⟨(starRingEnd ℂ) (1 - ρ), hc, ?_, ?_, ?_⟩
  · simp only [Complex.conj_re, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ρ]
  · simp only [Complex.conj_re, Complex.sub_re, Complex.one_re]
    linarith
  · simpa only [Complex.conj_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg] using
      (Complex.abs_im_le_norm ρ).trans (hsmall.le.trans hY)

/-- A relative window has a rounded integer length that differs from its
real length by at most one. -/
private theorem relative_window_rounding {x Θ : ℝ} (hx : 0 ≤ x) (hΘ : 0 ≤ Θ) :
    |Θ * x - ((kRange x (Θ * x)).card : ℝ)| ≤ 1 := by
  have hx' : 0 ≤ x + Θ * x := by positivity
  have hxmon : x ≤ x + Θ * x := le_add_of_nonneg_right (by positivity)
  have hk : kRange x (Θ * x) = Finset.Ioc ⌊x⌋₊ ⌊x + Θ * x⌋₊ := by
    ext n
    rw [Fourier398.window_mem, Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hx']
  have hcast : ((⌊x + Θ * x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) =
      (⌊x + Θ * x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := Nat.cast_sub (Nat.floor_mono hxmon)
  rw [hk, Nat.card_Ioc, hcast, abs_le]
  constructor <;> linarith [Nat.floor_le hx, Nat.floor_le hx',
    Nat.lt_floor_add_one x, Nat.lt_floor_add_one (x + Θ * x)]

set_option maxHeartbeats 700000 in
/-- Perelli Pintz 1993 page 48 displays 22 and 24. Subtract the two
explicit formulas for a relative window and retain the rounding error. -/
theorem relative_window_explicit_formula (hEF : ExplicitFormulaHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x Θ Y : ℝ},
      4 ≤ x → 0 ≤ Θ → x + Θ * x ≤ 2 * Y → 4 ≤ Y → (q : ℝ) ≤ Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖shortDelta χ x Θ + ∑ᶠ ρ ∈ zeroSet χ 0 Y,
        (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ) * (x : ℂ) ^ ρ‖ ≤ C * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hEF
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro q _ χ x Θ Y hx hΘ hy hY hqY hzeros
  let y := x + Θ * x
  let Z := (zero_set_finite_of_height χ 0 Y).toFinset
  let m (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  let ψ (t : ℝ) := ∑ n ∈ kRange 0 t, (Λ n : ℂ) * χ n
  let P (t : ℝ) := ψ t - deltaChi χ * (t : ℂ) + ∑ ρ ∈ Z, (m ρ : ℂ) * (t : ℂ) ^ ρ / ρ
  have hxy : x ≤ y := by dsimp [y]; exact le_add_of_nonneg_right (by positivity)
  have hPx : ‖P x‖ ≤ C * Real.log Y ^ 2 := by
    have hh := hbound Y q χ x (by linarith) hqY hx (hxy.trans hy) hzeros
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y)] at hh
    exact hh
  have hPy : ‖P y‖ ≤ C * Real.log Y ^ 2 := by
    have hh := hbound Y q χ y (by linarith) hqY (hx.trans hxy) hy hzeros
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y)] at hh
    exact hh
  have hk : kRange 0 y = kRange 0 x ∪ kRange x (Θ * x) := by
    ext n
    simp only [Finset.mem_union, Fourier398.window_mem, zero_add, y]
    constructor
    · intro hn
      rcases le_or_gt (n : ℝ) x with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨h, hn.2⟩
    · rintro (hn | hn)
      · exact ⟨hn.1, hn.2.trans hxy⟩
      · exact ⟨(by linarith : 0 ≤ x).trans_lt hn.1, hn.2⟩
  have hd : Disjoint (kRange 0 x) (kRange x (Θ * x)) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    exact (not_lt_of_ge (by simpa only [zero_add] using (Fourier398.window_mem _ _ _ |>.mp hn).2))
      (Fourier398.window_mem _ _ _ |>.mp hn').1
  have hψ : ψ y - ψ x = ∑ n ∈ kRange x (Θ * x), (Λ n : ℂ) * χ n := by
    dsimp [ψ]
    rw [hk, sum_union hd, add_sub_cancel_left]
  have hcombine :
      (∑ ρ ∈ Z, (m ρ : ℂ) * (y : ℂ) ^ ρ / ρ) -
          (∑ ρ ∈ Z, (m ρ : ℂ) * (x : ℂ) ^ ρ / ρ) =
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ) * (x : ℂ) ^ ρ := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ρ _ => ?_
    have he : y = (1 + Θ) * x := by dsimp [y]; ring
    rw [he, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith) (by linarith)]
    ring
  have he :
      shortDelta χ x Θ + ∑ ρ ∈ Z, (m ρ : ℂ) * ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ) * (x : ℂ) ^ ρ =
        P y - P x + deltaChi χ * (↑(Θ * x : ℝ) - ((kRange x (Θ * x)).card : ℂ)) := by
    unfold shortDelta P
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hcombine, ← hψ]
    have hcast : (y : ℂ) = (x : ℂ) + ↑(Θ * x : ℝ) := Complex.ofReal_add _ _
    rw [hcast]
    ring
  have hround : ‖deltaChi χ * (↑(Θ * x : ℝ) - ((kRange x (Θ * x)).card : ℂ))‖ ≤ 1 := by
    have hh := relative_window_rounding (by linarith : 0 ≤ x) hΘ
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold deltaChi
    split_ifs <;> simp_all
  rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y), he]
  have hlog : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  calc
    _ ≤ ‖P y - P x‖ + ‖deltaChi χ * (↑(Θ * x : ℝ) - ((kRange x (Θ * x)).card : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖P y‖ + ‖P x‖) + _ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 800000 in
/-- The relative window mean square after applying display 22 at both
ends. The explicit formula error is integrated over the full window. -/
theorem relative_character_mean_square (hEF : ExplicitFormulaHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {M Θ Y : ℝ},
      4 ≤ M → 0 < Θ → Θ ≤ 1 → 3 * M + Θ * (3 * M) ≤ 2 * Y → 4 ≤ Y → (q : ℝ) ≤ Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      (∫ x in Icc M (3 * M), ‖shortDelta χ x Θ‖ ^ 2) ≤
        C * M * Real.log Y ^ 4 * (zeroWeight χ M Θ Y + M * Θ + 1) := by
  classical
  obtain ⟨E, hE, hEF'⟩ := relative_window_explicit_formula hEF
  obtain ⟨D, hD, hzero⟩ := character_relative_zero_mean_square
  refine ⟨2 * D + 4 * E ^ 2, by positivity, ?_⟩
  intro q _ χ M Θ Y hM hΘ hΘ₁ hMY hY hqY hzeros
  let Z := (zero_set_finite_of_height χ 0 Y).toFinset
  let z (ρ : ℂ) := (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((((1 + Θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let G (x : ℝ) := ∑ ρ ∈ Z, z ρ * (x : ℂ) ^ ρ
  let L := Real.log Y
  let I := Icc M (3 * M)
  let S := kRange 0 (2 * Y)
  let F (x : ℝ) := ∑ n ∈ S, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + Θ * x
    then (Λ n : ℂ) * χ n - deltaChi χ else 0
  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hdom (x : ℝ) (hx : x ∈ I) : 4 ≤ x ∧ x + Θ * x ≤ 2 * Y := by
    refine ⟨hM.trans hx.1, ?_⟩
    exact (add_le_add hx.2 (mul_le_mul_of_nonneg_left hx.2 hΘ.le)).trans hMY
  have hF (x : ℝ) (hx : x ∈ I) : F x = shortDelta χ x Θ := by
    unfold F shortDelta
    rw [← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp only [S, mem_filter, Fourier398.window_mem, zero_add]
    constructor
    · exact And.right
    · intro hn
      exact ⟨⟨(by linarith [(hdom x hx).1] : 0 ≤ x).trans_lt hn.1, hn.2.trans (hdom x hx).2⟩, hn⟩
  have hFm : Measurable F := by
    unfold F
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (show Measurable (fun x : ℝ => x + Θ * x) by fun_prop))) measurable_const measurable_const
  have hG : ContinuousOn (fun x => ‖G x‖ ^ 2) I := by
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply ContinuousOn.const_mul
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  let g (x : ℝ) := 2 * ‖G x‖ ^ 2 + 2 * (E * L ^ 2) ^ 2
  have hg : IntegrableOn g I :=
    (((hG.const_mul (2 : ℝ)).add continuousOn_const).integrableOn_compact isCompact_Icc)
  have hpoint (x : ℝ) (hx : x ∈ I) : ‖F x‖ ^ 2 ≤ g x := by
    have hh := hEF' χ (hdom x hx).1 hΘ.le (hdom x hx).2 hY hqY hzeros
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y), ← hF x hx] at hh
    change ‖F x + G x‖ ≤ E * L ^ 2 at hh
    have ht : ‖F x‖ ≤ ‖G x‖ + E * L ^ 2 := calc
      _ = ‖(F x + G x) - G x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖F x + G x‖ + ‖G x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
    have ht₂ := pow_le_pow_left₀ (norm_nonneg _) ht 2
    dsimp [g]
    nlinarith [sq_nonneg (‖G x‖ - E * L ^ 2)]
  have hFI : IntegrableOn (fun x => ‖F x‖ ^ 2) I := by
    refine hg.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    exact Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint x hx
  have hdomI := setIntegral_mono_on hFI hg measurableSet_Icc hpoint
  have hreplace : (∫ x in I, ‖F x‖ ^ 2) = ∫ x in I, ‖shortDelta χ x Θ‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hF x hx]
  rw [hreplace] at hdomI
  have hGI : IntegrableOn (fun x => ‖G x‖ ^ 2) I := hG.integrableOn_compact isCompact_Icc
  have hmain := hzero χ (by linarith : 1 ≤ M) hΘ hΘ₁ hY hqY
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ 0 Y)] at hmain
  change (∫ x in I, ‖G x‖ ^ 2) ≤ D * M * L ^ 3 * (zeroWeight χ M Θ Y + M * Θ) at hmain
  have hvol : volume.real I = 2 * M := by
    dsimp [I, Measure.real]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst : IntegrableOn (fun _ : ℝ => 2 * (E * L ^ 2) ^ 2) I :=
    integrableOn_const measure_Icc_lt_top.ne
  have hW : 0 ≤ zeroWeight χ M Θ Y := by
    unfold zeroWeight
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ (1 / 2) Y)]
    exact sum_nonneg fun _ _ => by positivity
  let W := zeroWeight χ M Θ Y + M * Θ
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hp : L ^ 3 ≤ L ^ 4 := by nlinarith [mul_nonneg (show 0 ≤ L ^ 3 by positivity) (sub_nonneg.mpr hL)]
  refine hdomI.trans ?_
  dsimp only [g]
  rw [integral_add (hGI.const_mul _) hconst, integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
  calc
    _ ≤ 2 * (D * M * L ^ 3 * W) + 2 * M * (2 * (E * L ^ 2) ^ 2) := by gcongr
    _ ≤ 2 * (D * M * L ^ 4 * W) + 2 * M * (2 * (E * L ^ 2) ^ 2) := by gcongr
    _ ≤ (2 * D + 4 * E ^ 2) * M * L ^ 4 * (W + 1) := by
      have h0 : 0 ≤ 2 * D * M * L ^ 4 := by positivity
      have h1 : 0 ≤ 4 * E ^ 2 * M * L ^ 4 * W := by positivity
      nlinarith

set_option maxHeartbeats 800000 in
/-- Perelli Pintz 1993 page 48 before display 25, in the sealed B13
ranges. The only analytic input is the explicit formula of display 22. -/
theorem leaf_B13_proved (hEF : ExplicitFormulaHyp) : StmtB13 := by
  obtain ⟨C, hC, hMS⟩ := relative_character_mean_square hEF
  refine ⟨4 * C, by positivity, ?_⟩
  intro ε A hε hA
  let B := Bs ε A
  have hB : 0 < B := by dsimp [B, Bs]; positivity
  refine ⟨max (Real.exp (Real.exp (2 / B))) ((64 : ℝ) ^ (12 : ℝ)), ?_⟩
  intro N Y hN hlow hYN q _ χ hqQ hgood M Θ hM hMY hΘ₀ hΘ₁
  have hN₁ : 1 < N := by
    have hNe : Real.exp (Real.exp (2 / B)) ≤ N := (le_max_left _ _).trans hN
    exact (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans_le hNe
  have hN0 : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN₁
  have hN64 : (64 : ℝ) ^ (12 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hY64 : 64 ≤ Y := by
    calc
      _ ≤ (64 : ℝ) ^ (7 : ℝ) := by
        have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (64 : ℝ))
          (by norm_num : (1 : ℝ) ≤ 7)
        simpa only [Real.rpow_one] using hh
      _ ≤ N ^ (7 / 12 : ℝ) := by
        have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (64 : ℝ) ^ (12 : ℝ)) hN64
          (by norm_num : 0 ≤ (7 / 12 : ℝ))
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (64 : ℝ)), show (12 : ℝ) * (7 / 12) = 7 by norm_num] at hh
        exact hh
      _ ≤ N ^ (7 / 12 + ε) := Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith)
      _ ≤ Y := hlow
  have hexp : 7 / 12 + ε ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hN₁).mp
    rw [Real.rpow_one]
    exact hlow.trans hYN
  have hY₁ : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hH : 4 ≤ Hs Y ε := by
    unfold Hs
    calc
      _ = (64 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hY64 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith)
  have hHY : Hs Y ε ≤ Y := by
    unfold Hs
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY₁
      (show 1 / 3 + ε ≤ 1 by linarith)
  have hQ : 1 ≤ Qs Y ε := by
    unfold Qs
    have hh := Real.sqrt_le_sqrt hH
    rw [show Real.sqrt 4 = 2 by norm_num] at hh
    linarith
  have hQY : Qs Y ε ≤ Y := by
    have hh : Real.sqrt (Hs Y ε) ≤ Hs Y ε := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    unfold Qs
    linarith
  have hqY : (q : ℝ) ≤ Y := hqQ.trans hQY
  let h := (q : ℝ) * Qs Y ε
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hh : 1 ≤ h := by dsimp [h]; nlinarith
  change 50 * h ≤ M at hM
  have hM₀ : 0 < M := by linarith
  have hΘ : 0 < Θ := (div_pos (by linarith : 0 < h) (by positivity)).trans_le hΘ₀
  have hΘM : Θ * M ≤ 4 * h := (le_div_iff₀ hM₀).mp hΘ₁
  have hΘ' : Θ ≤ 4 / 50 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr
    have ht := mul_le_mul_of_nonneg_left hM hΘ.le
    nlinarith
  have hEnd : 3 * M + Θ * (3 * M) ≤ 2 * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hΘ' hM₀.le]
  have hLogY : (7 / 12 : ℝ) * Real.log N ≤ Real.log Y := by
    have hp := (Real.rpow_le_rpow_of_exponent_le hN₁.le
      (show (7 / 12 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hlow
    have ht := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hp
    rwa [Real.log_rpow hN0] at ht
  have hL1 : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hwidth : 1 / Real.log Y ≤ rectWidth ε A N := by
    have hlog : 2 / B ≤ Real.log (Real.log N) := by
      have hn := (Real.le_log_iff_exp_le hN0).mpr ((le_max_left _ _).trans hN)
      exact (Real.le_log_iff_exp_le hlogN).mpr hn
    have hwidth' : 2 / Real.log N ≤ rectWidth ε A N := by
      unfold rectWidth
      apply div_le_div_of_nonneg_right _ hlogN.le
      change 2 ≤ B * Real.log (Real.log N)
      exact mul_comm B _ ▸ (div_le_iff₀ hB).mp hlog
    apply le_trans _ hwidth'
    rw [div_le_div_iff₀ (by linarith) hlogN]
    linarith
  have hzeros (ρ : ℂ) (hρ : χ.LFunction ρ = 0) (hβ : 0 < ρ.re) (hβ' : ρ.re < 1) :
      1 / Real.log Y ≤ ‖ρ‖ :=
    good_character_zero_norm χ hwidth ((div_le_self zero_le_one hL1).trans (by linarith)) hgood hρ hβ hβ'
  have hmain := hMS χ (by linarith : 4 ≤ M) hΘ (hΘ'.trans (by norm_num)) hEnd
    (by linarith : 4 ≤ Y) hqY hzeros
  refine hmain.trans ?_
  have hW : 0 ≤ zeroWeight χ M Θ Y := by
    unfold zeroWeight
    rw [finsum_mem_eq_finite_toFinset_sum _ (zero_set_finite_of_height χ (1 / 2) Y)]
    exact sum_nonneg fun _ _ => by positivity
  have hLpow : Real.log Y ^ 4 ≤ Real.log N ^ 6 := by
    have hLL := Real.log_le_log hY0 hYN
    calc
      _ ≤ Real.log N ^ 4 := pow_le_pow_left₀ (by linarith) hLL 4
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  change C * M * Real.log Y ^ 4 * (zeroWeight χ M Θ Y + M * Θ + 1) ≤
    4 * C * M * Real.log N ^ 6 * (zeroWeight χ M Θ Y + h + 1)
  calc
    _ ≤ C * M * Real.log N ^ 6 * (4 * (zeroWeight χ M Θ Y + h + 1)) := by
      gcongr
      linarith
    _ = _ := by ring

end LeanLab.Halupczok2012.Split398aMinor
