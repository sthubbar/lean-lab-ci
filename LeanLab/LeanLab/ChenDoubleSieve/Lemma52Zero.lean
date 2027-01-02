import LeanLab.ChenDoubleSieve.Burst8P2
import LeanLab.ChenDoubleSieve.I2Range

/-!
# Range repair for Wu 2004 Lemma 5.2 and Proposition 4

Source: https://arxiv.org/abs/0705.1652, pages 15 and 25 to 30.
AI wrote the Lean code. Binary Goldbach is open.
-/

set_option maxHeartbeats 1000000

noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace LeanLab.ChenDoubleSieve.Lemma52Zero
open Wu04Functional Burst8P2

/-- With real correction representatives available at every sufficiently small positive
parameter, the unrestricted Lemma 5.2 statement fails even for the zero extension.
Its first double integral can see values of the upper correction below one.
Source for the inequality and its parameter range is Wu 2004 page 25.
CONDITIONAL ON the real correction representative input. -/
theorem not_lemma52_zero {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f)
    (hreal : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ H h : ℝ → ℝ, RepresentsCorrections F f δ H h) :
    ¬ (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ p : Params, Admissible3 p.s p.sp →
        p.s ≤ p.k3 → p.k3 < p.k2 → p.k2 < p.k1 → p.k1 ≤ p.sp →
        Psi2 ω p + 4 / 5 * H p.sp + 1 / 5 * H p.k1 +
          1 / 5 * (∫ t in (1 - 1 / p.s)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * (∫ t in (1 - 1 / p.k2)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * (∫ t in (1 - 1 / p.k3)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * D1 H p + 1 / 5 * D2 H p + 1 / 5 * D3 H p ≤ H p.s) := by
  rintro ⟨d, hd, h52⟩
  obtain ⟨d', hd', hR⟩ := hreal
  let δ := min d d' / 2
  have hδ : 0 < δ := div_pos (lt_min hd hd') (by norm_num)
  have hδmin : δ < min d d' := by
    dsimp [δ]
    linarith [lt_min hd hd']
  obtain ⟨H, h, hrep⟩ := hR δ hδ (hδmin.trans_le (min_le_right _ _))
  let p : Params := ⟨2, 4, 4, 5 / 2, 2⟩
  let a : ℝ := 1 / 4
  let b : ℝ := 2 / 5
  have hab : a ≤ b := by norm_num [a, b]
  let interval := Ioc a b
  let μ : Measure ℝ := volume.restrict interval
  let weight (G : ℝ → ℝ) (z : ℝ × ℝ) :=
    if z.1 ≤ z.2 then G (4 - 4 * z.1 - 4 * z.2) / (z.1 * (z.2 * (1 - z.1 - z.2)))
    else 0
  have hden (z : ℝ × ℝ) (hz : z ∈ interval ×ˢ interval) :
      1 / 80 ≤ z.1 * (z.2 * (1 - z.1 - z.2)) := by
    rcases hz with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    norm_num [a, b] at h₁ h₂ h₃ h₄
    have hinner : (1 : ℝ) / 5 ≤ 1 - z.1 - z.2 := by linarith
    calc
      1 / 80 = (1 / 4) * ((1 / 4) * (1 / 5)) := by norm_num
      _ ≤ _ := mul_le_mul h₁.le
        (mul_le_mul h₃.le hinner (by norm_num) (by linarith)) (by positivity) (by linarith)
  have hweight {G : ℝ → ℝ} (hm : Measurable G) {C : ℝ} (hC : 0 ≤ C)
      (hb : ∀ x, ‖G x‖ ≤ C) : Integrable (weight G) (μ.prod μ) := by
    have hm' : Measurable (weight G) := by
      apply Measurable.ite (measurableSet_le measurable_fst measurable_snd) _ measurable_const
      exact (hm.comp (by fun_prop)).div (by fun_prop)
    apply Integrable.of_bound hm'.aestronglyMeasurable (C * 80)
    change ∀ᵐ z ∂((volume.restrict interval).prod (volume.restrict interval)),
      ‖weight G z‖ ≤ C * 80
    rw [Measure.prod_restrict]
    apply ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    intro z hz
    by_cases htu : z.1 ≤ z.2
    · have hd := hden z hz
      have hd0 : 0 < z.1 * (z.2 * (1 - z.1 - z.2)) := lt_of_lt_of_le (by norm_num) hd
      simp only [weight, htu, ite_true, norm_div, Real.norm_of_nonneg hd0.le]
      apply (div_le_div_of_nonneg_right (hb _) hd0.le).trans
      calc
        C / _ ≤ C / (1 / 80) := div_le_div_of_nonneg_left hC (by norm_num) hd
        _ = C * 80 := by ring
    · simpa [weight, htu] using mul_nonneg hC (by norm_num : (0 : ℝ) ≤ 80)
  -- Rewrite the triangle integral over a product of restricted measures.
  have hd1 {G : ℝ → ℝ} (hi : Integrable (weight G) (μ.prod μ)) :
      D1 G p = ∫ z, weight G z ∂(μ.prod μ) := by
    have ea : 1 / p.sp = a := by norm_num [p, a]
    have eb : 1 / p.k2 = b := by norm_num [p, b]
    unfold D1
    rw [ea, eb, integral_prod _ hi, intervalIntegral.integral_of_le hab]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change t ∈ Ioc a b at ht
    change 1 / t * (∫ u in t..b, G (4 - 4 * t - 4 * u) / (u * (1 - t - u))) =
      ∫ u in Ioc a b, weight G (t, u)
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_const_mul,
      ← integral_indicator_Icc ht.1.le ht.2 le_rfl]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    by_cases htu : t ≤ u
    · rw [indicator_of_mem (mem_Icc.mpr ⟨htu, hu.2⟩)]
      simp only [weight, htu, ite_true, div_eq_mul_inv, mul_inv]
      ring
    · rw [indicator_of_notMem (fun hm : u ∈ Icc t b => htu hm.1)]
      simp [weight, htu]
  let clamp (x : ℝ) := max 1 (min 3 x)
  have hclamp (x : ℝ) : clamp x ∈ Icc (1 : ℝ) 3 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let base (x : ℝ) := H (clamp x)
  let bump (x : ℝ) : ℝ := if x < 1 then 1 else 0
  have hanti := corollary1_low hF hrep
  have hbase : Antitone base := fun x y hxy =>
    hanti (hclamp x) (hclamp y) (max_le_max_left _ (min_le_min_left _ hxy))
  have hbump : Measurable bump :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hbi : Integrable (weight bump) (μ.prod μ) := by
    apply hweight hbump zero_le_one
    intro x
    by_cases hx : x < 1 <;> simp [bump, hx]
  have hgi : Integrable (weight base) (μ.prod μ) := by
    let C := max ‖H 1‖ ‖H 3‖
    have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
    apply hweight hbase.measurable hC
    intro x
    have hlow := hanti (hclamp x) (right_mem_Icc.mpr (by norm_num)) (hclamp x).2
    have hhigh := hanti (left_mem_Icc.mpr (by norm_num)) (hclamp x) (hclamp x).1
    have hC1 : |H 1| ≤ C := by simpa only [C, Real.norm_eq_abs] using le_max_left ‖H 1‖ ‖H 3‖
    have hC3 : |H 3| ≤ C := by simpa only [C, Real.norm_eq_abs] using le_max_right ‖H 1‖ ‖H 3‖
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_of_abs_le hC3).trans hlow, hhigh.trans (le_of_abs_le hC1)⟩
  -- This rectangle gives positive measure to arguments below one.
  let mass := ∫ z, weight bump z ∂(μ.prod μ)
  have hmpos : 0 < mass := by
    have hnn : 0 ≤ᵐ[μ.prod μ] weight bump := by
      change ∀ᵐ z ∂((volume.restrict interval).prod (volume.restrict interval)),
        0 ≤ weight bump z
      rw [Measure.prod_restrict]
      apply ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      intro z hz
      by_cases htu : z.1 ≤ z.2
      · have hd := hden z hz
        simp only [weight, htu, ite_true]
        apply div_nonneg _ (le_trans (by norm_num) hd)
        by_cases hx : 4 - 4 * z.1 - 4 * z.2 < 1 <;> simp [bump, hx]
      · simp [weight, htu]
    apply (integral_pos_iff_support_of_nonneg_ae hnn hbi).2
    let P := Ioc (19 / 50 : ℝ) (39 / 100) ×ˢ Ioc (39 / 100 : ℝ) (2 / 5)
    have hPsub : P ⊆ interval ×ˢ interval := by
      rintro ⟨t, u⟩ ⟨⟨ht₁, ht₂⟩, ⟨hu₁, hu₂⟩⟩
      exact ⟨⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
        ⟨by dsimp [a]; linarith, hu₂⟩⟩
    have hsubset : P ⊆ Function.support (weight bump) := by
      rintro ⟨t, u⟩ (hz : (t, u) ∈ P)
      have hd := hden (t, u) (hPsub hz)
      rcases hz with ⟨⟨ht₁, ht₂⟩, ⟨hu₁, hu₂⟩⟩
      have htu : t ≤ u := ht₂.trans hu₁.le
      have htuv : 4 - 4 * t - 4 * u < 1 := by linarith
      apply Function.mem_support.mpr
      simp only [weight, htu, ite_true, bump, htuv]
      exact (one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hd)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsubset)
    change 0 < ((volume.restrict interval).prod (volume.restrict interval)) P
    rw [Measure.prod_restrict, Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc),
      inter_eq_left.mpr hPsub]
    unfold P
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  -- Changing the representative below one preserves its defining equalities.
  let extend (c x : ℝ) := if x < 1 then H 1 + c else H x
  have hagree (c : ℝ) {x : ℝ} (hx : 1 ≤ x) : extend c x = H x := ite_eq_right (not_lt.mpr hx)
  have hrep' (c : ℝ) : RepresentsCorrections F f δ (extend c) h := by
    intro x hx
    rw [hagree c hx.1]
    exact hrep x hx
  have hlocal (c x : ℝ) (hx : x ≤ 3) : extend c x = base x + c * bump x := by
    rw [show base x = H (max 1 x) by simp [base, clamp, min_eq_right hx]]
    by_cases hx' : x < 1
    · simp [extend, bump, hx', max_eq_left hx'.le]
    · simp [extend, bump, hx', max_eq_right (not_lt.mp hx')]
  have hshift (c : ℝ) : D1 (extend c) p = D1 base p + c * mass := by
    let G (x : ℝ) := base x + c * bump x
    have hw (z : ℝ × ℝ) : weight G z = weight base z + c * weight bump z := by
      by_cases htu : z.1 ≤ z.2 <;> simp [weight, htu, G, add_div, mul_div_assoc]
    have hfun : weight G = fun z => weight base z + c * weight bump z := funext hw
    have hi : Integrable (weight G) (μ.prod μ) := by
      rw [hfun]
      exact hgi.add (hbi.const_mul c)
    have hcongr : D1 (extend c) p = D1 G p := by
      have ea : 1 / p.sp = a := by norm_num [p, a]
      have eb : 1 / p.k2 = b := by norm_num [p, b]
      unfold D1
      rw [ea, eb]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      apply congrArg (fun v : ℝ => 1 / t * v)
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.2] at hu
      have hx : p.sp - p.sp * t - p.sp * u ≤ 3 := by
        change 4 - 4 * t - 4 * u ≤ 3
        have ht₀ : (1 : ℝ) / 4 ≤ t := ht.1
        linarith [hu.1]
      exact congrArg (fun y : ℝ => y / (u * (1 - t - u))) (hlocal c _ hx)
    rw [hcongr, hd1 hi, hd1 hgi, hfun,
      integral_add hgi (hbi.const_mul c), integral_const_mul]
  have hD2 (G : ℝ → ℝ) : D2 G p = 0 := by simp [D2, p]
  have hD3 (G : ℝ → ℝ) : D3 G p = 0 := by simp [D3, p]
  have hh (c : ℝ) := h52 δ hδ (hδmin.trans_le (min_le_left _ _))
    (extend c) h (hrep' c) p (by norm_num [Admissible3, p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  simp only [hshift, hD2, hD3,
    hagree _ (show 1 ≤ p.sp by norm_num [p]),
    hagree _ (show 1 ≤ p.k1 by norm_num [p]),
    hagree _ (show 1 ≤ p.s by norm_num [p])] at hh
  let B := Psi2 ω p + 4 / 5 * H p.sp + 1 / 5 * H p.k1 +
    1 / 5 * (∫ t in (1 - 1 / p.s)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
    1 / 5 * (∫ t in (1 - 1 / p.k2)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
    1 / 5 * (∫ t in (1 - 1 / p.k3)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
    1 / 5 * D1 base p
  let c := 5 * (H p.s - B + 1) / mass
  have hc : c * mass = 5 * (H p.s - B + 1) := div_mul_cancel₀ _ hmpos.ne'
  have he := hh c
  rw [hc] at he
  dsimp only [B] at he
  linarith

/-- LEAF: Wu 2004 Lemma 5.2, page 25, with Psi2 on page 26. Class HARD.
Buchstab's function is zero below one. The parameter range is that of Proposition 4
on page 15, so all three double integrals sample the represented upper correction. -/
theorem lemma52_zero_on_admissible4 {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f)
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → ∀ p : Params, Admissible4 p →
        Psi2 ω p + 4 / 5 * H p.sp + 1 / 5 * H p.k1 +
          1 / 5 * (∫ t in (1 - 1 / p.s)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * (∫ t in (1 - 1 / p.k2)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * (∫ t in (1 - 1 / p.k3)..(1 - 1 / p.sp), h (p.sp * t) / (t * (1 - t))) +
          1 / 5 * D1 H p + 1 / 5 * D2 H p + 1 / 5 * D3 H p ≤ H p.s := by
  sorry

/-- Wu 2004 Proposition 4, page 15, display 3.22. The proof on pages 29 and 30
uses displays 6.5 to 6.8 within the range of Proposition 4.
CONDITIONAL ON `lemma52_zero_on_admissible4` and the upper and lower sieve inputs
to `lemma61_eq2` and `lemma61_eq3`. -/
theorem proposition4_zero {F f ω : ℝ → ℝ} (hF : IsLinearSieve F f)
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ H h : ℝ → ℝ,
      RepresentsCorrections F f δ H h → Proposition4 H ω := by
  obtain ⟨d1, hd1, h52⟩ := lemma52_zero_on_admissible4 hF hω hz
  obtain ⟨d2, hd2, h62⟩ := lemma61_eq2 hF
  obtain ⟨d3, hd3, h63⟩ := lemma61_eq3 hF
  refine ⟨min d1 (min d2 d3), lt_min hd1 (lt_min hd2 hd3),
    fun δ hδ hδ' H h hR p hp => ?_⟩
  have e1 : δ < d1 := hδ'.trans_le (min_le_left _ _)
  have e2 : δ < d2 := hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : δ < d3 := hδ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdec := corollary1_low hF hR
  obtain ⟨s, sp, k1, k2, k3⟩ := p
  obtain ⟨hs, hsp, hspMax, hk1, hk1sp, hsk3, hk32, hk21, hgap, _⟩ := adm4_facts hp
  have q52 := h52 δ hδ e1 H h hR ⟨s, sp, k1, k2, k3⟩ hp
  have q62s : (∫ t in (1 : ℝ)..3, H t * kernel62 sp t) ≤ H sp :=
    h62 δ hδ e2 H h hR sp hsp hspMax
  have q62k : (∫ t in (1 : ℝ)..3, H t * kernel62 k1 t) ≤ H k1 :=
    h62 δ hδ e2 H h hR k1 hk1 (hk1sp.trans hspMax)
  have h63' := h63 δ hδ e3 H h hR
  have hk2sp : k2 < sp := hk21.trans_le hk1sp
  have hk3sp : k3 < sp := hk32.trans hk2sp
  have hssp : s < sp := hsk3.trans_lt hk3sp
  have hsp0 : 0 < sp := by linarith [hsp]
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y → sp - sp / x ≤ sp - sp / y := fun x y hx hxy => by
    have : sp / y ≤ sp / x := div_le_div_of_nonneg_left hsp0.le hx hxy
    linarith
  have q3s := eq3_at h63' hs hssp hspMax hgap
  have q32 := eq3_at h63' (by linarith [hs, hsk3, hk32]) hk2sp hspMax
    ((hgap).trans (hmono s k2 (by linarith [hs]) (by linarith [hsk3, hk32])))
  have q33 := eq3_at h63' (by linarith [hs, hsk3]) hk3sp hspMax
    ((hgap).trans (hmono s k3 (by linarith [hs]) hsk3))
  rw [eq66 hdec hp, eq67 hdec hp, eq68 hdec hp] at q52
  -- Check integrability before summing the eleven kernel contributions.
  have hk3 : 2 ≤ k3 := by linarith [hs, hsk3]
  have hk2 : 2 ≤ k2 := by linarith [hs, hsk3, hk32]
  let K : Fin 11 → ℝ → ℝ := ![kernel62 sp, kernel62 k1, kernel63a sp, kernel63b s sp,
    kernel63a sp, kernel63b k2 sp, kernel63a sp, kernel63b k3 sp,
    L66 ⟨s, sp, k1, k2, k3⟩, L1 ⟨s, sp, k1, k2, k3⟩, L2 ⟨s, sp, k1, k2, k3⟩]
  let c : Fin 11 → ℝ := ![4, 1, log ((sp - 1) / (s - 1)), 1, log ((sp - 1) / (k2 - 1)), 1,
    log ((sp - 1) / (k3 - 1)), 1, 1, 1, 1]
  have hK : ∀ i : Fin 11, IntervalIntegrable (K i) volume 1 3 := by
    intro i
    fin_cases i
    · exact kernel62_integrable hsp
    · exact kernel62_integrable hk1
    · exact kernel63a_integrable (sp - 2)
    · exact kernel63b_integrable hs
    · exact kernel63a_integrable (sp - 2)
    · exact kernel63b_integrable hk2
    · exact kernel63a_integrable (sp - 2)
    · exact kernel63b_integrable hk3
    · exact L66_integrable hp
    · exact L1_integrable hp
    · exact L2_integrable hp
  have hHK : ∀ i ∈ (Finset.univ : Finset (Fin 11)),
      IntervalIntegrable (fun t => c i * (H t * K i t)) volume 1 3 :=
    fun i _ => (Burst4Split.product_integrable hdec (hK i)).const_mul (c i)
  -- Combine the kernels away from their shared endpoints.
  have hnull : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∉ ({sp - 2, sp - sp / k2 - 1, sp - sp / k1 - sp / k2} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  have key : (∫ t in (1 : ℝ)..3, H t * Xi2 ⟨s, sp, k1, k2, k3⟩ t) =
      1 / 5 * ∑ i, c i * ∫ t in (1 : ℝ)..3, H t * K i t := by
    have hc : (∫ t in (1 : ℝ)..3, H t * Xi2 ⟨s, sp, k1, k2, k3⟩ t) =
        ∫ t in (1 : ℝ)..3, 1 / 5 * ∑ i, c i * (H t * K i t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hnull] with t ht hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hI
      rw [Xi2_split hp hI.1.le ht.1 ht.2.1 ht.2.2]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, K, c, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      ring
    rw [hc, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hHK]
    simp only [intervalIntegral.integral_const_mul]
  show Psi2 ω ⟨s, sp, k1, k2, k3⟩ + (∫ t in (1 : ℝ)..3, H t * Xi2 ⟨s, sp, k1, k2, k3⟩ t) ≤ H s
  rw [key]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, K, c, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  dsimp only at q52
  linarith

end LeanLab.ChenDoubleSieve.Lemma52Zero
