import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2Aux
import LeanLab.KadiriLumley2014.Backlund200834
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
Auxiliary mass bound for `ChirreHagen2025/Decomp536aSplitMass.low_reciprocal_mass`.

The global mass bound `lemma43_zero_mass_proof` (from
`Decomp536aSplitMassP2Aux`) controls the real part sum over any finite set of
nontrivial zeros.  The verified critical line through height 200 (from
`Backlund200834`) removes the excess below 200, and a pointwise estimate bounds
the reciprocal mass above 200 by the real-part mass times `1 + 1 / (2 * 200 ^ 2)`.
-/

namespace LeanLab.ChirreHagen2025.Decomp536aSplitMassAuxQ8n4v

open LeanLab.PNTPort.ZetaZeros

/-- `log pi > 1.144729`. -/
private lemma log_pi_gt_q8n4v : (1.144729 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have e : Real.exp (1.144729 : ℝ) = Real.exp 1 * Real.exp 0.144729 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (0.144729 : ℝ)) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  have := Real.pi_gt_d6
  rw [e]; nlinarith [Real.exp_pos (0.144729 : ℝ), Real.exp_pos 1]

/-- `2 + gamma - log (4 pi) < 0.046197`. -/
private lemma mass_constant_lt_q8n4v :
    2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) < 0.046197 := by
  have hg := LeanLab.ChenExplicit.Gamma.gamma_lt
  have hl2 := Real.log_two_gt_d9
  have hlp := log_pi_gt_q8n4v
  have h4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h4]
  linarith

/-- Every strip zero of `zeta` with ordinate at most 200 has real part `1/2`. -/
private lemma re_half_of_abs_im_le_200_q8n4v {z : ℂ}
    (hz : riemannZeta z = 0) (h0 : 0 < z.re) (h1 : z.re < 1)
    (him : |z.im| ≤ 200) : z.re = 1 / 2 := by
  have hre0 : 0 ≤ z.re := h0.le
  have hre1 : z.re ≤ 1 := h1.le
  rcases le_total 0 z.im with hpos | hneg
  · have himle : z.im ≤ 200 := by rwa [abs_of_nonneg hpos] at him
    exact LeanLab.KadiriLumley2014.Task834.verified_height_through_200
      z hz hre0 hre1 hpos himle
  · have hconjz : riemannZeta (starRingEnd ℂ z) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    have hre' : (starRingEnd ℂ z).re = z.re := by simp
    have him' : (starRingEnd ℂ z).im = -z.im := by simp
    have hpos' : 0 ≤ (starRingEnd ℂ z).im := by rw [him']; linarith
    have hle' : (starRingEnd ℂ z).im ≤ 200 := by
      rw [him']; rw [abs_of_nonpos hneg] at him; linarith
    have h := LeanLab.KadiriLumley2014.Task834.verified_height_through_200
      (starRingEnd ℂ z) hconjz (by rw [hre']; exact hre0) (by rw [hre']; exact hre1)
      hpos' hle'
    rwa [hre'] at h

/-- The paired real-part weight is nonnegative in the strip. -/
private lemma paired_re_nonneg_q8n4v {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    0 ≤ (1 / z).re + (1 / (1 - z)).re := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hz1 : 1 - z ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hsz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hs1z : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hz1
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
  have hre : (1 - z).re = 1 - z.re := by simp
  rw [hre]
  exact add_nonneg (div_nonneg h0.le hsz.le) (div_nonneg (by linarith) hs1z.le)

/-- On the critical line, `Re (1 / (1 - z)) = Re (1 / z)`. -/
private lemma re_inv_one_sub_eq_q8n4v {z : ℂ} (hz : z.re = 1 / 2) :
    (1 / (1 - z)).re = (1 / z).re := by
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
  simp only [Complex.sub_re, Complex.one_re, Complex.normSq_apply, Complex.sub_im,
    Complex.one_im, hz]
  ring_nf

/-- On the critical line, `|z (z - 1)| = 1/4 + im z ^ 2`. -/
private lemma denom_eq_of_re_half_q8n4v {z : ℂ} (hz : z.re = 1 / 2) :
    ‖z * (z - 1)‖ = 1 / 4 + z.im ^ 2 := by
  have hprod : z * (z - 1) = -(((1 / 4 + z.im ^ 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz, sq] <;> ring
  rw [hprod, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- On the critical line, `1 / |z (z - 1)| = 2 Re (1 / z)`. -/
private lemma reciprocal_eq_two_re_inv_of_re_half_q8n4v {z : ℂ} (hz : z.re = 1 / 2) :
    (1 : ℝ) / ‖z * (z - 1)‖ = 2 * (1 / z).re := by
  rw [denom_eq_of_re_half_q8n4v hz]
  have hpos : (0 : ℝ) < 1 / 4 + z.im ^ 2 := by positivity
  rw [show (1 : ℝ) / (1 / 4 + z.im ^ 2) = (1 / 4 + z.im ^ 2)⁻¹ from one_div _,
      show (1 / z : ℂ) = z⁻¹ from one_div z,
      Complex.inv_re, Complex.normSq_apply]
  rw [show z.re = 1 / 2 by exact hz]
  field_simp [hpos.ne']
  ring

/-- On the critical line, the reciprocal mass equals the paired real-part weight. -/
private lemma reciprocal_eq_paired_of_re_half_q8n4v {z : ℂ} (hz : z.re = 1 / 2) :
    (1 : ℝ) / ‖z * (z - 1)‖ = (1 / z).re + (1 / (1 - z)).re := by
  rw [reciprocal_eq_two_re_inv_of_re_half_q8n4v hz, re_inv_one_sub_eq_q8n4v hz]
  ring

/-- Above ordinate 200, the reciprocal mass is at most the paired real-part weight
times `1 + 1 / (2 * 200 ^ 2)`. -/
private lemma reciprocal_norm_le_q8n4v {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (ht : 200 < |z.im|) :
    (1 : ℝ) / ‖z * (z - 1)‖ ≤
      (1 + 1 / (2 * (200 : ℝ) ^ 2)) * ((1 / z).re + (1 / (1 - z)).re) := by
  set σ : ℝ := z.re with hσdef
  set t : ℝ := z.im with htdef
  have ht_abs : (200 : ℝ) < |t| := by rw [htdef]; exact ht
  have ht_pos : 0 < t ^ 2 := by
    have : t ≠ 0 := abs_pos.mp (lt_trans (by norm_num) ht_abs)
    positivity
  have ht_ne : t ≠ 0 := abs_pos.mp (lt_trans (by norm_num) ht_abs)
  have hσ0 : 0 < σ := by rw [hσdef]; exact h0
  have hσ1 : σ < 1 := by rw [hσdef]; exact h1
  set a : ℝ := Complex.normSq z with hadef
  set b : ℝ := Complex.normSq (1 - z) with hbdef
  have ha_pos : 0 < a := by
    rw [hadef]
    apply Complex.normSq_pos.mpr
    intro hz
    have h0' : (0 : ℝ) < z.re := by simpa [hσdef] using h0
    rw [hz] at h0'; simp at h0'
  have hb_pos : 0 < b := by
    rw [hbdef]
    apply Complex.normSq_pos.mpr
    intro hz; have := congr_arg Complex.re hz; simp at this; linarith
  have ha_eq : a = σ ^ 2 + t ^ 2 := by
    rw [hadef]; simp only [Complex.normSq_apply, hσdef, htdef]; ring
  have hb_eq : b = (1 - σ) ^ 2 + t ^ 2 := by
    rw [hbdef]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hσdef, htdef]
    ring
  have hnormSq_sub : Complex.normSq (z - 1) = b := by
    have : z - 1 = -(1 - z) := by ring
    rw [this, Complex.normSq_neg, hbdef]
  have hnorm : ‖z * (z - 1)‖ = Real.sqrt (a * b) := by
    rw [show ‖z * (z - 1)‖ = Real.sqrt (Complex.normSq (z * (z - 1))) from
      Complex.norm_def _, Complex.normSq_mul, hnormSq_sub, ← hadef]
  have hA : (1 / z).re + (1 / (1 - z)).re =
      ((σ * (1 - σ) + t ^ 2) / (a * b)) := by
    rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
    have hnormz : Complex.normSq z = a := hadef.symm
    have hnorm1z : Complex.normSq (1 - z) = b := hbdef.symm
    rw [hnormz, hnorm1z]
    have hre1 : (1 - z).re = 1 - σ := by
      simp only [Complex.sub_re, Complex.one_re, hσdef]
    have hrez : z.re = σ := hσdef.symm
    rw [hre1, hrez, ha_eq, hb_eq]
    have hd1 : σ ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hd2 : (1 - σ) ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  set U : ℝ := σ * (1 - σ) + t ^ 2 with hUdef
  have hU_nonneg : 0 ≤ U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith [ht_pos]
  have hU_pos : 0 < U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith [ht_pos]
  have hU_ge : t ^ 2 ≤ U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    linarith
  have hcross : (1 - 2 * σ) ^ 2 ≤ 1 := by
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith
  have hab_eq : a * b = U ^ 2 + t ^ 2 * (1 - 2 * σ) ^ 2 := by
    rw [ha_eq, hb_eq, hUdef]
    ring
  have hsqrt_le : Real.sqrt (a * b) ≤ U * (1 + 1 / (2 * t ^ 2)) := by
    have hsplit : (U * (1 + 1 / (2 * t ^ 2))) ^ 2 =
        U ^ 2 + U ^ 2 * (1 / t ^ 2 + 1 / (4 * t ^ 4)) := by
      field_simp [ht_ne]
      ring
    have hsquare : a * b ≤ (U * (1 + 1 / (2 * t ^ 2))) ^ 2 := by
      rw [hab_eq, hsplit]
      have h1 : t ^ 2 * (1 - 2 * σ) ^ 2 ≤ t ^ 2 := by
        calc t ^ 2 * (1 - 2 * σ) ^ 2 ≤ t ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hcross ht_pos.le
          _ = t ^ 2 := mul_one _
      have h2 : t ^ 2 ≤ U ^ 2 * (1 / t ^ 2) := by
        have hdiv : t ^ 2 ≤ U ^ 2 / t ^ 2 := by
          rw [le_div_iff₀ ht_pos]
          have hsq : t ^ 2 * t ^ 2 ≤ U ^ 2 := by
            have := mul_le_mul hU_ge hU_ge ht_pos.le hU_nonneg
            simpa [sq] using this
          simpa [mul_comm, mul_left_comm, mul_assoc] using hsq
        calc t ^ 2 ≤ U ^ 2 / t ^ 2 := hdiv
          _ = U ^ 2 * (1 / t ^ 2) := by rw [div_eq_mul_one_div]
      have h3 : U ^ 2 * (1 / t ^ 2) ≤ U ^ 2 * (1 / t ^ 2 + 1 / (4 * t ^ 4)) := by
        have hnn : 0 ≤ 1 / (4 * t ^ 4) := by positivity
        have hle2 : 1 / t ^ 2 ≤ 1 / t ^ 2 + 1 / (4 * t ^ 4) := by linarith
        exact mul_le_mul_of_nonneg_left hle2 (sq_nonneg U)
      linarith
    have hc_t : 0 ≤ 1 + 1 / (2 * t ^ 2) := by
      have hdiv : 0 ≤ 1 / (2 * t ^ 2) :=
        div_nonneg zero_le_one (by nlinarith [ht_pos])
      linarith
    have hnonneg : 0 ≤ U * (1 + 1 / (2 * t ^ 2)) :=
      mul_nonneg hU_nonneg hc_t
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsquare
  have hsqrt_le_200 : Real.sqrt (a * b) ≤ U * (1 + 1 / (2 * (200 : ℝ) ^ 2)) := by
    refine hsqrt_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ hU_pos.le
    have hsq200 : (200 : ℝ) ^ 2 ≤ t ^ 2 := by
      have habs : (200 : ℝ) ≤ |t| := le_of_lt ht_abs
      have hm := mul_le_mul habs habs (by norm_num) (abs_nonneg t)
      simpa [sq_abs, sq] using hm
    have hden : 2 * (200 : ℝ) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have hinv : 1 / (2 * t ^ 2) ≤ 1 / (2 * (200 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith
  rw [hnorm, hA]
  have hs_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  have hab_sq : a * b = Real.sqrt (a * b) ^ 2 :=
    (Real.sq_sqrt (mul_nonneg ha_pos.le hb_pos.le)).symm
  have hRHS_eq : (1 + 1 / (2 * (200 : ℝ) ^ 2)) * (U / (a * b)) =
      (1 + 1 / (2 * (200 : ℝ) ^ 2)) * (U / Real.sqrt (a * b) ^ 2) := by
    conv_lhs => rw [hab_sq]
  rw [hRHS_eq]
  have hfold : (1 + 1 / (2 * (200 : ℝ) ^ 2)) *
      (U / Real.sqrt (a * b) ^ 2) =
      ((1 + 1 / (2 * (200 : ℝ) ^ 2)) * U) / Real.sqrt (a * b) ^ 2 := by
    rw [mul_div_assoc']
  rw [hfold]
  rw [div_le_div_iff₀ hs_pos (pow_pos hs_pos 2)]
  have hmul := mul_le_mul_of_nonneg_right hsqrt_le_200 hs_pos.le
  calc (1 : ℝ) * Real.sqrt (a * b) ^ 2
      = Real.sqrt (a * b) * Real.sqrt (a * b) := by ring
    _ ≤ (U * (1 + 1 / (2 * (200 : ℝ) ^ 2))) * Real.sqrt (a * b) := hmul
    _ = ((1 + 1 / (2 * (200 : ℝ) ^ 2)) * U) * Real.sqrt (a * b) := by ring

/-- The paired weight sum on a reflection-symmetric finite zero set equals the
global real-part sum. -/
private lemma sum_paired_eq_q8n4v (S : Finset ℂ)
    (hSsymm : ∀ z ∈ S, 1 - z ∈ S)
    (hSre : ∀ z ∈ S, 0 < z.re ∧ z.re < 1)
    (_hSzero : ∀ z ∈ S, riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((1 / z).re + (1 / (1 - z)).re)) =
      ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re) := by
  classical
  have hsplit : (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((1 / z).re + (1 / (1 - z)).re)) =
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re) +
        (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz; ring
  have hchange : (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re) =
      ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re := by
    have hinj : Set.InjOn (fun z : ℂ => 1 - z) (S : Set ℂ) := by
      intro a _ b _ hab
      have h := congrArg (fun w : ℂ => 1 - w) hab
      simpa using h
    have himage : S.image (fun z : ℂ => 1 - z) = S := by
      ext w
      constructor
      · intro hw
        rw [Finset.mem_image] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        exact hSsymm z hz
      · intro hw
        exact Finset.mem_image.mpr ⟨1 - w, hSsymm w hw, by ring⟩
    calc (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re)
        = ∑ z ∈ S.image (fun z : ℂ => 1 - z),
            (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re := by rw [himage]
      _ = ∑ z ∈ S, (analyticOrderNatAt riemannZeta (1 - z) : ℝ) *
            (1 / (1 - (1 - z))).re := by
          rw [Finset.sum_image hinj]
      _ = ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re := by
          apply Finset.sum_congr rfl
          intro z hz
          have hzre := hSre z hz
          rw [LeanLab.PNTPort.ZetaZeros.ord_one_sub hzre.1 hzre.2]
          have h1 : 1 - (1 - z) = z := by ring
          rw [h1]
  rw [hsplit, hchange, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz; ring

/-- The exact statement of `Decomp536aSplitMass.low_reciprocal_mass`. -/
theorem low_reciprocal_mass_aux_q8n4v (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2.44 * 10 ^ 12) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0462 := by
  classical
  set S : Finset ℂ := s ∪ s.image (fun w : ℂ => 1 - w) with hSdef
  have hs_sub : s ⊆ S := by rw [hSdef]; exact Finset.subset_union_left
  have hS_zero : ∀ z ∈ S, riemannZeta z = 0 := by
    intro z hz
    rw [hSdef, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact (hs z hz).1
    · obtain ⟨hz0, hzre0, hzre1, -⟩ := hs w hw
      exact LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hzre0 hzre1 hz0
  have hS_re : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 := by
    intro z hz
    rw [hSdef, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact ⟨(hs z hz).2.1, (hs z hz).2.2.1⟩
    · obtain ⟨-, hzre0, hzre1, -⟩ := hs w hw
      simp only [Complex.sub_re, Complex.one_re]
      constructor <;> linarith
  have hS_symm : ∀ z ∈ S, 1 - z ∈ S := by
    intro z hz
    rw [hSdef, Finset.mem_union, Finset.mem_image] at hz ⊢
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
    · left
      simpa [sub_sub_cancel] using hw
  let f : ℂ → ℝ := fun z =>
    (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖
  let g : ℂ → ℝ := fun z =>
    (analyticOrderNatAt riemannZeta z : ℝ) * ((1 / z).re + (1 / (1 - z)).re)
  have hf_nonneg : ∀ z : ℂ, 0 ≤ f z := by
    intro z; dsimp [f]
    exact div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hg_nonneg : ∀ z ∈ S, 0 ≤ g z := by
    intro z hz; dsimp [g]
    exact mul_nonneg (Nat.cast_nonneg _) (paired_re_nonneg_q8n4v (hS_re z hz).1 (hS_re z hz).2)
  have hsin : (∑ z ∈ s, f z) ≤ ∑ z ∈ S, f z :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun z _ _ => hf_nonneg z)
  have hAsum := sum_paired_eq_q8n4v S hS_symm hS_re hS_zero
  have hglobal :
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) ≤
        2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) :=
    LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_zero_mass_proof S
      (fun z hz => ⟨hS_zero z hz, (hS_re z hz).1, (hS_re z hz).2⟩)
  let p : ℂ → Prop := fun z => |z.im| ≤ 200
  have hSlow_eq :
      (∑ z ∈ S.filter p, f z) = ∑ z ∈ S.filter p, g z := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.mem_filter] at hz
    have hzre := re_half_of_abs_im_le_200_q8n4v (hS_zero z hz.1)
      (hS_re z hz.1).1 (hS_re z hz.1).2 hz.2
    dsimp [f, g]
    rw [div_eq_mul_one_div, reciprocal_eq_paired_of_re_half_q8n4v hzre]
  set c : ℝ := 1 + 1 / (2 * (200 : ℝ) ^ 2) with hcdef
  have hc_ge : 1 ≤ c := by rw [hcdef]; norm_num
  have hc_nonneg : 0 ≤ c := by linarith
  have hShigh_le :
      (∑ z ∈ S.filter (fun z => ¬ p z), f z) ≤
        c * ∑ z ∈ S.filter (fun z => ¬ p z), g z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzS, hzgt⟩ := hz
    have hineq := reciprocal_norm_le_q8n4v (hS_re z hzS).1 (hS_re z hzS).2
      (lt_of_not_ge hzgt)
    dsimp [f, g]
    have hord : 0 ≤ (analyticOrderNatAt riemannZeta z : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖
        = (analyticOrderNatAt riemannZeta z : ℝ) * (1 / ‖z * (z - 1)‖) := by
            rw [div_eq_mul_one_div]
      _ ≤ (analyticOrderNatAt riemannZeta z : ℝ) *
            (c * ((1 / z).re + (1 / (1 - z)).re)) := by
            exact mul_le_mul_of_nonneg_left hineq hord
      _ = c * ((analyticOrderNatAt riemannZeta z : ℝ) *
            ((1 / z).re + (1 / (1 - z)).re)) := by ring
  have htotal_g :
      (∑ z ∈ S, g z) =
        (∑ z ∈ S.filter p, g z) + ∑ z ∈ S.filter (fun z => ¬ p z), g z := by
    exact (Finset.sum_filter_add_sum_filter_not S p g).symm
  have hsplit_f :
      (∑ z ∈ S, f z) =
        (∑ z ∈ S.filter p, f z) + ∑ z ∈ S.filter (fun z => ¬ p z), f z := by
    exact (Finset.sum_filter_add_sum_filter_not S p f).symm
  have hSlow_nonneg : 0 ≤ ∑ z ∈ S.filter p, g z :=
    Finset.sum_nonneg (fun z hz => by
      rw [Finset.mem_filter] at hz
      exact hg_nonneg z hz.1)
  have hCbound := mass_constant_lt_q8n4v
  have hnum : c * 0.046197 < 0.0462 := by
    rw [hcdef]; norm_num
  calc (∑ z ∈ s, f z)
      ≤ ∑ z ∈ S, f z := hsin
    _ = (∑ z ∈ S.filter p, f z) + ∑ z ∈ S.filter (fun z => ¬ p z), f z := hsplit_f
    _ ≤ c * ((∑ z ∈ S.filter p, g z) +
          ∑ z ∈ S.filter (fun z => ¬ p z), g z) := by
        rw [hSlow_eq]
        have : c * ((∑ z ∈ S.filter p, g z) +
            ∑ z ∈ S.filter (fun z => ¬ p z), g z) =
            c * (∑ z ∈ S.filter p, g z) +
              c * ∑ z ∈ S.filter (fun z => ¬ p z), g z := by ring
        rw [this]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hc_ge hSlow_nonneg)
          hShigh_le
    _ = c * (∑ z ∈ S, g z) := by rw [← htotal_g]
    _ = c * (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) := by
        dsimp only [g]
        rw [hAsum]
    _ ≤ c * (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hglobal hc_nonneg
    _ ≤ c * 0.046197 := mul_le_mul_of_nonneg_left hCbound.le hc_nonneg
    _ ≤ 0.0462 := hnum.le

end LeanLab.ChirreHagen2025.Decomp536aSplitMassAuxQ8n4v

