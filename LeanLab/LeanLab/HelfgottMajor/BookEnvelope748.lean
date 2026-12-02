import LeanLab.HelfgottMajor.S16LargeSide
import LeanLab.HelfgottMajor.BookT143All

/-! The decreasing majorant in Helfgott Part IV Lemma 16.14.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Real Set MeasureTheory S16LargeSide

/-- At the book threshold the exponent times the height is at least one half. -/
theorem book_exponential_rate {δ t : ℝ} (hδ : δ ≠ 0) (ht : max (4*π*|δ|) 40 ≤ t) :
    1/2 ≤ BookE.E (t/(π*δ)^2)*t := by
  let r := t/(π*δ)^2
  have ht40 : 40 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hd : 0 < (π*δ)^2 := sq_pos_of_ne_zero (mul_ne_zero pi_pos.ne' hδ)
  have hr : 0 < r := div_pos ht0 hd
  have htest : 125/(8*π^2) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  have hh := BookT143All.E_mono (show 125/(8*π^2) ∈ Ioi (0:ℝ) from Set.mem_Ioi.mpr (by positivity : (0:ℝ) < 125/(8*π^2)))
    (show (2:ℝ) ∈ Ioi 0 by norm_num) htest
  have h2 : (0.16:ℝ) ≤ BookE.E 2 := by linarith only [hh,BookE.E_c4]
  change 1/2 ≤ BookE.E r*t
  by_cases hsmall : r ≤ 2
  · have hv := BookL1523.lemma_15_23 (show r∈Ioi (0:ℝ) from hr)
      (show (2:ℝ) ∈ Ioi 0 by norm_num) hsmall
    change BookE.E 2/2 ≤ BookE.E r/r at hv
    have he : 0.08*r ≤ BookE.E r := (le_div_iff₀ hr).mp (by linarith only [h2,hv])
    have hab := pow_le_pow_left₀ (by positivity : 0 ≤ 4*π*|δ|) ((le_max_left _ _).trans ht) 2
    have hrt : 16 ≤ r*t := by
      dsimp [r]
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      simpa only [mul_pow,sq_abs] using (by nlinarith only [hab] : 16*(π^2*|δ|^2) ≤ t*t)
    linarith only [mul_le_mul_of_nonneg_right he ht0.le,hrt]
  · have he := BookT143All.E_mono (show (2:ℝ)∈Ioi 0 by norm_num)
      (show r∈Ioi (0:ℝ) from hr) (le_of_not_ge hsmall)
    nlinarith only [mul_le_mul_of_nonneg_right (h2.trans he) ht0.le,ht40]

/-- The majorant of display 16.34 decreases on the full ray in Lemma 16.14. -/
theorem book_envelope_antitone_proved (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4*π*|δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Ici T) := by
  intro x hx y hy hxy
  have hx40 : 40 ≤ x := (le_max_right _ _).trans (hT.trans hx)
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := hx0.trans_le hxy
  have hd : 0 < (π*δ)^2 := sq_pos_of_ne_zero (mul_ne_zero pi_pos.ne' hδ)
  let c := BookE.E (x/(π*δ)^2)
  let b := BookE.E (y/(π*δ)^2)
  have hcx : 1/2 ≤ c*x := book_exponential_rate hδ (hT.trans hx)
  have hc : 0 ≤ c := by by_contra! h; linarith [mul_neg_of_neg_of_pos h hx0]
  have hcb : c ≤ b := BookT143All.E_mono (show x/(π*δ)^2∈Ioi (0:ℝ) from div_pos hx0 hd)
    (show y/(π*δ)^2∈Ioi (0:ℝ) from div_pos hy0 hd) (div_le_div_of_nonneg_right hxy hd.le)
  have he : exp (-b*y) ≤ exp (-c*x) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul hcb hxy hx0.le (hc.trans hcb)]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hr : y/x-1 ≤ 2*c*(y-x) := by
    rw [sub_le_iff_le_add,div_le_iff₀ hx0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr hxy)]
  have hs : sqrt y * exp (-b*y) ≤ sqrt x * exp (-c*x) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy0,Real.rpow_def_of_pos hx0,
      ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [hlog,hr,mul_le_mul_of_nonneg_right hcb hy0.le]
  let D := 2*π*|δ|
  have hD : 0 < D := by dsimp [D]; positivity
  have hm : min 1 (sqrt y/D)*exp (-b*y) ≤ min 1 (sqrt x/D)*exp (-c*x) := by
    by_cases hh : 1 ≤ sqrt x/D
    · rw [min_eq_left hh]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le).trans (by simpa using he)
    · rw [min_eq_right (le_of_not_ge hh)]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
      simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hs hD.le
  have hfac : 1+5.6/y ≤ 1+5.6/x := by gcongr
  have hpos : 0 ≤ min 1 (sqrt y/D)*exp (-b*y) := mul_nonneg (le_min zero_le_one (by positivity)) (exp_pos _).le
  unfold bookEnv
  change (1+5.6/y)*(sqrt (2*π)*min 1 (sqrt y/D))*exp (-b*y) ≤
    (1+5.6/x)*(sqrt (2*π)*min 1 (sqrt x/D))*exp (-c*x)
  calc _ = (1+5.6/y)*(sqrt (2*π)*(min 1 (sqrt y/D)*exp (-b*y))) := by ring
       _ ≤ (1+5.6/x)*(sqrt (2*π)*(min 1 (sqrt x/D)*exp (-c*x))) := by gcongr
       _ = _ := by ring

/-- The book majorant times the zero density is integrable on every tail in Lemma 16.14. -/
theorem book_envelope_integrable_proved (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4*π*|δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Ioi T) := by
  let c := BookE.E (T/(π*δ)^2)
  have hT40 := (le_max_right (4*π*|δ|) 40).trans hT
  have hT0 : 0<T := by linarith
  have hd : 0 < (π*δ)^2 := sq_pos_of_ne_zero (mul_ne_zero pi_pos.ne' hδ)
  have hr : 1/2 ≤ c*T := book_exponential_rate hδ hT
  have hc : 0 < c := by by_contra! hh; linarith [mul_nonpos_of_nonpos_of_nonneg hh hT0.le]
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c)
    (by norm_num) (by norm_num) hc
  have hIt : IntegrableOn (fun t : ℝ => t*exp (-c*t)) (Ioi T) := by
    simpa only [Real.rpow_one] using hi.mono_set (Ioi_subset_Ioi hT0.le)
  let A := 2*sqrt (2*π)
  have hdom : IntegrableOn (fun t : ℝ => (A*((q:ℝ)+1))*(t*exp (-c*t))) (Ioi T) :=
    hIt.const_mul _
  apply hdom.mono'
  · apply Measurable.aestronglyMeasurable
    unfold bookEnv BookE.E BookE.ups TailIntegral123.countDensity
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := le_of_lt ht
    have ht0 : 0 < t := hT0.trans_le htT
    have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
    have hqt : t ≤ (q:ℝ)*t := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq) ht0.le]
    have harg : 1 ≤ (q:ℝ)*t/(2*π) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [Real.pi_lt_four]
    have hla := Real.log_nonneg harg
    have hlog : Real.log ((q:ℝ)*t/(2*π)) ≤ (q:ℝ)*t := by
      apply (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one harg)).trans
      linarith only [div_le_self (ht0.le.trans hqt) (by linarith [Real.pi_gt_three] : 1 ≤ 2*π)]
    have hden : 0 ≤ TailIntegral123.countDensity q t ∧
        TailIntegral123.countDensity q t ≤ ((q:ℝ)+1)*t := by
      unfold TailIntegral123.countDensity
      have hcoef : 1/(2*π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
      have hleft := mul_le_mul hcoef hlog hla zero_le_one
      have hright : 1/(4*t) ≤ t := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith
      constructor
      · exact add_nonneg (mul_nonneg (by positivity) hla) (by positivity)
      · linarith only [hleft,hright]
    have hE := BookT143All.E_mono (show T/(π*δ)^2∈Ioi (0:ℝ) from div_pos hT0 hd)
      (show t/(π*δ)^2∈Ioi (0:ℝ) from div_pos ht0 hd) (div_le_div_of_nonneg_right htT hd.le)
    have hex : exp (-BookE.E (t/(π*δ)^2)*t) ≤ exp (-c*t) := by
      apply Real.exp_le_exp.mpr
      change c ≤ _ at hE
      nlinarith only [mul_le_mul_of_nonneg_right hE ht0.le]
    have hm0 : 0 ≤ min 1 (sqrt t/(2*π*|δ|)) := le_min zero_le_one (by positivity)
    have hfac : 1+5.6/t ≤ 2 := by have := (div_le_iff₀ ht0).mpr (show 5.6 ≤ 1*t by linarith); linarith
    have he0 : 0 ≤ bookEnv δ t := by unfold bookEnv; positivity
    have he1 : bookEnv δ t ≤ A*exp (-c*t) := by
      unfold bookEnv A
      calc _ ≤ 2*(sqrt (2*π)*1)*exp (-c*t) := by gcongr; exact min_le_left _ _
           _ = _ := by ring
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he0 hden.1)]
    calc _ ≤ (A*exp (-c*t))*(((q:ℝ)+1)*t) :=
             mul_le_mul he1 hden.2 hden.1 (he0.trans he1)
         _ = _ := by ring

end LeanLab.HelfgottMajor
