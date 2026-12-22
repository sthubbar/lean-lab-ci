/-
Cai 2002 (P0044), page 603 to 604, display 4.13: the real analysis of the double Riemann sum.
After the prime sums are replaced by integrals, the upper Darboux sum over the partition
t_i = 1/11 + i (1/3.29 - 1/11) / m of the inner integrals tends to the integral of display 4.13
in the variable s = 1/alpha - 1. Burst-20261209, session S2, unit S2-01.
AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib

open Finset Real
noncomputable section
namespace LeanLab.Cai2002


lemma twoHR_G_anti (t t' : ℝ) (ht : 1 / 11 ≤ t) (htt : t ≤ t') (ht'c : t' ≤ 1 / 3.29) :
    Real.log (2.29 - 3.29 * t') / (1 - t') ≤ Real.log (2.29 - 3.29 * t) / (1 - t) := by
  have h3 : t' * 3.29 ≤ 1 := by
    have := ht'c
    rw [le_div_iff₀ (by norm_num)] at this
    exact this
  have hx1 : 1 ≤ 2.29 - 3.29 * t' := by linarith
  have hx2 : 2.29 - 3.29 * t ≤ 2 := by linarith
  have hx2' : 1 ≤ 2.29 - 3.29 * t := by linarith
  have hy1 : 0 < 1 - t' := by linarith
  have hy2 : 0 < 1 - t := by linarith
  rw [div_le_div_iff₀ hy1 hy2]
  set x1 := 2.29 - 3.29 * t' with hx1def
  set x2 := 2.29 - 3.29 * t with hx2def
  have hx1p : 0 < x1 := by linarith
  have hx2p : 0 < x2 := by linarith
  have hd : 0 ≤ t' - t := by linarith
  have hlog : Real.log x1 ≤ Real.log x2 + (x1 - x2) / x2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx1p hx2p)
    rw [Real.log_div hx1p.ne' hx2p.ne'] at h
    have : x1 / x2 - 1 = (x1 - x2) / x2 := by field_simp
    linarith
  have hl2 : Real.log x2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hx2p
    linarith
  have hkey : (1 - t) * ((x1 - x2) / x2) ≤ -(t' - t) := by
    have : (1 - t) * ((x1 - x2) / x2) = -((x2 + 1) * (t' - t)) / x2 := by
      rw [hx1def, hx2def]; field_simp; ring
    rw [this, div_le_iff₀ hx2p]
    nlinarith
  have h1 : (1 - t) * Real.log x1 ≤ (1 - t) * (Real.log x2 + (x1 - x2) / x2) :=
    mul_le_mul_of_nonneg_left hlog hy2.le
  nlinarith [mul_nonneg hd (sub_nonneg.2 hl2)]

lemma twoHR_int_cont (D c u : ℝ) (hc : 0 < c) (hcu : c ≤ u) (hD : ∀ b ∈ Set.Icc c u, 0 < D - b) :
    IntervalIntegrable (fun b => (1 / (D - b)) / b) MeasureTheory.volume c u := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hcu]
  apply ContinuousOn.div
  · apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro b hb
    exact (hD b hb).ne'
  · exact continuousOn_id
  · intro b hb
    exact (lt_of_lt_of_le hc hb.1).ne'

lemma twoHR_K_closed (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 3.29) :
    (∫ b in (1 / 3.29 : ℝ)..((1 - t) / 2), (1 / (1 - t - b)) / b) =
      Real.log (2.29 - 3.29 * t) / (1 - t) := by
  have hc : (1 / 3.29 : ℝ) ≤ 0.304 := by norm_num
  have hc0 : (0 : ℝ) < 1 / 3.29 := by norm_num
  have hcu : (1 / 3.29 : ℝ) ≤ (1 - t) / 2 := by linarith
  have hD : 0 < 1 - t := by linarith
  have hDb : ∀ b ∈ Set.Icc (1 / 3.29 : ℝ) ((1 - t) / 2), 0 < 1 - t - b := by
    intro b hb
    have := hb.2
    linarith
  have hderiv : ∀ b ∈ Set.uIcc (1 / 3.29 : ℝ) ((1 - t) / 2),
      HasDerivAt (fun b => (Real.log b - Real.log (1 - t - b)) / (1 - t))
        ((1 / (1 - t - b)) / b) b := by
    intro b hb
    rw [Set.uIcc_of_le hcu] at hb
    have hb0 : b ≠ 0 := (lt_of_lt_of_le hc0 hb.1).ne'
    have hne : 1 - t - b ≠ 0 := (hDb b hb).ne'
    have h1 := Real.hasDerivAt_log hb0
    have h2 : HasDerivAt (fun b : ℝ => 1 - t - b) (-1) b := by
      simpa using (hasDerivAt_id b).const_sub (1 - t)
    have h3 := h2.log hne
    have h4 := (h1.sub h3).div_const (1 - t)
    convert h4 using 1
    field_simp
    ring
  have hint := twoHR_int_cont (1 - t) (1 / 3.29) ((1 - t) / 2) hc0 hcu hDb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : 1 - t - (1 - t) / 2 = (1 - t) / 2 := by ring
  have hc1 : 0 < 1 - t - 1 / 3.29 := by linarith
  have e2 : (1 - t - 1 / 3.29) / (1 / 3.29) = 2.29 - 3.29 * t := by
    field_simp
    norm_num
    ring
  show (Real.log ((1 - t) / 2) - Real.log (1 - t - (1 - t) / 2)) / (1 - t) -
      (Real.log (1 / 3.29) - Real.log (1 - t - 1 / 3.29)) / (1 - t) = _
  rw [e1, ← e2, Real.log_div hc1.ne' hc0.ne']
  ring

lemma twoHR_K_bound (t t' η : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 3.29) (htt : t ≤ t') (hη : 0 ≤ η)
    (he : t' - t + η ≤ 0.04) :
    0 ≤ (∫ b in (1 / 3.29 : ℝ)..((1 - t) / 2), (1 / (1 - t' - η - b)) / b) ∧
    (∫ b in (1 / 3.29 : ℝ)..((1 - t) / 2), (1 / (1 - t' - η - b)) / b) ≤
      Real.log (2.29 - 3.29 * t) / (1 - t) + 40 * (t' - t + η) := by
  have hc : (1 / 3.29 : ℝ) ≤ 0.304 := by norm_num
  have hc3 : (0.3 : ℝ) ≤ 1 / 3.29 := by norm_num
  have hc0 : (0 : ℝ) < 1 / 3.29 := by norm_num
  have hcu : (1 / 3.29 : ℝ) ≤ (1 - t) / 2 := by linarith
  have he0 : 0 ≤ t' - t + η := by linarith
  have hDb : ∀ b ∈ Set.Icc (1 / 3.29 : ℝ) ((1 - t) / 2), 0.3 ≤ 1 - t' - η - b := by
    intro b hb
    have := hb.2
    linarith
  have hDb' : ∀ b ∈ Set.Icc (1 / 3.29 : ℝ) ((1 - t) / 2), 0 < 1 - t' - η - b := by
    intro b hb
    have := hDb b hb
    linarith
  have hDb'' : ∀ b ∈ Set.Icc (1 / 3.29 : ℝ) ((1 - t) / 2), 0 < 1 - t - b := by
    intro b hb
    have := hb.2
    linarith
  have hi1 := twoHR_int_cont (1 - t' - η) (1 / 3.29) ((1 - t) / 2) hc0 hcu hDb'
  have hi2 := twoHR_int_cont (1 - t) (1 / 3.29) ((1 - t) / 2) hc0 hcu hDb''
  constructor
  · apply intervalIntegral.integral_nonneg hcu
    intro b hb
    have h1 := hDb' b hb
    have h2 : 0 < b := lt_of_lt_of_le hc0 hb.1
    positivity
  · have hmono : (∫ b in (1 / 3.29 : ℝ)..((1 - t) / 2), (1 / (1 - t' - η - b)) / b) ≤
        ∫ b in (1 / 3.29 : ℝ)..((1 - t) / 2), ((1 / (1 - t - b)) / b + 40 * (t' - t + η)) := by
      apply intervalIntegral.integral_mono_on hcu hi1 (hi2.add intervalIntegrable_const)
      intro b hb
      have hp := hDb b hb
      have hb3 : 0.3 ≤ b := le_trans hc3 hb.1
      set p := 1 - t' - η - b with hpdef
      set e := t' - t + η with hedef
      have hq : 1 - t - b = p + e := by rw [hpdef, hedef]; ring
      rw [hq]
      have hpp : 0 < p := by linarith
      have hpe : 0.3 ≤ p + e := by linarith
      have hP : (0.3 : ℝ) * 0.3 * 0.3 ≤ p * (p + e) * b := by gcongr
      have hP0 : 0 < p * (p + e) * b := by positivity
      have : 1 / p / b - 1 / (p + e) / b = e / (p * (p + e) * b) := by
        have : p + e ≠ 0 := by linarith
        field_simp
        ring
      have h5 : e / (p * (p + e) * b) ≤ 40 * e := by
        rw [div_le_iff₀ hP0]
        nlinarith
      linarith
    rw [intervalIntegral.integral_add hi2 intervalIntegrable_const,
      intervalIntegral.integral_const, twoHR_K_closed t ht0 ht] at hmono
    have hu1 : (1 - t) / 2 - 1 / 3.29 ≤ 1 := by linarith
    have : ((1 - t) / 2 - 1 / 3.29) • (40 * (t' - t + η)) ≤ 40 * (t' - t + η) := by
      rw [smul_eq_mul]
      nlinarith
    linarith


lemma twoHR_subst_eq :
    (∫ α in (1 / 11 : ℝ)..(1 / 3.29), (Real.log (2.29 - 3.29 * α) / (1 - α)) / α) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  have hac : (1 / 11 : ℝ) ≤ 1 / 3.29 := by norm_num
  have hderiv : ∀ x ∈ Set.uIcc (1 / 11 : ℝ) (1 / 3.29),
      HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hac] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx.1).ne'
    exact (hasDerivAt_inv hx0).sub_const 1
  have hcont : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.uIcc (1 / 11 : ℝ) (1 / 3.29)) := by
    rw [Set.uIcc_of_le hac]
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx.1).ne'
    exact pow_ne_zero 2 hx0
  have hgI : ContinuousOn (fun s : ℝ => Real.log (2.29 - 3.29 / (s + 1)) / s) (Set.Ici 2.29) := by
    apply ContinuousOn.div _ continuousOn_id
    · intro s hs
      have : (2.29 : ℝ) ≤ s := hs
      show s ≠ 0
      exact ne_of_gt (by linarith)
    · apply ContinuousOn.log
      · apply ContinuousOn.sub continuousOn_const
        apply ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
        intro s hs
        have : (2.29 : ℝ) ≤ s := hs
        show s + 1 ≠ 0
        exact ne_of_gt (by linarith)
      · intro s hs
        have h1 : (2.29 : ℝ) ≤ s := hs
        have h2 : 3.29 / (s + 1) ≤ 1 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
  have himg : (fun x : ℝ => x⁻¹ - 1) '' Set.uIcc (1 / 11 : ℝ) (1 / 3.29) ⊆ Set.Ici 2.29 := by
    rintro s ⟨α, hα, rfl⟩
    rw [Set.uIcc_of_le hac] at hα
    have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα.1
    have h3 : (3.29 : ℝ) ≤ α⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hα0]
      simpa [one_div] using hα.2
    show (2.29 : ℝ) ≤ α⁻¹ - 1
    linarith
  have h1 := intervalIntegral.integral_comp_mul_deriv'
    (f := fun x : ℝ => x⁻¹ - 1) (f' := fun x : ℝ => -(x ^ 2)⁻¹)
    (g := fun s : ℝ => Real.log (2.29 - 3.29 / (s + 1)) / s) hderiv hcont (hgI.mono himg)
  have fa : ((1 / 11 : ℝ)⁻¹ - 1) = 10 := by norm_num
  have fc : ((1 / 3.29 : ℝ)⁻¹ - 1) = 2.29 := by norm_num
  have hL : (∫ x in (1 / 11 : ℝ)..(1 / 3.29),
      ((fun s : ℝ => Real.log (2.29 - 3.29 / (s + 1)) / s) ∘ (fun x : ℝ => x⁻¹ - 1)) x *
        (-(x ^ 2)⁻¹)) =
      -∫ α in (1 / 11 : ℝ)..(1 / 3.29), (Real.log (2.29 - 3.29 * α) / (1 - α)) / α := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro α hα
    rw [Set.uIcc_of_le hac] at hα
    have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα.1
    have hα1 : 0 < 1 - α := by
      have := hα.2
      linarith [show (1 / 3.29 : ℝ) ≤ 0.304 by norm_num]
    simp only [Function.comp]
    have e1 : α⁻¹ - 1 + 1 = α⁻¹ := by ring
    have e2 : α⁻¹ - 1 = (1 - α) / α := by field_simp
    rw [e1, div_inv_eq_mul, e2]
    field_simp
  rw [hL] at h1
  beta_reduce at h1
  rw [fa, fc, intervalIntegral.integral_symm (2.29 : ℝ) 10] at h1
  linarith

lemma twoHR_G_le (t : ℝ) (ht : 1 / 11 ≤ t) (htc : t ≤ 1 / 3.29) :
    Real.log (2.29 - 3.29 * t) / (1 - t) ≤ 1.5 := by
  have h3 : t * 3.29 ≤ 1 := by
    have := htc
    rw [le_div_iff₀ (by norm_num)] at this
    exact this
  have hy : 0 < 1 - t := by linarith
  have hx : 0 < 2.29 - 3.29 * t := by linarith
  have := Real.log_le_sub_one_of_pos hx
  rw [div_le_iff₀ hy]
  linarith

lemma twoHR_sum_upper (m : ℕ) (hm : 0 < m) (t : ℕ → ℝ) (h : ℝ) (hh : 0 < h)
    (ht : ∀ i, t (i + 1) = t i + h) (t0 : t 0 = 1 / 11) (tm : t m = 1 / 3.29)
    (G : ℝ → ℝ) (hG : ∀ α, G α = Real.log (2.29 - 3.29 * α) / (1 - α)) :
    ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) * G (t i) ≤
      (∫ α in (1 / 11 : ℝ)..(1 / 3.29), G α / α) + 22 * h := by
  have hmono : Monotone t := monotone_nat_of_le_succ (fun i => by rw [ht]; linarith)
  have hlo : ∀ i, 1 / 11 ≤ t i := fun i => by
    have := hmono (Nat.zero_le i)
    rw [t0] at this
    exact this
  have hhi : ∀ i, i ≤ m → t i ≤ 1 / 3.29 := fun i hi => by
    have := hmono hi
    rw [tm] at this
    exact this
  have hac : (1 / 11 : ℝ) ≤ 1 / 3.29 := by norm_num
  have hGc : ContinuousOn (fun α => G α / α) (Set.Icc (1 / 11 : ℝ) (1 / 3.29)) := by
    have : (fun α => G α / α) = fun α => (Real.log (2.29 - 3.29 * α) / (1 - α)) / α := by
      funext α; rw [hG]
    rw [this]
    have hd : ∀ α ∈ Set.Icc (1 / 11 : ℝ) (1 / 3.29), 0 < 1 - α := by
      intro α hα
      have := hα.2
      linarith [show (1 / 3.29 : ℝ) ≤ 0.304 by norm_num]
    apply ContinuousOn.div _ continuousOn_id
    · intro α hα
      exact (lt_of_lt_of_le (by norm_num) hα.1).ne'
    · apply ContinuousOn.div _ (continuousOn_const.sub continuousOn_id)
      · intro α hα; exact (hd α hα).ne'
      · apply ContinuousOn.log
        · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
        · intro α hα
          have : α * 3.29 ≤ 1 := by
            have := hα.2
            rw [le_div_iff₀ (by norm_num)] at this
            exact this
          show 2.29 - 3.29 * α ≠ 0
          exact ne_of_gt (by linarith)
  have hGanti : ∀ a b, 1 / 11 ≤ a → a ≤ b → b ≤ 1 / 3.29 → G b ≤ G a := by
    intro a b h1 h2 h3
    rw [hG, hG]
    exact twoHR_G_anti a b h1 h2 h3
  have hint : ∀ i, i < m → IntervalIntegrable (fun α => G α / α) MeasureTheory.volume (t i) (t (i + 1)) := by
    intro i hi
    apply ContinuousOn.intervalIntegrable_of_Icc (by rw [ht]; linarith)
    apply hGc.mono
    intro x hx
    exact ⟨le_trans (hlo i) hx.1, le_trans hx.2 (hhi (i + 1) hi)⟩
  have hblock : ∀ i, i < m → Real.log (t (i + 1) / t i) * G (t i) ≤
      (∫ α in (t i)..(t (i + 1)), G α / α) + 11 * h * (G (t i) - G (t (i + 1))) := by
    intro i hi
    have hti : 0 < t i := lt_of_lt_of_le (by norm_num) (hlo i)
    have hti1 : 0 < t (i + 1) := lt_of_lt_of_le (by norm_num) (hlo (i + 1))
    have hw : Real.log (t (i + 1) / t i) ≤ 11 * h := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hti1 hti)
      have h2 : t (i + 1) / t i - 1 = h / t i := by rw [ht]; field_simp; ring
      have h3 : h / t i ≤ 11 * h := by
        rw [div_le_iff₀ hti]
        nlinarith [hlo i]
      linarith
    have hGd : 0 ≤ G (t i) - G (t (i + 1)) := by
      have := hGanti (t i) (t (i + 1)) (hlo i) (by rw [ht]; linarith) (hhi (i + 1) hi)
      linarith
    have hmid : Real.log (t (i + 1) / t i) * G (t (i + 1)) ≤ ∫ α in (t i)..(t (i + 1)), G α / α := by
      have hw' : Real.log (t (i + 1) / t i) = ∫ α in (t i)..(t (i + 1)), α⁻¹ :=
        (integral_inv_of_pos hti hti1).symm
      rw [hw', mul_comm, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by rw [ht]; linarith)
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.inv₀ continuousOn_id
        intro x hx
        rw [Set.uIcc_of_le (by rw [ht]; linarith)] at hx
        exact (lt_of_lt_of_le hti hx.1).ne'
      · exact hint i hi
      · intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le hti hx.1
        have := hGanti x (t (i + 1)) (le_trans (hlo i) hx.1) hx.2 (hhi (i + 1) hi)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hx0.le)
    have : Real.log (t (i + 1) / t i) * (G (t i) - G (t (i + 1))) ≤ 11 * h * (G (t i) - G (t (i + 1))) :=
      mul_le_mul_of_nonneg_right hw hGd
    nlinarith
  calc ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) * G (t i)
      ≤ ∑ i ∈ Finset.range m, ((∫ α in (t i)..(t (i + 1)), G α / α) +
          11 * h * (G (t i) - G (t (i + 1)))) :=
        Finset.sum_le_sum (fun i hi => hblock i (Finset.mem_range.1 hi))
    _ = (∫ α in (t 0)..(t m), G α / α) + 11 * h * (G (t 0) - G (t m)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub',
          intervalIntegral.sum_integral_adjacent_intervals hint]
    _ ≤ (∫ α in (1 / 11 : ℝ)..(1 / 3.29), G α / α) + 22 * h := by
        rw [t0, tm]
        have h1 : G (1 / 11) ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2.29 - 3.29 * (1 / 11) by norm_num)
          rw [hG, div_le_iff₀ (by norm_num)]
          norm_num at this ⊢
          linarith
        have h2 : 0 ≤ G (1 / 3.29) := by
          rw [hG]
          apply div_nonneg
          · apply Real.log_nonneg
            have : (1 / 3.29 : ℝ) * 3.29 = 1 := by norm_num
            linarith
          · norm_num
        nlinarith

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, the Riemann sum limit. The partition points are
t_i = 1/11 + i (1/3.29 - 1/11) / m, the block weight is log (t_{i+1} / t_i) and the inner
integral is K_i = integral over b from 1/3.29 to (1 - t_i)/2 of 1/((1 - t_{i+1} - η - b) b).
For a fine partition and small η the weighted sum of the K_i is at most the integral of
display 4.13, the integral over s from 2.29 to 10 of log (2.29 - 3.29/(s+1)) / s, plus δ,
and every K_i lies between 0 and 2. Proof by the closed form of the inner integral, the
substitution α = 1/(s+1), uniform continuity and monotonicity of the integrand.
Class MEDIUM. -/
theorem twoH_riemann_limit (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 ≤ η → η ≤ η0 →
      (∀ i ∈ Finset.range m,
        0 ≤ ∫ b in (1 / 3.29 : ℝ)..((1 - (1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m)) / 2),
          (1 / (1 - (1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) - η - b)) / b ∧
        (∫ b in (1 / 3.29 : ℝ)..((1 - (1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m)) / 2),
          (1 / (1 - (1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) - η - b)) / b) ≤ 2) ∧
      ∑ i ∈ Finset.range m,
          Real.log ((1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) /
              (1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m)) *
            (∫ b in (1 / 3.29 : ℝ)..((1 - (1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m)) / 2),
              (1 / (1 - (1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) - η - b)) / b) ≤
        (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ := by
  refine ⟨⌈1000 / δ⌉₊ + 1000, by omega, min 0.005 (δ / 1000),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro η hη0 hη1
  have hmδ0 : 1000 / δ ≤ (⌈1000 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hceil0 : (0 : ℝ) ≤ (⌈1000 / δ⌉₊ : ℝ) := Nat.cast_nonneg _
  generalize hmdef : ⌈1000 / δ⌉₊ + 1000 = m at *
  have hmR : (m : ℝ) = (⌈1000 / δ⌉₊ : ℝ) + 1000 := by rw [← hmdef]; push_cast; ring
  have hm1000 : (1000 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hmδ' : 1000 ≤ δ * m := by
    have : 1000 / δ ≤ (m : ℝ) := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  have hη005 : η ≤ 0.005 := le_trans hη1 (min_le_left _ _)
  have hηδ : η ≤ δ / 1000 := le_trans hη1 (min_le_right _ _)
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℝ, ∀ i : ℕ,
      t i = 1 / 11 + (i : ℝ) * (1 / 3.29 - 1 / 11) / m := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (1 / 3.29 - 1 / 11) / m := ⟨_, rfl⟩
  have hdpos : (0 : ℝ) < 1 / 3.29 - 1 / 11 := by norm_num
  have hd : (1 / 3.29 - 1 / 11 : ℝ) ≤ 0.25 := by norm_num
  have hhpos : 0 < h := by rw [hh]; exact div_pos hdpos hm0
  have hhle : h ≤ 0.00025 := by
    rw [hh, div_le_iff₀ hm0]; nlinarith
  have hhδ : h ≤ δ / 4000 := by
    rw [hh, div_le_iff₀ hm0]; nlinarith
  have hstep : ∀ i : ℕ, t (i + 1) = t i + h := by
    intro i; rw [htdef, htdef, hh]; push_cast; ring
  have ht0 : t 0 = 1 / 11 := by rw [htdef]; simp
  have htm : t m = 1 / 3.29 := by
    rw [htdef, mul_div_cancel_left₀ _ hm0.ne']; ring
  have hrw : ∀ i : ℕ, (1 / 11 + ((i : ℝ) + 1) * (1 / 3.29 - 1 / 11) / m) = t (i + 1) := by
    intro i; rw [htdef]; push_cast; ring
  simp only [hrw, ← htdef]
  have hmono : Monotone t := monotone_nat_of_le_succ (fun i => by rw [hstep]; linarith)
  have hlo : ∀ i, 1 / 11 ≤ t i := fun i => by
    have := hmono (Nat.zero_le i)
    rw [ht0] at this
    exact this
  have hhi : ∀ i, i ≤ m → t i ≤ 1 / 3.29 := fun i hi => by
    have := hmono hi
    rw [htm] at this
    exact this
  have hpos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le (by norm_num) (hlo i)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ α, G α = Real.log (2.29 - 3.29 * α) / (1 - α) :=
    ⟨_, fun _ => rfl⟩
  have KB : ∀ i, i < m →
      0 ≤ (∫ b in (1 / 3.29 : ℝ)..((1 - t i) / 2), (1 / (1 - t (i + 1) - η - b)) / b) ∧
      (∫ b in (1 / 3.29 : ℝ)..((1 - t i) / 2), (1 / (1 - t (i + 1) - η - b)) / b) ≤
        G (t i) + 40 * (h + η) := by
    intro i hi
    have := twoHR_K_bound (t i) (t (i + 1)) η (le_trans (by norm_num) (hlo i)) (hhi i hi.le)
      (by rw [hstep]; linarith) hη0 (by rw [hstep]; linarith)
    have e : t (i + 1) - t i + η = h + η := by rw [hstep]; ring
    rw [← hG, e] at this
    exact this
  have hGle : ∀ i, i < m → G (t i) ≤ 1.5 := by
    intro i hi
    rw [hG]
    exact twoHR_G_le (t i) (hlo i) (hhi i hi.le)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    refine ⟨(KB i hi').1, ?_⟩
    have := (KB i hi').2
    have := hGle i hi'
    linarith
  · have hw0 : ∀ i, 0 ≤ Real.log (t (i + 1) / t i) := fun i =>
      Real.log_nonneg ((one_le_div (hpos i)).2 (by rw [hstep]; linarith))
    have hW : ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) ≤ 3 := by
      have e : ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) =
          Real.log (t m) - Real.log (t 0) := by
        rw [← Finset.sum_range_sub (fun i => Real.log (t i))]
        apply Finset.sum_congr rfl
        intro i _
        exact Real.log_div (hpos _).ne' (hpos _).ne'
      rw [e, ← Real.log_div (hpos _).ne' (hpos _).ne']
      calc Real.log (t m / t 0) ≤ t m / t 0 - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (hpos _) (hpos _))
        _ ≤ 3 := by rw [htm, ht0]; norm_num
    have hI : (∫ α in (1 / 11 : ℝ)..(1 / 3.29), G α / α) =
        ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
      rw [← twoHR_subst_eq]
      simp only [hG]
    have hup := twoHR_sum_upper m (by omega) t h hhpos hstep ht0 htm G hG
    rw [hI] at hup
    calc ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) *
          (∫ b in (1 / 3.29 : ℝ)..((1 - t i) / 2), (1 / (1 - t (i + 1) - η - b)) / b)
        ≤ ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) * (G (t i) + 40 * (h + η)) :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (KB i (Finset.mem_range.1 hi)).2 (hw0 i))
      _ = ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) * G (t i) +
          40 * (h + η) * ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ _ := by
          have : 40 * (h + η) * ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) ≤
              40 * (h + η) * 3 := mul_le_mul_of_nonneg_left hW (by linarith)
          linarith

#print axioms LeanLab.Cai2002.twoHR_G_anti
#print axioms LeanLab.Cai2002.twoHR_int_cont
#print axioms LeanLab.Cai2002.twoHR_K_closed
#print axioms LeanLab.Cai2002.twoHR_K_bound
#print axioms LeanLab.Cai2002.twoHR_subst_eq
#print axioms LeanLab.Cai2002.twoHR_G_le
#print axioms LeanLab.Cai2002.twoHR_sum_upper
#print axioms LeanLab.Cai2002.twoH_riemann_limit

end LeanLab.Cai2002
