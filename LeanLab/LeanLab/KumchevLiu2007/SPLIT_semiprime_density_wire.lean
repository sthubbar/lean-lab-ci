/-
P0088 page 15, the second step of hypothesis A2.2 for the semiprime part: the discrete density of
the products p r near m, the sum over primes p from z0 with p * p at most m of 1 / (p log(m / p)),
differs from the integral term of f2, the integral from z0 to sqrt m of dt / (t log t log(m / t)),
by at most a power of log X below the main term. Proof by Abel summation of the prime sum against
the kernel, the prime number theorem with error x exp(-c sqrt(log x)) from the lab port, and the
asymptotics of z0. This file proves `leaf_semiprime_density_integral` of the S7 chain outright.
burst-20261211 S6. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_fixed_window_parts
import LeanLab.PNTPort.StrongPNT.Bridge

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6Density

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a
open Real MeasureTheory Chebyshev Finset
open scoped Chebyshev
attribute [local instance] Classical.propDecidable

/-- P1: Abel summation for primes against the kernel `h t = 1 / (t log t log (M/t))`. -/
theorem abel_density {a b M : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hbM : b < M) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log (M / k))) -
        ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t))| ≤
      |(1 / (b * Real.log b * Real.log (M / b))) * (θ b - b)| +
      |(1 / (a * Real.log a * Real.log (M / a))) * (θ a - a)| +
      ∫ t in a..b, |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| *
        |θ t - t| := by
  set h : ℝ → ℝ := fun s => 1 / (s * Real.log s * Real.log (M / s)) with hh
  have hpos : ∀ t ∈ Set.Ioo (1:ℝ) M, 0 < t ∧ 0 < Real.log t ∧ 0 < Real.log (M / t) := by
    intro t ht
    refine ⟨by linarith [ht.1], Real.log_pos ht.1, Real.log_pos ?_⟩
    rw [one_lt_div (by linarith [ht.1])]; exact ht.2
  have hcdAt : ∀ t ∈ Set.Ioo (1:ℝ) M, ContDiffAt ℝ 1 h t := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hpos t ht
    have hM : (M:ℝ) ≠ 0 := by linarith [ht.1, ht.2]
    have e1 : ContDiffAt ℝ 1 (fun s : ℝ => s) t := contDiffAt_id
    have e2 : ContDiffAt ℝ 1 (fun s : ℝ => Real.log s) t := e1.log h0.ne'
    have e3 : ContDiffAt ℝ 1 (fun s : ℝ => M / s) t :=
      contDiffAt_const.div e1 h0.ne'
    have e4 : ContDiffAt ℝ 1 (fun s : ℝ => Real.log (M / s)) t :=
      e3.log (by positivity)
    exact contDiffAt_const.div ((e1.mul e2).mul e4) (by positivity)
  have hcdOn : ContDiffOn ℝ 1 h (Set.Ioo (1:ℝ) M) :=
    fun t ht => (hcdAt t ht).contDiffWithinAt
  have hIcc : Set.Icc a b ⊆ Set.Ioo (1:ℝ) M := fun t ht =>
    ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hbM⟩
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ h t := fun t ht =>
    (hcdAt t (hIcc ht)).differentiableAt (by norm_num)
  have hderC : ContinuousOn (deriv h) (Set.Ioo (1:ℝ) M) :=
    hcdOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderCI : ContinuousOn (deriv h) (Set.Icc a b) := hderC.mono hIcc
  have hderInt : IntegrableOn (deriv h) (Set.Icc a b) := hderCI.integrableOn_Icc
  have hhC : ContinuousOn h (Set.Icc a b) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hderII : IntervalIntegrable (deriv h) volume a b :=
    hderCI.intervalIntegrable_of_Icc hab
  have hhII : IntervalIntegrable h volume a b := hhC.intervalIntegrable_of_Icc hab
  -- Abel summation
  set c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0 with hc
  have hcum : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  have habel := sum_mul_eq_sub_sub_integral_mul c (f := h) (by linarith) hab hdiff hderInt
  simp_rw [hcum] at habel
  have hsum : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, h k * c k =
      ∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log (M / k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.Prime
    · have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk.two_le
      have : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [hh, hc, hk, ite_true]
      field_simp
    · simp [hc, hk]
  rw [hsum, ← intervalIntegral.integral_of_le hab] at habel
  -- theta integrable
  have hthII : IntervalIntegrable θ volume a b := theta_mono.intervalIntegrable
  have hidC : Continuous (fun t : ℝ => t) := continuous_id
  have hdt_II : IntervalIntegrable (fun t => deriv h t * θ t) volume a b :=
    hthII.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  have hdid_II : IntervalIntegrable (fun t => deriv h t * t) volume a b :=
    hderII.mul_continuousOn continuousOn_id
  -- integration by parts for id
  have hpart : ∫ t in a..b, t * deriv h t = b * h b - a * h a - ∫ t in a..b, (1:ℝ) * h t := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => t) (u' := fun _ => (1:ℝ)) (v := h) (v' := deriv h) ?_ ?_
      intervalIntegrable_const hderII
    · intro x _; exact hasDerivAt_id x
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (hdiff x hx).hasDerivAt
  have hE : ∫ t in a..b, deriv h t * (θ t - t) =
      (∫ t in a..b, deriv h t * θ t) - ∫ t in a..b, deriv h t * t := by
    rw [← intervalIntegral.integral_sub hdt_II hdid_II]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [mul_sub]
  have hid : ∫ t in a..b, deriv h t * t = b * h b - a * h a - ∫ t in a..b, h t := by
    have : ∫ t in a..b, deriv h t * t = ∫ t in a..b, t * deriv h t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [this, hpart]; simp
  have key : (∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log (M / k))) -
        ∫ t in a..b, h t =
      h b * (θ b - b) - h a * (θ a - a) - ∫ t in a..b, deriv h t * (θ t - t) := by
    rw [habel, hE, hid]; ring
  show |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log (M / k))) -
        ∫ t in a..b, h t| ≤ |h b * (θ b - b)| + |h a * (θ a - a)| +
      ∫ t in a..b, |deriv h t| * |θ t - t|
  rw [key]
  have h3 : |∫ t in a..b, deriv h t * (θ t - t)| ≤ ∫ t in a..b, |deriv h t| * |θ t - t| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans_eq ?_
    exact intervalIntegral.integral_congr fun t _ => abs_mul _ _
  calc |h b * (θ b - b) - h a * (θ a - a) - ∫ t in a..b, deriv h t * (θ t - t)|
      ≤ |h b * (θ b - b) - h a * (θ a - a)| + |∫ t in a..b, deriv h t * (θ t - t)| :=
        abs_sub _ _
    _ ≤ (|h b * (θ b - b)| + |h a * (θ a - a)|) + |∫ t in a..b, deriv h t * (θ t - t)| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith


/-- P2: derivative bound for the kernel. -/
theorem deriv_kernel_bound {M t : ℝ} (ht : 3 ≤ t) (htM : t * t ≤ M) :
    |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| ≤
      3 / (t * (t * Real.log t * Real.log (M / t))) := by
  have ht0 : 0 < t := by linarith
  have hM : 0 < M := by nlinarith
  have hL1 : 1 ≤ Real.log t := by
    have h3 : (1:ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    exact h3.trans (Real.log_le_log (by norm_num) ht)
  have hL2eq : Real.log (M / t) = Real.log M - Real.log t := Real.log_div hM.ne' ht0.ne'
  have hlogM : 2 * Real.log t ≤ Real.log M := by
    have := Real.log_le_log (by positivity) htM
    rw [Real.log_mul ht0.ne' ht0.ne'] at this
    linarith
  have hL2 : Real.log t ≤ Real.log (M / t) := by rw [hL2eq]; linarith
  set L1 := Real.log t with hL1def
  set L2 := Real.log (M / t) with hL2def
  have hL2pos : 1 ≤ L2 := hL1.trans hL2
  -- derivative
  have hd1 : HasDerivAt (fun s : ℝ => s * Real.log s * Real.log (M / s))
      (L1 * L2 + L2 - L1) t := by
    have h1 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
      refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
      simp [ht0.ne']
    have h2 : HasDerivAt (fun s : ℝ => Real.log (M / s)) (-(1 / t)) t := by
      have hdiv : HasDerivAt (fun s : ℝ => M / s) (-(M / t ^ 2)) t := by
        have := (hasDerivAt_inv ht0.ne').const_mul M
        convert this using 1
        · ext s; simp [div_eq_mul_inv]
        · field_simp
      have hne : M / t ≠ 0 := by positivity
      have := hdiv.log hne
      convert this using 1
      field_simp
    have := h1.mul h2
    convert this using 1
    simp only [hL1def, hL2def]
    field_simp
    ring
  have hne : t * Real.log t * Real.log (M / t) ≠ 0 := by positivity
  have hd2 := hd1.inv hne
  have hd3 : deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t
      = -(L1 * L2 + L2 - L1) / (t * L1 * L2) ^ 2 := by
    have : (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s)))
        = (fun s : ℝ => (s * Real.log s * Real.log (M / s))⁻¹) := by
      ext s; simp
    rw [this]
    exact hd2.deriv
  rw [hd3]
  have hpos : 0 ≤ L1 * L2 + L2 - L1 := by nlinarith
  rw [abs_div, abs_neg, abs_of_nonneg hpos, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 0 < t * t * (L1 * L2) := by positivity
  have key : L1 * L2 + L2 - L1 ≤ 3 * (L1 * L2) := by nlinarith
  have : (L1 * L2 + L2 - L1) * (t * (t * L1 * L2)) ≤ 3 * (t * L1 * L2) ^ 2 := by
    have e1 : (L1 * L2 + L2 - L1) * (t * (t * L1 * L2)) = (L1 * L2 + L2 - L1) * (t * t * (L1 * L2)) := by ring
    have e2 : 3 * (t * L1 * L2) ^ 2 = 3 * (L1 * L2) * (t * t * (L1 * L2)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right key hprod.le
  exact this

/-- P3: integral of the kernel. -/
theorem kernel_integral_le {M a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) (hbM : b * b ≤ M) :
    ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t)) ≤ 2 / Real.log a := by
  have ha0 : 0 < a := by linarith
  have hb3 : 3 ≤ b := ha.trans hab
  have hb0 : 0 < b := by linarith
  have hM : 0 < M := by nlinarith
  have hlog3 : (1:ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hla : 1 ≤ Real.log a := hlog3.trans (Real.log_le_log (by norm_num) ha)
  have hlb : 1 ≤ Real.log b := hlog3.trans (Real.log_le_log (by norm_num) hb3)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hlogM : 2 * Real.log b ≤ Real.log M := by
    have := Real.log_le_log (by positivity) hbM
    rw [Real.log_mul hb0.ne' hb0.ne'] at this
    linarith
  have hsub : Set.uIcc a b ⊆ Set.Ici a := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact hx.1
  -- pointwise
  have hpt : ∀ t ∈ Set.uIcc a b, 0 < t ∧ Real.log a ≤ Real.log t ∧ Real.log t ≤ Real.log b ∧
      Real.log b ≤ Real.log (M / t) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    refine ⟨ht0, Real.log_le_log ha0 ht.1, Real.log_le_log ht0 ht.2, ?_⟩
    rw [Real.log_div hM.ne' ht0.ne']
    have := Real.log_le_log ht0 ht.2
    linarith
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t * Real.log (M / t))) (Set.uIcc a b) := by
    intro t ht
    obtain ⟨ht0, h1, h2, h3⟩ := hpt t ht
    have hl1 : 1 ≤ Real.log t := hla.trans h1
    have hl3 : 1 ≤ Real.log (M / t) := hlb.trans h3
    apply ContinuousAt.continuousWithinAt
    have hc1 : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
    have hc3 : ContinuousAt (fun s : ℝ => Real.log (M / s)) t := by
      apply ContinuousAt.log
      · exact continuousAt_const.div continuousAt_id ht0.ne'
      · positivity
    exact continuousAt_const.div ((continuousAt_id.mul hc1).mul hc3) (by positivity)
  have hcont2 : ContinuousOn (fun t : ℝ => (Real.log b)⁻¹ * (t * Real.log t)⁻¹) (Set.uIcc a b) := by
    intro t ht
    obtain ⟨ht0, h1, h2, h3⟩ := hpt t ht
    have hl1 : 1 ≤ Real.log t := hla.trans h1
    apply ContinuousAt.continuousWithinAt
    have hc1 : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
    have hne : t * Real.log t ≠ 0 := by positivity
    exact continuousAt_const.mul ((continuousAt_id.mul hc1).inv₀ hne)
  have hmono : ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t)) ≤
      ∫ t in a..b, (Real.log b)⁻¹ * (t * Real.log t)⁻¹ := by
    apply intervalIntegral.integral_mono_on hab
    · exact hcont.intervalIntegrable
    · exact hcont2.intervalIntegrable
    · intro t ht
      obtain ⟨ht0, h1, h2, h3⟩ := hpt t (by rw [Set.uIcc_of_le hab]; exact ht)
      have hl1 : 1 ≤ Real.log t := hla.trans h1
      have hlb0 : 0 < Real.log b := by linarith
      rw [one_div, ← mul_inv]
      apply inv_anti₀ (by positivity)
      calc Real.log b * (t * Real.log t) = t * Real.log t * Real.log b := by ring
        _ ≤ t * Real.log t * Real.log (M / t) := by
            apply mul_le_mul_of_nonneg_left h3; positivity
  have hftc : ∫ t in a..b, (t * Real.log t)⁻¹ = Real.log (Real.log b) - Real.log (Real.log a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      obtain ⟨ht0, h1, h2, h3⟩ := hpt t ht
      have hl1 : 1 ≤ Real.log t := hla.trans h1
      have := (Real.hasDerivAt_log ht0.ne').log (by linarith : Real.log t ≠ 0)
      convert this using 1
      field_simp
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      obtain ⟨ht0, h1, h2, h3⟩ := hpt t ht
      have hl1 : 1 ≤ Real.log t := hla.trans h1
      apply ContinuousAt.continuousWithinAt
      have hc1 : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
      have hne : t * Real.log t ≠ 0 := by positivity
      exact ((continuousAt_id.mul hc1).inv₀ hne)
  have hlogle : Real.log (Real.log b) - Real.log (Real.log a) ≤ Real.log b / Real.log a := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log b / Real.log a by positivity)
    linarith
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hftc] at hmono
  have hlb0 : 0 < Real.log b := by linarith
  have hla0 : 0 < Real.log a := by linarith
  have h5 : (Real.log b)⁻¹ * (Real.log (Real.log b) - Real.log (Real.log a)) ≤ 1 / Real.log a := by
    calc (Real.log b)⁻¹ * (Real.log (Real.log b) - Real.log (Real.log a))
        ≤ (Real.log b)⁻¹ * (Real.log b / Real.log a) :=
          mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ = 1 / Real.log a := by field_simp
  have h6 : 1 / Real.log a ≤ 2 / Real.log a := by
    apply div_le_div_of_nonneg_right (by norm_num) hla0.le
  linarith


lemma log_ge_one_of_three {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h0 : (0:ℝ) < x := by linarith
  rw [Real.le_log_iff_exp_le h0]
  have := Real.exp_one_lt_d9
  linarith

lemma log_div_ge {M x : ℝ} (hx : 3 ≤ x) (hxM : x * x ≤ M) : Real.log x ≤ Real.log (M / x) := by
  have h0 : (0:ℝ) < x := by linarith
  apply Real.log_le_log h0
  rw [le_div_iff₀ h0]
  exact hxM

lemma term_bound {K' A M x : ℝ} (hK : 0 < K') (hx : 3 ≤ x) (hxM : x * x ≤ M)
    (hE : ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ A) :
    |(1 / (x * Real.log x * Real.log (M / x))) * (θ x - x)| ≤ K' / Real.log x ^ A := by
  have h0 : (0:ℝ) < x := by linarith
  have h1 := log_ge_one_of_three hx
  have h2 := log_div_ge hx hxM
  have hlm : 1 ≤ Real.log (M / x) := le_trans h1 h2
  have hpos : 0 < 1 / (x * Real.log x * Real.log (M / x)) := by
    apply one_div_pos.mpr
    have : 0 < Real.log x := by linarith
    have : 0 < Real.log (M / x) := by linarith
    positivity
  have hlx : 0 < Real.log x := by linarith
  have hlxA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlx A
  rw [abs_mul, abs_of_pos hpos]
  calc 1 / (x * Real.log x * Real.log (M / x)) * |θ x - x|
      ≤ 1 / (x * Real.log x * Real.log (M / x)) * (K' * x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left (hE x (by linarith)) hpos.le
    _ = K' / Real.log x ^ A * (1 / (Real.log x * Real.log (M / x))) := by
        have : 0 < Real.log (M / x) := by linarith
        field_simp
    _ ≤ K' / Real.log x ^ A * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by nlinarith)]
        nlinarith
    _ = K' / Real.log x ^ A := mul_one _

lemma term_bound' {K' A a M x : ℝ} (hK : 0 < K') (hA : 0 ≤ A) (ha : 3 ≤ a) (hax : a ≤ x)
    (hxM : x * x ≤ M)
    (hE : ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ A) :
    |(1 / (x * Real.log x * Real.log (M / x))) * (θ x - x)| ≤ K' / Real.log a ^ A := by
  have hx : 3 ≤ x := le_trans ha hax
  refine le_trans (term_bound hK hx hxM hE) ?_
  have hla : 0 < Real.log a := by linarith [log_ge_one_of_three ha]
  have hlax : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hax
  have : Real.log a ^ A ≤ Real.log x ^ A := Real.rpow_le_rpow hla.le hlax hA
  exact div_le_div_of_nonneg_left hK.le (Real.rpow_pos_of_pos hla A) this

lemma integrand_bound {K' A a M t : ℝ} (hK : 0 < K') (hA : 0 ≤ A) (ha : 3 ≤ a) (hat : a ≤ t)
    (htM : t * t ≤ M)
    (hE : ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ A) :
    |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| * |θ t - t| ≤
      3 * K' / Real.log a ^ A * (1 / (t * Real.log t * Real.log (M / t))) := by
  have ht : 3 ≤ t := le_trans ha hat
  have h0 : (0:ℝ) < t := by linarith
  have h1 := log_ge_one_of_three ht
  have h2 := log_div_ge ht htM
  have hlt : 0 < Real.log t := by linarith
  have hlm : 0 < Real.log (M / t) := by linarith
  have hlt' : 0 < Real.log t ^ A := Real.rpow_pos_of_pos hlt A
  have hla : 0 < Real.log a := by linarith [log_ge_one_of_three ha]
  have hla' : 0 < Real.log a ^ A := Real.rpow_pos_of_pos hla A
  have hlax : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) hat
  have hpow : Real.log a ^ A ≤ Real.log t ^ A := Real.rpow_le_rpow hla.le hlax hA
  calc |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| * |θ t - t|
      ≤ (3 / (t * (t * Real.log t * Real.log (M / t)))) * (K' * t / Real.log t ^ A) :=
        mul_le_mul (deriv_kernel_bound ht htM) (hE t (by linarith)) (abs_nonneg _) (by positivity)
    _ = 3 * K' / Real.log t ^ A * (1 / (t * Real.log t * Real.log (M / t))) := by
        field_simp
    _ ≤ 3 * K' / Real.log a ^ A * (1 / (t * Real.log t * Real.log (M / t))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hla' hpow

/-- P5: the combination, error of the prime sum against the kernel integral. -/
theorem density_core {K' A a b M : ℝ} (hK : 0 < K') (hA : 0 ≤ A) (ha : 3 ≤ a) (hab : a ≤ b)
    (hbM : b * b ≤ M) (hE : ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ A) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log (M / k))) -
        ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t))| ≤ 8 * K' / Real.log a ^ A := by
  have hb3 : 3 ≤ b := le_trans ha hab
  have hbM' : b < M := by nlinarith
  have hP1 := abel_density (by linarith : (2:ℝ) ≤ a) hab hbM'
  have hamM : a * a ≤ M := le_trans (by nlinarith) hbM
  have hTb := term_bound' hK hA ha hab hbM hE
  have hTa := term_bound' hK hA ha le_rfl hamM hE
  have hla1 := log_ge_one_of_three ha
  have hla : 0 < Real.log a := by linarith
  have hla' : 0 < Real.log a ^ A := Real.rpow_pos_of_pos hla A
  set C : ℝ := 3 * K' / Real.log a ^ A with hC
  have hCpos : 0 ≤ C := by positivity
  -- continuity of the kernel on [a, b]
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t * Real.log (M / t)))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht3 : 3 ≤ t := le_trans ha ht.1
    have htM : t * t ≤ M := le_trans (by nlinarith [ht.2]) hbM
    have h0 : t ≠ 0 := by linarith
    have h1 := log_ge_one_of_three ht3
    have h2 := log_div_ge ht3 htM
    have hM0 : M / t ≠ 0 := by
      have : 0 < M / t := by
        have : 0 < M := by nlinarith
        positivity
      exact this.ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const
    · exact (continuousAt_id.mul (Real.continuousAt_log h0)).mul
        ((Real.continuousAt_log hM0).comp (continuousAt_const.div continuousAt_id h0))
    · have : 0 < Real.log t := by linarith
      have : 0 < Real.log (M / t) := by linarith
      positivity
  have hint_h : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (M / t)))
      MeasureTheory.volume a b := hcont.intervalIntegrable
  have hint_g : IntervalIntegrable
      (fun t : ℝ => C * (1 / (t * Real.log t * Real.log (M / t)))) MeasureTheory.volume a b :=
    hint_h.const_mul C
  have hh_nonneg : 0 ≤ ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t)) := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have ht3 : 3 ≤ t := le_trans ha ht.1
    have htM : t * t ≤ M := le_trans (by nlinarith [ht.2]) hbM
    have h1 := log_ge_one_of_three ht3
    have h2 := log_div_ge ht3 htM
    have : 0 < Real.log t := by linarith
    have : 0 < Real.log (M / t) := by linarith
    have : 0 < t := by linarith
    positivity
  have hI : ∫ t in a..b, |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| *
        |θ t - t| ≤ 6 * K' / Real.log a ^ A := by
    have hg : ∫ t in a..b, C * (1 / (t * Real.log t * Real.log (M / t))) ≤
        6 * K' / Real.log a ^ A := by
      rw [intervalIntegral.integral_const_mul]
      have hP3 := kernel_integral_le (M := M) ha hab hbM
      have h2 : 2 / Real.log a ≤ 2 := by
        rw [div_le_iff₀ hla]; linarith
      calc C * ∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t))
          ≤ C * 2 := mul_le_mul_of_nonneg_left (le_trans hP3 h2) hCpos
        _ = 6 * K' / Real.log a ^ A := by rw [hC]; ring
    by_cases hint : IntervalIntegrable
        (fun t : ℝ => |deriv (fun s : ℝ => 1 / (s * Real.log s * Real.log (M / s))) t| *
          |θ t - t|) MeasureTheory.volume a b
    · refine le_trans (intervalIntegral.integral_mono_on hab hint hint_g ?_) hg
      intro t ht
      have ht3 : 3 ≤ t := le_trans ha ht.1
      have htM : t * t ≤ M := le_trans (by nlinarith [ht.2]) hbM
      exact integrand_bound hK hA ha ht.1 htM hE
    · rw [intervalIntegral.integral_undef hint]
      positivity
  have hsum : 8 * K' / Real.log a ^ A =
      K' / Real.log a ^ A + K' / Real.log a ^ A + 6 * K' / Real.log a ^ A := by
    field_simp; ring
  rw [hsum]
  refine le_trans hP1 ?_
  linarith

lemma log_rpow_le_eventually (r s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧ (Real.log X) ^ r ≤ c * X ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop (3 : ℝ)] with X hX h3
  refine ⟨h3, ?_⟩
  have h0 : 0 ≤ X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have := hX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at this
  exact this

lemma theta_core {c K : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)))
    (N : ℕ) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ N := by
  set F : ℝ := ((2 * N).factorial : ℝ) / c ^ (2 * N) with hF
  set G : ℝ := 2 ^ (N + 1) * ((N + 1).factorial : ℝ) with hG
  have hFpos : 0 < F := by positivity
  have hGpos : 0 < G := by positivity
  refine ⟨|K| * F + 4 * G + 1, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLN : 0 < Real.log x ^ N := pow_pos hL N
  have hs0 : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  -- bound for psi - x
  have hA : |ψ x - x| ≤ |K| * F * x / Real.log x ^ N := by
    have h1 := h x hx
    set s := Real.sqrt (Real.log x) with hs
    have hss : s ^ 2 = Real.log x := Real.sq_sqrt hL.le
    have hexp : (c * s) ^ (2 * N) / ((2 * N).factorial : ℝ) ≤ Real.exp (c * s) :=
      Real.pow_div_factorial_le_exp _ (by positivity) _
    have hLNs : Real.log x ^ N = s ^ (2 * N) := by rw [← hss, ← pow_mul]
    have hexp2 : Real.exp (-c * s) = (Real.exp (c * s))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hK : K * x * Real.exp (-c * s) ≤ |K| * F * x / Real.log x ^ N := by
      rw [hexp2, hLNs, le_div_iff₀ (by
        rcases eq_or_lt_of_le hs0 with h0 | h0
        · rw [← h0] at hss; linarith
        · positivity)]
      have hspos : 0 < s := by
        rcases eq_or_lt_of_le hs0 with h0 | h0
        · rw [← h0] at hss; linarith
        · exact h0
      have hE : 0 < Real.exp (c * s) := Real.exp_pos _
      have hfac : (0 : ℝ) < ((2 * N).factorial : ℝ) := by positivity
      have h2 : (c * s) ^ (2 * N) ≤ Real.exp (c * s) * ((2 * N).factorial : ℝ) := by
        rwa [div_le_iff₀ hfac] at hexp
      have h3 : s ^ (2 * N) = (c * s) ^ (2 * N) / c ^ (2 * N) := by
        rw [mul_pow]; field_simp
      have h4 : s ^ (2 * N) ≤ Real.exp (c * s) * F := by
        rw [h3, hF]
        rw [div_le_iff₀ (by positivity)]
        calc (c * s) ^ (2 * N) ≤ Real.exp (c * s) * ((2 * N).factorial : ℝ) := h2
          _ = _ := by field_simp
      calc K * x * (Real.exp (c * s))⁻¹ * s ^ (2 * N)
          ≤ |K| * x * (Real.exp (c * s))⁻¹ * s ^ (2 * N) := by
            gcongr
            exact le_abs_self K
        _ ≤ |K| * x * (Real.exp (c * s))⁻¹ * (Real.exp (c * s) * F) := by gcongr
        _ = |K| * F * x := by field_simp
    calc |ψ x - x| ≤ K * x * Real.exp (-c * s) := h1
      _ ≤ _ := hK
  -- bound for theta - psi
  have hB : |ψ x - θ x| ≤ 4 * G * x / Real.log x ^ N := by
    have h1 := abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
    have hsq : 1 ≤ Real.sqrt x := by
      rw [Real.one_le_sqrt]; linarith
    have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hexp : (Real.log x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (Real.log x / 2) :=
      Real.pow_div_factorial_le_exp _ (by positivity) _
    have hsqrt : Real.exp (Real.log x / 2) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
    rw [hsqrt, div_le_iff₀ (by positivity)] at hexp
    have hfac : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
    have h5 : Real.log x ^ (N + 1) ≤ G * Real.sqrt x := by
      rw [hG]
      have : (Real.log x / 2) ^ (N + 1) = Real.log x ^ (N + 1) / 2 ^ (N + 1) := by
        rw [div_pow]
      rw [this, div_le_iff₀ (by positivity)] at hexp
      calc Real.log x ^ (N + 1) ≤ Real.sqrt x * ((N + 1).factorial : ℝ) * 2 ^ (N + 1) := hexp
        _ = _ := by ring
    rw [le_div_iff₀ hLN]
    calc |ψ x - θ x| * Real.log x ^ N ≤ 2 * Real.sqrt x * Real.log x * Real.log x ^ N := by
          gcongr
      _ = 2 * Real.sqrt x * Real.log x ^ (N + 1) := by ring
      _ ≤ 2 * Real.sqrt x * (G * Real.sqrt x) := by gcongr
      _ = 2 * G * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 2 * G * x := by rw [hsx]
      _ ≤ 4 * G * x := by nlinarith [mul_pos hGpos hx0]
  have : |θ x - x| ≤ |θ x - ψ x| + |ψ x - x| := by
    have := abs_add_le (θ x - ψ x) (ψ x - x)
    simpa using this
  rw [abs_sub_comm (θ x) (ψ x)] at this
  have hfin : |K| * F * x / Real.log x ^ N + 4 * G * x / Real.log x ^ N
      ≤ (|K| * F + 4 * G + 1) * x / Real.log x ^ N := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hLN.le
    nlinarith
  linarith

/-- P4: power saving for theta from the de la Vallee Poussin form for psi. -/
theorem theta_power_saving {c K : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)))
    (A : ℝ) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ x : ℝ, 2 ≤ x → |θ x - x| ≤ K' * x / Real.log x ^ A := by
  obtain ⟨K1, hK1, hK1'⟩ := theta_core hc h ⌈A⌉₊
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := (Real.log 2) ^ ((⌈A⌉₊ : ℝ) - A) with hM
  have hMpos : 0 < M := Real.rpow_pos_of_pos hl2 _
  refine ⟨K1 / M + 1, by positivity, ?_⟩
  intro x hx
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hl2 hL
  have hx0 : 0 < x := by linarith
  have hA : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have key : M * Real.log x ^ A ≤ Real.log x ^ ⌈A⌉₊ := by
    have h1 : Real.log x ^ ⌈A⌉₊ = Real.log x ^ ((⌈A⌉₊ : ℝ) - A) * Real.log x ^ A := by
      rw [← Real.rpow_add hLpos]; simp
    rw [h1]
    have h2 : M ≤ Real.log x ^ ((⌈A⌉₊ : ℝ) - A) :=
      Real.rpow_le_rpow hl2.le hL (by linarith)
    have h3 : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos _
    exact mul_le_mul_of_nonneg_right h2 h3.le
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos _
  have hLN : 0 < Real.log x ^ ⌈A⌉₊ := pow_pos hLpos _
  have h0 := hK1' x hx
  have h4 : K1 * x / Real.log x ^ ⌈A⌉₊ ≤ (K1 / M) * x / Real.log x ^ A := by
    rw [div_le_div_iff₀ hLN hLA]
    have : K1 * x * Real.log x ^ A * M ≤ K1 * x * Real.log x ^ ⌈A⌉₊ := by
      have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ K1 * x)
      linarith
    calc K1 * x * Real.log x ^ A = (K1 * x * Real.log x ^ A * M) / M := by field_simp
      _ ≤ (K1 * x * Real.log x ^ ⌈A⌉₊) / M := by gcongr
      _ = K1 / M * x * Real.log x ^ ⌈A⌉₊ := by ring
  have h5 : (K1 / M) * x / Real.log x ^ A ≤ (K1 / M + 1) * x / Real.log x ^ A := by
    gcongr
    linarith
  linarith

/-- P7: asymptotics of z0 = Y^(1/4) (log X ^ B)^(-2) with Y = X^(7/12 + eps/2). -/
theorem z0_asymptotics (B ε K' : ℝ) (hB : 0 < B) (hε : 0 < ε) (hK : 0 < K') :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      4 ≤ (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) * ((Real.log X) ^ B) ^ (-2 : ℤ) ∧
      2 * ((X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) * ((Real.log X) ^ B) ^ (-2 : ℤ)) ≤
        (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) ∧
      ∀ a : ℝ, ((X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) * ((Real.log X) ^ B) ^ (-2 : ℤ)) / 2 ≤ a →
        8 * K' / Real.log a ^ (2 * B) + 1 / a ≤ C * ((Real.log X) ^ B) ^ (-2 : ℤ) := by
  set s : ℝ := (7 / 12 + ε / 2) / 4 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hB2 : 0 < 2 * B := by linarith
  have hD : 0 < (s / 4) ^ (2 * B) := Real.rpow_pos_of_pos (by positivity) _
  have e1 := log_rpow_le_eventually (2 * B) s (1 / 4) hs0 (by norm_num)
  have e2 := log_rpow_le_eventually (4 * B) s (1 / 2) hs0 (by norm_num)
  have e3 := log_rpow_le_eventually (2 * B) (s / 2) 1 (by positivity) (by norm_num)
  have e4 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (s / 4) :=
    (tendsto_rpow_atTop (by positivity : 0 < s / 4)).eventually_ge_atTop 2
  have e5 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ (Real.log X) ^ (2 * B) :=
    ((tendsto_rpow_atTop hB2).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨8 * K' / (s / 4) ^ (2 * B) + 1, X0, by positivity, ?_⟩
  intro X hX
  obtain ⟨⟨h3, he1⟩, ⟨-, he2⟩, ⟨-, he3⟩, he4, he5⟩ := hX0 X hX
  have hX0' : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set P : ℝ := (Real.log X) ^ (2 * B) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL _
  have hXs : 0 < X ^ s := Real.rpow_pos_of_pos hX0' _
  have hT : ((Real.log X) ^ B) ^ (-2 : ℤ) = P⁻¹ := by
    rw [zpow_neg, zpow_two, hP, ← Real.rpow_add hL]
    ring_nf
  have hz : (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) = X ^ s := by
    rw [← Real.rpow_mul hX0'.le, hs]; ring_nf
  rw [hT, hz]
  have hP2 : P ^ 2 ≤ 1 / 2 * X ^ s := by
    have : P ^ 2 = (Real.log X) ^ (4 * B) := by
      rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num; ring_nf
    rw [this]; exact he2
  refine ⟨?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hPpos]; linarith
  · have : 2 * (X ^ s * P⁻¹) = X ^ s * (2 * P⁻¹) := by ring
    rw [this]
    have : 2 * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hPpos]; exact he5
    nlinarith
  · intro a ha
    -- X^(s/2) ≤ X^s / P
    have hz1 : X ^ (s / 2) ≤ X ^ s * P⁻¹ := by
      have hh : X ^ s = X ^ (s / 2) * X ^ (s / 2) := by
        rw [← Real.rpow_add hX0']; ring_nf
      have hXs2 : 0 < X ^ (s / 2) := Real.rpow_pos_of_pos hX0' _
      rw [hh, mul_assoc]
      have : 1 ≤ X ^ (s / 2) * P⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hPpos]; linarith
      nlinarith
    have hq : X ^ (s / 2) = X ^ (s / 4) * X ^ (s / 4) := by
      rw [← Real.rpow_add hX0']; ring_nf
    have hXq : 0 < X ^ (s / 4) := Real.rpow_pos_of_pos hX0' _
    have hat : X ^ (s / 4) ≤ a := by nlinarith
    have hapos : 0 < a := lt_of_lt_of_le hXq hat
    have hloga : s / 4 * Real.log X ≤ Real.log a := by
      have := Real.log_le_log hXq hat
      rwa [Real.log_rpow hX0'] at this
    have hpow : (s / 4) ^ (2 * B) * P ≤ (Real.log a) ^ (2 * B) := by
      rw [hP, ← Real.mul_rpow (by positivity) hL.le]
      exact Real.rpow_le_rpow (by positivity) hloga hB2.le
    have hlogapos : 0 < (Real.log a) ^ (2 * B) :=
      lt_of_lt_of_le (by positivity) hpow
    have t1 : 8 * K' / (Real.log a) ^ (2 * B) ≤ 8 * K' / (s / 4) ^ (2 * B) * P⁻¹ := by
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have t2 : 1 / a ≤ P⁻¹ := by
      have h1 : a ≥ X ^ s * P⁻¹ / 2 := ha
      have h2 : 1 / a ≤ 2 / (X ^ s * P⁻¹) := by
        rw [div_le_div_iff₀ hapos (by positivity)]
        linarith
      refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : P⁻¹ * (X ^ s * P⁻¹) = X ^ s * (P ^ 2)⁻¹ := by field_simp
      rw [this]
      have h3 : 2 ≤ X ^ s * (P ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      exact h3
    calc 8 * K' / (Real.log a) ^ (2 * B) + 1 / a
        ≤ 8 * K' / (s / 4) ^ (2 * B) * P⁻¹ + P⁻¹ := add_le_add t1 t2
      _ = _ := by ring

/-- P6a: the filtered sum of the leaf equals the Ioc sum. -/
theorem filter_sum_eq_Ioc {z : ℝ} {m : ℕ} (hz : 1 < z) :
    (∑ p ∈ (Finset.range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) =
      ∑ k ∈ (Finset.Ioc ⌊(((⌈z⌉₊ - 1 : ℕ) : ℝ))⌋₊ ⌊Real.sqrt m⌋₊).filter Nat.Prime,
        1 / ((k : ℝ) * Real.log ((m : ℝ) / k)) := by
  have hc2 : 2 ≤ ⌈z⌉₊ := by
    have h1 : (1:ℝ) < ⌈z⌉₊ := lt_of_lt_of_le hz (Nat.le_ceil z)
    have : 1 < ⌈z⌉₊ := by exact_mod_cast h1
    omega
  rw [Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  have hs : (0:ℝ) ≤ Real.sqrt m := Real.sqrt_nonneg _
  constructor
  · rintro ⟨_, hp, hzp, hpp⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · have : ⌈z⌉₊ ≤ p := Nat.ceil_le.mpr hzp
      omega
    · rw [Nat.le_floor_iff hs]
      apply Real.le_sqrt_of_sq_le
      have : ((p * p : ℕ) : ℝ) ≤ m := by exact_mod_cast hpp
      push_cast at this
      nlinarith
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hzp : z ≤ (p : ℝ) := Nat.ceil_le.mp (by omega)
    have h3 : (p : ℝ) ≤ Real.sqrt m := (Nat.le_floor_iff hs).mp h2
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    have hpp : (p : ℝ) * p ≤ m := by
      have := Real.mul_self_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      nlinarith
    have hpp' : p * p ≤ m := by exact_mod_cast hpp
    exact ⟨by have := Nat.le_mul_self p; omega, hp, hzp, hpp'⟩

/-- P6b: moving the lower limit from a to z costs at most 1 / a. -/
theorem kernel_integral_gap {M z a b : ℝ} (hz : 4 ≤ z) (hzb : z ≤ b) (hbM : b * b ≤ M)
    (ha : a = ((⌈z⌉₊ - 1 : ℕ) : ℝ)) :
    |(∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t))) -
        ∫ t in z..b, 1 / (t * Real.log t * Real.log (M / t))| ≤ 1 / a := by
  have hc' : (4:ℝ) ≤ ⌈z⌉₊ := hz.trans (Nat.le_ceil z)
  have hc : 4 ≤ ⌈z⌉₊ := by exact_mod_cast hc'
  have ha' : a = (⌈z⌉₊ : ℝ) - 1 := by
    rw [ha, Nat.cast_sub (by omega)]; simp
  have ha3 : (3:ℝ) ≤ a := by linarith
  have haz : a < z := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ z by linarith)
    linarith
  have hza : z - 1 ≤ a := by
    have := Nat.le_ceil z
    linarith
  have hb4 : 4 ≤ b := hz.trans hzb
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  -- pointwise facts on [a, b]
  have key : ∀ t, a ≤ t → t ≤ b →
      0 < t ∧ 1 ≤ Real.log t ∧ 1 ≤ Real.log (M / t) := by
    intro t h1 h2
    have ht : 0 < t := by linarith
    refine ⟨ht, ?_, ?_⟩
    · rw [Real.le_log_iff_exp_le ht]; linarith
    · have hMt : b ≤ M / t := by
        rw [le_div_iff₀ ht]; nlinarith
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hcont : ∀ u v, a ≤ u → v ≤ b → u ≤ v →
      IntervalIntegrable (fun t => 1 / (t * Real.log t * Real.log (M / t))) MeasureTheory.volume u v := by
    intro u v hu hv huv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    intro t ht
    obtain ⟨k1, k2, k3⟩ := key t (hu.trans ht.1) (ht.2.trans hv)
    apply ContinuousAt.continuousWithinAt
    have hMt : 0 < M / t := div_pos (by nlinarith) k1
    have hM : M / t ≠ 0 := hMt.ne'
    have c1 : ContinuousAt (fun t : ℝ => t) t := continuousAt_id
    have c2 : ContinuousAt (fun t : ℝ => Real.log t) t := Real.continuousAt_log k1.ne'
    have c3 : ContinuousAt (fun t : ℝ => Real.log (M / t)) t :=
      (Real.continuousAt_log hM).comp (continuousAt_const.div continuousAt_id k1.ne')
    refine continuousAt_const.div ((c1.mul c2).mul c3) ?_
    have : 0 < t * Real.log t * Real.log (M / t) := by positivity
    exact this.ne'
  have hI1 := hcont a b le_rfl le_rfl (by linarith)
  have hI2 := hcont z b (by linarith) le_rfl hzb
  have hI3 := hcont a z le_rfl hzb haz.le
  have hsub := intervalIntegral.integral_add_adjacent_intervals hI3 hI2
  have hsub' : (∫ t in a..b, 1 / (t * Real.log t * Real.log (M / t))) -
        ∫ t in z..b, 1 / (t * Real.log t * Real.log (M / t)) =
      ∫ t in a..z, 1 / (t * Real.log t * Real.log (M / t)) := by linarith
  rw [hsub']
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := z) (C := 1 / a)
    (f := fun t => 1 / (t * Real.log t * Real.log (M / t))) (by
      intro t ht
      rw [Set.uIoc_of_le haz.le] at ht
      obtain ⟨k1, k2, k3⟩ := key t ht.1.le (ht.2.trans hzb)
      have hpos : 0 < t * Real.log t * Real.log (M / t) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : t ≤ t * Real.log t * Real.log (M / t) := by
        calc t = t * 1 * 1 := by ring
          _ ≤ t * Real.log t * Real.log (M / t) := by gcongr
      calc 1 / (t * Real.log t * Real.log (M / t)) ≤ 1 / t :=
            one_div_le_one_div_of_le k1 h1
        _ ≤ 1 / a := one_div_le_one_div_of_le (by linarith) ht.1.le)
  rw [Real.norm_eq_abs] at hbd
  refine hbd.trans ?_
  have : |z - a| ≤ 1 := by
    rw [abs_of_pos (by linarith)]; linarith
  have ha0 : 0 < 1 / a := by positivity
  calc 1 / a * |z - a| ≤ 1 / a * 1 := by gcongr
    _ = 1 / a := mul_one _

/-- Wiring: the exact statement of `S7Semiprime.leaf_semiprime_density_integral`, from
the prime number theorem with the de la Vallee Poussin error term for psi, taken as the hypothesis
`hpsi`. The proof is Abel summation of the prime sum against the kernel
1 / (t log t log (m / t)), the error of theta against t, and the asymptotics of z0.
CONDITIONAL ON `hpsi`. -/
theorem semiprime_density_integral_of_psi (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hpsi : ∃ c K : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      |ψ x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  obtain ⟨c, K, hc, hψ⟩ := hpsi
  obtain ⟨K', hK', hθ⟩ := theta_power_saving hc hψ (2 * B)
  obtain ⟨C, X0, hC, hX⟩ := z0_asymptotics B ε K' hB hε hK'
  refine ⟨C, max X0 2, hC, fun X hXX m hm => ?_⟩
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hXX
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hXX
  obtain ⟨hz4, hz2, hbound⟩ := hX X hX0
  set z := Task506b.z0 X B ε with hzdef
  have hzeq : z = (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) * ((Real.log X) ^ B) ^ (-2 : ℤ) := rfl
  rw [← hzeq] at hz4 hz2 hbound
  have hYdef : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  rw [hYdef] at hm
  set Y := X ^ (7 / 12 + ε / 2) with hY
  have hm' : Real.sqrt Y / 2 ≤ (m : ℝ) := by
    have := (Finset.mem_filter.mp hm).2.1
    exact this
  -- the real endpoints
  set b := Real.sqrt (m : ℝ) with hb
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hzb : z ≤ b := by
    have hq : (Y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.sqrt_eq_rpow]; norm_num
    have hz0 : 0 ≤ z := by linarith
    rw [hb]
    apply Real.le_sqrt_of_sq_le
    have hsq : Real.sqrt Y ≥ 0 := Real.sqrt_nonneg _
    nlinarith [hq, hz2, hz0, hm']
  have hbb : b * b ≤ (m : ℝ) := by
    rw [hb, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  set a : ℝ := ((⌈z⌉₊ - 1 : ℕ) : ℝ) with ha
  have haz : z - 1 ≤ a := by
    have h1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    rw [ha, Nat.cast_sub h1, Nat.cast_one]
    have := Nat.le_ceil z
    linarith
  have haz' : a ≤ z := by
    have h1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    rw [ha, Nat.cast_sub h1, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
    linarith
  have ha3 : 3 ≤ a := by linarith
  have hab : a ≤ b := haz'.trans hzb
  have h1 := filter_sum_eq_Ioc (m := m) (show 1 < z by linarith)
  have h2 := density_core (K' := K') (A := 2 * B) (a := a) (b := b) (M := (m : ℝ)) hK'
    (by linarith) ha3 hab hbb hθ
  have h3 := kernel_integral_gap (M := (m : ℝ)) (z := z) (a := a) (b := b) hz4 hzb hbb ha
  have h4 : f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) =
      ∫ t in z..b, 1 / (t * Real.log t * Real.log ((m : ℝ) / t)) := by
    simp [f2Weight, hb]
  have h5 := hbound a (by linarith)
  rw [h4, h1]
  set S := ∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / ((k : ℝ) * Real.log ((m : ℝ) / k))
  set I1 := ∫ t in a..b, 1 / (t * Real.log t * Real.log ((m : ℝ) / t))
  set I2 := ∫ t in z..b, 1 / (t * Real.log t * Real.log ((m : ℝ) / t))
  have : |S - I2| ≤ |S - I1| + |I1 - I2| := abs_sub_le S I1 I2
  have ha0 : 0 < a := by linarith
  linarith

/-- The leaf `S7Semiprime.leaf_semiprime_density_integral`, with the prime number theorem input
discharged by `LeanLab.PNTPort.psi_explicit_strong`. -/
theorem semiprime_density_integral_proved (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  refine semiprime_density_integral_of_psi B ε hB hε ?_
  obtain ⟨c, hc, K, h⟩ := LeanLab.PNTPort.psi_explicit_strong
  exact ⟨c, K, hc, h⟩

/-- The twin check against the S7 leaf. -/
example : type_of% @semiprime_density_integral_proved =
    type_of% @S7Semiprime.leaf_semiprime_density_integral := rfl

/-- P0088 page 15, the exact statement of `leaf_block_square_semiprime_fixed_energy`, from the
discrete convolution leaf alone: the density integral leaf is replaced by the proved
`semiprime_density_integral_proved`. CONDITIONAL ON
`S7Semiprime.leaf_semiprime_fixed_energy_discrete` only. -/
theorem semiprime_fixed_energy_of_discrete (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := S7Semiprime.leaf_semiprime_fixed_energy_discrete B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := semiprime_density_integral_proved B ε hB hε hε'
  refine ⟨2 * C1 + 2 * (147 / 4 * C2 ^ 2), max (max X1 X2) 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set z := Task506b.z0 X B ε
  set P := (Real.log X ^ B) ^ (-2 : ℤ) with hPdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hP0 : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _) _
  have hPP : P ^ 2 = (Real.log X ^ B) ^ (-4 : ℤ) := by
    rw [hPdef, ← zpow_natCast, ← zpow_mul]
    norm_num
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu1
  have hsqW : Real.sqrt Y ≤ W := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hW1
  have hW0 : 0 < W := hsY.trans_le hsqW
  -- the discrete density and the error coefficient
  set D : ℕ → ℝ := fun m => ∑ p ∈ (Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))
  set I : ℕ → ℝ := fun m => f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ)
  set a := squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
    (fun m => ((D m : ℝ) : ℂ))
  set e : ℕ → ℂ := fun m => if χ = 1 then ((D m - I m : ℝ) : ℂ) else 0
  have hsplit : squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((I m : ℝ) : ℂ)) = fun m => a m + e m := by
    funext m
    simp only [a, e, squareCharacterCoefficient]
    split_ifs <;> push_cast <;> ring
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have he : ∀ m ∈ squareWindow Y, ‖e m‖ ≤ C2 * P := by
    intro m hm
    have hb := h2 X hx2 m hm
    simp only [e]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hb
    · rw [norm_zero]
      exact mul_nonneg hC2.le hP0
  have hE := S7Semiprime.additiveSquareEnergy_le_of_norm_le hY0 hu0 (mul_nonneg hC2.le hP0) e he
  have hfac : 2 * u / Real.sqrt Y + 1 ≤ 7 * W / Real.sqrt Y := by
    rw [div_add_one hsY.ne', div_le_div_iff_of_pos_right hsY]
    linarith
  have hfac0 : 0 ≤ 2 * u / Real.sqrt Y + 1 := by positivity
  have hE' : additiveSquareEnergy Y u e ≤ 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
    refine hE.trans ?_
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hstep : (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2 ≤ (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hfac (by positivity)) 2
    calc (Y - Y / 4) * (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2
        ≤ (Y - Y / 4) * (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * P ^ 2 := by
          rw [mul_pow, div_pow, hsq]
          field_simp
          ring
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by rw [hPP]
  change additiveSquareEnergy Y u (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((I m : ℝ) : ℂ))) ≤ _
  rw [hsplit]
  refine (S7Semiprime.additiveSquareEnergy_add_le hY0.le a e).trans ?_
  have hA' : additiveSquareEnergy Y u a ≤ C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := hA
  nlinarith [hA', hE']

/-- The twin check against the S5-KG2 leaf. -/
example : type_of% @semiprime_fixed_energy_of_discrete =
    type_of% @S5Semiprime.leaf_block_square_semiprime_fixed_energy := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6Density

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.abel_density
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.deriv_kernel_bound
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.kernel_integral_le
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.density_core
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.theta_power_saving
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.z0_asymptotics
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.filter_sum_eq_Ioc
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.kernel_integral_gap
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.semiprime_density_integral_of_psi
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.semiprime_density_integral_proved
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6Density.semiprime_fixed_energy_of_discrete
