/-
P0044, Cai 2002, pages 603 to 604, display 4.13: the prime number theorem in the counting form and
the generic weighted prime sum bound of Split118SieveTwoHuxleyPNTWeighted.lean, proved from it.
`leaf118_pi_of_psi` passes from the Chebyshev ψ form, the form of `psi_explicit_strong` in
PNTPort/StrongPNT/Bridge.lean, to the π form with li118, by ψ - θ ≤ 2 sqrt(x) log x and Abel
summation. `leaf118TwoH_pnt_weighted_of_pi` is the Abel summation of a nonnegative C^1 weight
against π - li, with the lower bounds f(t) ≥ f(b)(t/b)^3 and f(t) ≥ f(a)(a/t)^3 controlling the
boundary terms. `leaf118TwoH_pnt_weighted_closed` is the exact generic statement, proved from the
lab's `psi_explicit_strong`.
AI wrote the Lean code, Claude, burst-20261210, session S4. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.AnalyticInputs118
import LeanLab.PNTPort.StrongPNT.Bridge

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

lemma leaf118_sqrt_eq (x : ℝ) (hx : 0 < x) : √x = Real.exp (Real.log x / 2) := by
  rw [Real.exp_half, Real.exp_log hx]

lemma leaf118_A (c x : ℝ) (hc : 0 ≤ c) (hx : 1 ≤ x) :
    Real.log x * Real.exp (c * √(Real.log x)) ≤ 4 * Real.exp (c ^ 2) * √x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  set L := Real.log x with hLdef
  set s := √L with hs
  have hss : s ^ 2 = L := Real.sq_sqrt hL
  have h1 : L ≤ 4 * Real.exp (L / 4) := by
    have := Real.add_one_le_exp (L / 4)
    linarith
  have h2 : c * s ≤ c ^ 2 + L / 4 := by nlinarith [sq_nonneg (c - s / 2)]
  rw [leaf118_sqrt_eq x hx0]
  calc L * Real.exp (c * s) ≤ (4 * Real.exp (L / 4)) * Real.exp (c ^ 2 + L / 4) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
    _ = 4 * Real.exp (c ^ 2) * Real.exp (L / 2) := by
        rw [Real.exp_add]
        have : Real.exp (L / 2) = Real.exp (L / 4) * Real.exp (L / 4) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]; ring

lemma leaf118_A' (c x : ℝ) (hc : 0 ≤ c) (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.exp (c ^ 2) * √x * Real.exp (-(c * √(Real.log x))) := by
  have h := leaf118_A c x hc hx
  calc Real.log x = Real.log x * Real.exp (c * √(Real.log x)) * Real.exp (-(c * √(Real.log x))) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

lemma leaf118_B (c x : ℝ) (hx : 1 ≤ x) :
    Real.exp (c * √(Real.log x)) ≤ Real.exp (c ^ 2 / 2) * √x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  set L := Real.log x with hLdef
  set s := √L with hs
  have hss : s ^ 2 = L := Real.sq_sqrt hL
  have h2 : c * s ≤ c ^ 2 / 2 + L / 2 := by nlinarith [sq_nonneg (c - s)]
  rw [leaf118_sqrt_eq x hx0, ← Real.exp_add]
  exact Real.exp_le_exp.mpr h2

lemma leaf118_D (c x : ℝ) (hx : 1 ≤ x) :
    √x ≤ Real.exp (c ^ 2 / 2) * (x * Real.exp (-(c * √(Real.log x)))) := by
  have hx0 : 0 < x := by linarith
  have hB := leaf118_B c x hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hsp : 0 < √x := Real.sqrt_pos.mpr hx0
  have he := Real.exp_pos (c * √(Real.log x))
  have hne : Real.exp (-(c * √(Real.log x))) = (Real.exp (c * √(Real.log x)))⁻¹ := Real.exp_neg _
  rw [hne]
  have : √x * Real.exp (c * √(Real.log x)) ≤ Real.exp (c ^ 2 / 2) * x := by
    calc √x * Real.exp (c * √(Real.log x)) ≤ √x * (Real.exp (c ^ 2 / 2) * √x) :=
          mul_le_mul_of_nonneg_left hB hsp.le
      _ = Real.exp (c ^ 2 / 2) * (√x * √x) := by ring
      _ = Real.exp (c ^ 2 / 2) * x := by rw [hsq]
  have e2 : Real.exp (c ^ 2 / 2) * (x * (Real.exp (c * √(Real.log x)))⁻¹) =
      Real.exp (c ^ 2 / 2) * x / Real.exp (c * √(Real.log x)) := by
    field_simp
  rw [e2, le_div_iff₀ he]
  exact this

lemma leaf118_one_le (c x : ℝ) (hx : 1 ≤ x) :
    1 ≤ Real.exp (c ^ 2 / 2) * (x * Real.exp (-(c * √(Real.log x)))) := by
  have h1 : 1 ≤ √x := by rw [Real.one_le_sqrt]; exact hx
  exact h1.trans (leaf118_D c x hx)

lemma leaf118_theta_bound (c K : ℝ) (hc : 0 < c)
    (hK : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * √(Real.log x))) :
    ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤
      (max K 0 + 8 * Real.exp (c ^ 2)) * (x * Real.exp (-c * √(Real.log x))) := by
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h1 := abs_le.mp (hK x hx)
  have h2 := Chebyshev.psi_sub_theta_le hx1
  have h3 := Chebyshev.theta_le_psi x
  have hA : 0 < x * Real.exp (-c * √(Real.log x)) := by positivity
  have hneg : -c * √(Real.log x) = -(c * √(Real.log x)) := by ring
  have h4 := leaf118_A' c x hc.le hx1
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hsp : 0 < √x := Real.sqrt_pos.mpr hx0
  have h5 : 2 * √x * Real.log x ≤ 8 * Real.exp (c ^ 2) * (x * Real.exp (-c * √(Real.log x))) := by
    rw [hneg]
    calc 2 * √x * Real.log x ≤ 2 * √x * (4 * Real.exp (c ^ 2) * √x * Real.exp (-(c * √(Real.log x)))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 8 * Real.exp (c ^ 2) * ((√x * √x) * Real.exp (-(c * √(Real.log x)))) := by ring
      _ = _ := by rw [hsq]
  have hKA : K * x * Real.exp (-c * √(Real.log x)) ≤ max K 0 * (x * Real.exp (-c * √(Real.log x))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left K 0) hA.le
  have hKA2 : -(max K 0 * (x * Real.exp (-c * √(Real.log x)))) ≤ -(K * x * Real.exp (-c * √(Real.log x))) := by
    linarith
  have hKpos : 0 ≤ max K 0 * (x * Real.exp (-c * √(Real.log x))) :=
    mul_nonneg (le_max_right _ _) hA.le
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

lemma leaf118_int_f (c x : ℝ) (hc : 0 < c) (hx : 2 ≤ x) :
    ∫ t in (2:ℝ)..x, Real.exp (-c * √(Real.log t)) ≤
      √x + x * Real.exp (-(c / 2) * √(Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hsx : √x ≤ x := by
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set m := max 2 √x with hm
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmx : m ≤ x := max_le hx hsx
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * √(Real.log t))) (Set.Icc 2 x) := by
    apply Continuous.comp_continuousOn Real.continuous_exp
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuous_sqrt.comp_continuousOn
    apply Real.continuousOn_log.mono
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  have hii : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t : ℝ => Real.exp (-c * √(Real.log t))) MeasureTheory.volume a b := by
    intro a b ha hab hb
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hcont.mono (Set.Icc_subset_Icc ha hb)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 2 m le_rfl hm2 hmx) (hii m x hm2 hmx le_rfl)]
  have part1 : ∫ t in (2:ℝ)..m, Real.exp (-c * √(Real.log t)) ≤ √x := by
    have : ∫ t in (2:ℝ)..m, Real.exp (-c * √(Real.log t)) ≤ ∫ t in (2:ℝ)..m, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hm2 (hii 2 m le_rfl hm2 hmx)
        (by simp)
      intro t ht
      have : -c * √(Real.log t) ≤ 0 := by
        have : 0 ≤ √(Real.log t) := Real.sqrt_nonneg _
        nlinarith
      calc Real.exp (-c * √(Real.log t)) ≤ Real.exp 0 := Real.exp_le_exp.mpr this
        _ = 1 := Real.exp_zero
    refine this.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have : m - 2 ≤ √x := by
      rcases le_total 2 √x with h | h
      · rw [hm, max_eq_right h]; linarith
      · rw [hm, max_eq_left h]; simp
    exact this
  have part2 : ∫ t in m..x, Real.exp (-c * √(Real.log t)) ≤
      x * Real.exp (-(c / 2) * √(Real.log x)) := by
    have : ∫ t in m..x, Real.exp (-c * √(Real.log t)) ≤
        ∫ t in m..x, Real.exp (-(c / 2) * √(Real.log x)) := by
      apply intervalIntegral.integral_mono_on hmx (hii m x hm2 hmx le_rfl) (by simp)
      intro t ht
      apply Real.exp_le_exp.mpr
      have ht2 : 2 ≤ t := hm2.trans ht.1
      have htm : √x ≤ t := (le_max_right _ _).trans ht.1
      have hlog : Real.log x / 2 ≤ Real.log t := by
        have := Real.log_le_log (Real.sqrt_pos.mpr hx0) htm
        rwa [Real.log_sqrt hx0.le] at this
      have hs : √(Real.log x) ≤ 2 * √(Real.log t) := by
        have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        have : √(Real.log x) ≤ √(4 * Real.log t) := Real.sqrt_le_sqrt (by linarith)
        rw [Real.sqrt_mul (by norm_num)] at this
        have h4 : √(4:ℝ) = 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rwa [h4] at this
      nlinarith [Real.sqrt_nonneg (Real.log t), Real.sqrt_nonneg (Real.log x)]
    refine this.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have : 0 ≤ Real.exp (-(c / 2) * √(Real.log x)) := (Real.exp_pos _).le
    have hmpos : 0 ≤ m := by linarith
    nlinarith
  linarith

lemma leaf118_li (x : ℝ) (hx : 2 ≤ x) :
    li118 x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
  have hlogpos : ∀ t ∈ Set.uIcc (2:ℝ) x, 0 < Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact Real.log_pos (by linarith [ht.1])
  have hd : ∀ t ∈ Set.uIcc (2:ℝ) x,
      HasDerivAt (fun t : ℝ => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have hl := hlogpos t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hl.ne'
    refine HasDerivAt.congr_deriv this ?_
    simp only [id]
    field_simp
  have hc1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    intro t ht
    have hl := hlogpos t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt Real.log t := Real.continuousAt_log ht0
    exact continuousAt_const.div this hl.ne'
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x :=
    hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hint := hi1.sub hi2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hsplit : li118 x = (∫ t in (2:ℝ)..x, (1 / Real.log t - 1 / Real.log t ^ 2)) +
      ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_add hint hi2]
    unfold li118
    apply intervalIntegral.integral_congr
    intro t _
    simp
  rw [hsplit, hftc]

lemma leaf118_pi_li (x : ℝ) (hx : 2 ≤ x) :
    ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) - li118 x =
      (Chebyshev.theta x - x) / Real.log x +
      (∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) + 2 / Real.log 2 := by
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  rw [hpi, leaf118_li x hx]
  have hi1 : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hcongr : ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) =
      (∫ t in (2:ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) -
        ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simp only
    by_cases hl : Real.log t ^ 2 = 0
    · simp [hl]
    · field_simp
  rw [hcongr]
  ring

theorem leaf118_pi_of_psi (hpsi : (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)))) : (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → |((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) - li118 x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c, hc, K, hK⟩ := hpsi
  have hθ := leaf118_theta_bound c K hc hK
  set K1 := max K 0 + 8 * Real.exp (c ^ 2) with hK1
  have hK1pos : 0 ≤ K1 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := Real.exp ((c / 2) ^ 2 / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨c / 2, by positivity,
    K1 / Real.log 2 + K1 / Real.log 2 ^ 2 * (E + 1) + 2 / Real.log 2 * E, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set A := x * Real.exp (-(c / 2) * √(Real.log x)) with hA
  have hApos : 0 < A := by positivity
  have hAc : x * Real.exp (-c * √(Real.log x)) ≤ A := by
    apply mul_le_mul_of_nonneg_left _ hx0.le
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sqrt_nonneg (Real.log x)]
  have hneg : -(c / 2 * √(Real.log x)) = -(c / 2) * √(Real.log x) := by ring
  have hsqA : √x ≤ E * A := by
    have := leaf118_D (c / 2) x hx1
    rwa [hneg] at this
  have honeA : 1 ≤ E * A := by
    have := leaf118_one_le (c / 2) x hx1
    rwa [hneg] at this
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [leaf118_pi_li x hx]
  -- term 1
  have t1 : |(Chebyshev.theta x - x) / Real.log x| ≤ K1 / Real.log 2 * A := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hl2 hlogx)]
    calc |Chebyshev.theta x - x| / Real.log x ≤ |Chebyshev.theta x - x| / Real.log 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) hl2 hlogx
      _ ≤ (K1 * A) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hl2.le
          exact (hθ x hx).trans (mul_le_mul_of_nonneg_left hAc hK1pos)
      _ = K1 / Real.log 2 * A := by ring
  -- term 2
  have t2 : |∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)| ≤
      K1 / Real.log 2 ^ 2 * (E + 1) * A := by
    have hbound : ‖∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)‖ ≤
        ∫ t in (2:ℝ)..x, K1 / Real.log 2 ^ 2 * Real.exp (-c * √(Real.log t)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hx
      · apply Filter.Eventually.of_forall
        intro t ht
        have ht2 : 2 ≤ t := ht.1.le
        have ht0 : 0 < t := by linarith
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
        have hb := hθ t ht2
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2),
          div_le_iff₀ (by positivity)]
        have hsq : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith
        have hef : 0 < Real.exp (-c * √(Real.log t)) := Real.exp_pos _
        calc |Chebyshev.theta t - t| ≤ K1 * (t * Real.exp (-c * √(Real.log t))) := hb
          _ = K1 / Real.log 2 ^ 2 * Real.exp (-c * √(Real.log t)) * (t * Real.log 2 ^ 2) := by
              field_simp
          _ ≤ K1 / Real.log 2 ^ 2 * Real.exp (-c * √(Real.log t)) * (t * Real.log t ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hsq ht0.le
      · apply IntervalIntegrable.const_mul
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hx]
        apply Continuous.comp_continuousOn Real.continuous_exp
        apply ContinuousOn.mul continuousOn_const
        apply Real.continuous_sqrt.comp_continuousOn
        apply Real.continuousOn_log.mono
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1]
    rw [intervalIntegral.integral_const_mul] at hbound
    have hf := leaf118_int_f c x hc hx
    have hconst : 0 ≤ K1 / Real.log 2 ^ 2 := by positivity
    rw [Real.norm_eq_abs] at hbound
    refine hbound.trans ?_
    calc K1 / Real.log 2 ^ 2 * ∫ t in (2:ℝ)..x, Real.exp (-c * √(Real.log t))
        ≤ K1 / Real.log 2 ^ 2 * (√x + A) := mul_le_mul_of_nonneg_left hf hconst
      _ ≤ K1 / Real.log 2 ^ 2 * (E * A + A) := by
          apply mul_le_mul_of_nonneg_left _ hconst; linarith
      _ = K1 / Real.log 2 ^ 2 * (E + 1) * A := by ring
  have t3 : |2 / Real.log 2| ≤ 2 / Real.log 2 * E * A := by
    rw [abs_of_pos (by positivity)]
    have : 0 ≤ 2 / Real.log 2 := by positivity
    nlinarith
  calc _ ≤ |(Chebyshev.theta x - x) / Real.log x +
          (∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2))| + |2 / Real.log 2| :=
        abs_add_le _ _
    _ ≤ |(Chebyshev.theta x - x) / Real.log x| +
          |∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2)| + |2 / Real.log 2| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by
        have : (K1 / Real.log 2 + K1 / Real.log 2 ^ 2 * (E + 1) + 2 / Real.log 2 * E) * x *
            Real.exp (-(c / 2) * √(Real.log x)) =
            (K1 / Real.log 2 + K1 / Real.log 2 ^ 2 * (E + 1) + 2 / Real.log 2 * E) * A := by
          rw [hA]; ring
        rw [this]
        nlinarith [t1, t2, t3]

lemma abelP_single_118PW (a b p : ℝ) (hap : a ≤ p) (hpb : p ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hgc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t) :
    f p = f b - ∫ t in a..b, (Set.Ici p).indicator g t := by
  have hgi : IntervalIntegrable g MeasureTheory.volume a b :=
    (hgc.mono (by simp [Set.uIcc_of_le (hap.trans hpb)])).intervalIntegrable
  have hab : a ≤ b := hap.trans hpb
  have hgi1 : IntervalIntegrable g MeasureTheory.volume a p :=
    hgi.mono_set (by rw [Set.uIcc_of_le hap, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hpb)
  have hgi2 : IntervalIntegrable g MeasureTheory.volume p b :=
    hgi.mono_set (by rw [Set.uIcc_of_le hpb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left hap)
  have hI : ∀ x y : ℝ, IntervalIntegrable g MeasureTheory.volume x y →
      IntervalIntegrable ((Set.Ici p).indicator g) MeasureTheory.volume x y := by
    intro x y h
    rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator measurableSet_Ici
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ _ hgi1) (hI _ _ hgi2)]
  have h1 : ∫ t in a..p, (Set.Ici p).indicator g t = 0 := by
    have : ∫ t in a..p, (Set.Ici p).indicator g t = ∫ t in a..p, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t : ℝ, t ≠ p := by
        have : (MeasureTheory.volume : MeasureTheory.Measure ℝ) {p} = 0 := by simp
        rw [MeasureTheory.ae_iff]; simpa using this
      filter_upwards [hne] with t ht htm
      rw [Set.uIoc_of_le hap] at htm
      have : t < p := lt_of_le_of_ne htm.2 ht
      simp [Set.indicator_of_notMem (show t ∉ Set.Ici p by simpa using this)]
    simpa using this
  have h2 : ∫ t in p..b, (Set.Ici p).indicator g t = ∫ t in p..b, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hpb] at ht
    exact Set.indicator_of_mem (by simpa using ht.1) _
  have h3 : ∫ t in p..b, g t = f b - f p := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpb
    · exact hfc.mono (Set.Icc_subset_Icc_left hap)
    · intro t ht
      exact hd t ⟨lt_of_le_of_lt hap ht.1, ht.2⟩
    · exact hgi2
  rw [h1, h2, h3]; ring


def Sp (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)

def Ap (a b : ℝ) : ℕ :=
  ((Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < a)).card

lemma primeCounting_eq_card_118PW (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma Sp_count_118PW (a b t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t < b) :
    (((Sp a b).filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) - (Ap a b : ℝ) := by
  have hb : 0 ≤ b := by linarith
  have ht : 0 ≤ t := ha.trans hat
  have key : Nat.primeCounting ⌊t⌋₊ = ((Sp a b).filter (fun p : ℕ => (p : ℝ) ≤ t)).card + Ap a b := by
    rw [primeCounting_eq_card_118PW]
    have e1 : (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime =
        (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ t) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        have hpt : (p : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (by omega)
        refine ⟨?_, h2, hpt⟩
        have : p ≤ ⌊b⌋₊ := Nat.le_floor (by linarith)
        omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2⟩
        have := (Nat.le_floor_iff ht).mpr h3
        omega
    rw [e1, ← Finset.card_filter_add_card_filter_not (s := (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ t)) (fun p : ℕ => a ≤ (p : ℝ))]
    congr 1
    · congr 1
      ext p
      simp only [Sp, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2, h4, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, h2, h4, h5⟩, h3⟩
        exact ⟨⟨h1, h2, h3⟩, h4⟩
    · unfold Ap
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, not_le]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h4⟩
        exact ⟨⟨h1, h2, by linarith⟩, h4⟩
  rw [key]; push_cast; ring

lemma abel_S_118PW (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hgc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t) :
    ∑ p ∈ Sp a b, f p = ((Sp a b).card : ℝ) * f b -
      ∫ t in a..b, g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - (Ap a b : ℝ)) := by
  have hgi : IntervalIntegrable g MeasureTheory.volume a b :=
    (hgc.mono (by simp [Set.uIcc_of_le hab])).intervalIntegrable
  have hind : ∀ p : ℕ, IntervalIntegrable ((Set.Ici (p:ℝ)).indicator g) MeasureTheory.volume a b := by
    intro p
    rw [intervalIntegrable_iff] at hgi ⊢
    exact hgi.indicator measurableSet_Ici
  have h1 : ∀ p ∈ Sp a b, f p = f b - ∫ t in a..b, (Set.Ici (p:ℝ)).indicator g t := by
    intro p hp
    simp only [Sp, Finset.mem_filter] at hp
    exact abelP_single_118PW a b p hp.2.2.1 hp.2.2.2.le f g hfc hgc hd
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← intervalIntegral.integral_finset_sum (fun p _ => hind p)]
  congr 1
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t : ℝ, t ≠ b := by
    have : (MeasureTheory.volume : MeasureTheory.Measure ℝ) {b} = 0 := by simp
    rw [MeasureTheory.ae_iff]; simpa using this
  filter_upwards [hne] with t ht htm
  rw [Set.uIoc_of_le hab] at htm
  have htb : t < b := lt_of_le_of_ne htm.2 ht
  have := Sp_count_118PW a b t ha htm.1.le htb
  rw [← this]
  simp only [Set.indicator_apply, Set.mem_Ici]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring


lemma card_facts_118PW (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Sp a b).card : ℝ) + (Ap a b : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤ (Ap a b : ℝ) + 1 := by
  constructor
  · have hd : Disjoint (Sp a b)
        ((Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < a)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Sp, Finset.mem_filter] at h1 h2
      linarith [h1.2.2.1, h2.2.2]
    have hsub : Sp a b ∪ (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < a)
        ⊆ (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Sp, Finset.mem_union, Finset.mem_filter] at hp ⊢
      rcases hp with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, ← primeCounting_eq_card_118PW] at this
    unfold Ap
    exact_mod_cast this
  · have hsub : (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime ⊆
        insert ⌊a⌋₊ ((Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < a)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hp ⊢
      by_cases h : (p : ℝ) < a
      · right
        have : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
        exact ⟨by omega, hp.2, h⟩
      · left
        have h1 : p ≤ ⌊a⌋₊ := by omega
        have h2 : ⌊a⌋₊ ≤ p := Nat.floor_le_of_le (not_lt.mp h)
        omega
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [← primeCounting_eq_card_118PW] at this
    unfold Ap
    exact_mod_cast this

lemma sum_primeIndicator_118PW (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (if k.Prime then (1:ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
  rw [Finset.sum_boole, primeCounting_eq_card_118PW]
  congr 2
  ext k; simp [Nat.lt_succ_iff]

lemma intInt_pi_118PW (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (g : ℝ → ℝ) (hgc : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => g t * (Nat.primeCounting ⌊t⌋₊ : ℝ)) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have := integrableOn_mul_sum_Icc (m := 0) (fun k : ℕ => if k.Prime then (1:ℝ) else 0) ha
    (hgc.integrableOn_Icc (μ := MeasureTheory.volume))
  simp only [sum_primeIndicator_118PW] at this
  exact this


lemma li118_hasDerivAt_118PW (t : ℝ) (ht : 2 < t) : HasDerivAt li118 (1 / Real.log t) t := by
  have hc : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.Ioi 1) := by
    apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
    · intro s hs; exact (Real.log_pos hs).ne'
    · intro s hs; exact ne_of_gt (lt_trans one_pos hs)
  have hint : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) MeasureTheory.volume 2 t := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [Set.uIcc_of_le ht.le]
    intro s hs; simp only [Set.mem_Icc] at hs; simp only [Set.mem_Ioi]; linarith [hs.1]
  have hmeas := hc.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioi t (by simp only [Set.mem_Ioi]; linarith)
  have hca : ContinuousAt (fun s : ℝ => 1 / Real.log s) t :=
    hc.continuousAt (Ioi_mem_nhds (by linarith))
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca

lemma main_upper_118PW (a b : ℝ) (ha : 2 < a) (hab : a < b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hgc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) :
    ∑ p ∈ Sp a b, f p ≤ (∫ t in a..b, f t / Real.log t)
      + f b * ((Nat.primeCounting ⌊b⌋₊ : ℝ) - li118 b)
      + f a * (li118 a - (Nat.primeCounting ⌊a⌋₊ : ℝ) + 1)
      - ∫ t in a..b, g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t) := by
  have ha0 : 0 ≤ a := by linarith
  have hab' := hab.le
  have hS := abel_S_118PW a b ha0 hab' f g hfc hgc hd
  obtain ⟨hc1, hc2⟩ := card_facts_118PW a b ha0 hab'
  have hsub : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab'
  have hgi : IntervalIntegrable g MeasureTheory.volume a b :=
    (hgc.mono hsub.le).intervalIntegrable
  have hliD : ∀ t ∈ Set.Icc a b, HasDerivAt li118 (1 / Real.log t) t :=
    fun t ht => li118_hasDerivAt_118PW t (by linarith [ht.1])
  have hlic : ContinuousOn li118 (Set.Icc a b) :=
    fun t ht => (hliD t ht).continuousAt.continuousWithinAt
  have hlogc : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
    · intro s hs; exact (Real.log_pos (by linarith [hs.1])).ne'
    · intro s hs; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hs.1]
  have hloi : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b :=
    (hlogc.mono hsub.le).intervalIntegrable
  -- integration by parts
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (a := a) (b := b) (u := f) (v := li118) (u' := g) (v' := fun t => 1 / Real.log t)
    (by rw [hsub]; exact hfc)
    (by rw [hsub]; exact hlic)
    (by rw [min_eq_left hab', max_eq_right hab']; intro x hx; exact (hd x hx).hasDerivWithinAt)
    (by rw [min_eq_left hab', max_eq_right hab']; intro x hx
        exact (hliD x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt)
    hgi hloi
  have hgli : IntervalIntegrable (fun t => g t * li118 t) MeasureTheory.volume a b :=
    hgi.mul_continuousOn (hlic.mono hsub.le)
  have hgpi := intInt_pi_118PW a b ha0 hab' g hgc
  have hgE : IntervalIntegrable (fun t => g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t))
      MeasureTheory.volume a b := by
    have e : (fun t => g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t)) =
        (fun t => g t * (Nat.primeCounting ⌊t⌋₊ : ℝ)) - fun t => g t * li118 t := by
      funext t; simp [mul_sub]
    rw [e]; exact hgpi.sub hgli
  have hg_int : ∫ t in a..b, g t = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' hfc hd hgi
  have hJ : ∫ t in a..b, g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - (Ap a b : ℝ)) =
      (∫ t in a..b, g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t)) + (∫ t in a..b, g t * li118 t)
        - (Ap a b : ℝ) * (f b - f a) := by
    rw [← hg_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hgE hgli,
      ← intervalIntegral.integral_sub (hgE.add hgli) (hgi.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only; ring
  simp only [mul_one_div] at hibp
  have h1 := mul_nonneg hfb (sub_nonneg.2 hc1)
  have h2 := mul_nonneg hfa (show (0:ℝ) ≤ (Ap a b : ℝ) + 1 - (Nat.primeCounting ⌊a⌋₊ : ℝ) by linarith)
  rw [hS, hJ]
  nlinarith [h1, h2, hibp]


lemma hasDeriv_h_118PW (a b : ℝ) (ha : 0 < a) (f g : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x => f x / x ^ 3) ((g t * t ^ 3 - f t * (3 * t ^ 2)) / (t ^ 3) ^ 2) t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  exact (hd t ht).div h2 (by positivity)

lemma f_lower_b_118PW (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, |g t| ≤ 3 * f t / t) :
    ∀ t ∈ Set.Icc a b, f b * t ^ 3 ≤ f t * b ^ 3 := by
  have hanti : AntitoneOn (fun x => f x / x ^ 3) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact hfc.div (continuousOn_pow 3) (fun x hx => by
        have : 0 < x := by linarith [hx.1]
        positivity)
    · rw [interior_Icc]
      exact fun t ht => (hasDeriv_h_118PW a b ha f g hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hasDeriv_h_118PW a b ha f g hd t ht).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 := (abs_le.mp (hg t ht)).2
      have h2 : g t * t ≤ 3 * f t := by
        have := mul_le_mul_of_nonneg_right h1 ht0.le
        rwa [div_mul_cancel₀ _ ht0.ne'] at this
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [pow_pos ht0 2]
  intro t ht
  have := hanti ht ⟨hab, le_rfl⟩ ht.2
  have ht0 : 0 < t := by linarith [ht.1]
  have hb0 : 0 < b := by linarith
  simp only at this
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
  linarith

lemma hasDeriv_k_118PW (a b : ℝ) (f g : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x => f x * x ^ 3) (g t * t ^ 3 + f t * (3 * t ^ 2)) t := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  exact (hd t ht).mul h2

lemma f_lower_a_118PW (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, |g t| ≤ 3 * f t / t) :
    ∀ t ∈ Set.Icc a b, f a * a ^ 3 ≤ f t * t ^ 3 := by
  have hmono : MonotoneOn (fun x => f x * x ^ 3) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact hfc.mul (continuousOn_pow 3)
    · rw [interior_Icc]
      exact fun t ht => (hasDeriv_k_118PW a b f g hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hasDeriv_k_118PW a b f g hd t ht).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 := (abs_le.mp (hg t ht)).1
      have h2 : -(3 * f t) ≤ g t * t := by
        have := mul_le_mul_of_nonneg_right h1 ht0.le
        rw [neg_mul, div_mul_cancel₀ _ ht0.ne'] at this
        exact this
      nlinarith [pow_pos ht0 2]
  intro t ht
  exact hmono ⟨le_rfl, hab⟩ ht ht.1


lemma phi_cont_118PW (a b : ℝ) (ha : 1 < a) (f : ℝ → ℝ) (hfc : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun t => f t / Real.log t) (Set.Icc a b) := by
  apply hfc.div (Real.continuousOn_log.mono ?_)
  · intro s hs; exact (Real.log_pos (by linarith [hs.1])).ne'
  · intro s hs; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hs.1]

lemma lowb_118PW (a b : ℝ) (ha : 2 < a) (hab : 2 * a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, |g t| ≤ 3 * f t / t)
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    f b * b / Real.log b ≤ (64 / 15) * ∫ t in a..b, f t / Real.log t := by
  have hb : 0 < b := by linarith
  have hab' : a ≤ b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hpc := phi_cont_118PW a b (by linarith) f hfc
  have hsub : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab'
  have hpi : IntervalIntegrable (fun t => f t / Real.log t) MeasureTheory.volume a b :=
    (hpc.mono hsub.le).intervalIntegrable
  have h1 : ∫ t in (b/2)..b, f t / Real.log t ≤ ∫ t in a..b, f t / Real.log t := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
    · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have : t ∈ Set.Icc a b := ⟨by linarith [ht.1], ht.2⟩
      exact div_nonneg (hf0 t this) (Real.log_pos (by linarith [this.1])).le
    · exact hpi
  set c0 := f b / (b ^ 3 * Real.log b) with hc0
  have hlow := f_lower_b_118PW a b (by linarith) hab' f g hfc hd hg
  have hfb : 0 ≤ f b := hf0 b ⟨hab', le_rfl⟩
  have h2 : ∫ t in (b/2)..b, c0 * t ^ 3 ≤ ∫ t in (b/2)..b, f t / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    · apply (hpc.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    · intro t ht
      have ht' : t ∈ Set.Icc a b := ⟨by linarith [ht.1], ht.2⟩
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht'.1])
      have hlle : Real.log t ≤ Real.log b := Real.log_le_log ht0 ht.2
      have key := hlow t ht'
      rw [hc0, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hlt]
      have ht3 : 0 ≤ f b * t ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlle ht3, mul_le_mul_of_nonneg_right key hlb.le]
  have h3 : ∫ t in (b/2)..b, c0 * t ^ 3 = c0 * ((b ^ 4 - (b/2) ^ 4) / 4) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have h4 : f b * b / Real.log b = (64/15) * (c0 * ((b ^ 4 - (b/2) ^ 4) / 4)) := by
    rw [hc0]; field_simp; ring
  rw [h4]
  have : c0 * ((b ^ 4 - (b/2) ^ 4) / 4) ≤ ∫ t in a..b, f t / Real.log t := by
    rw [← h3]; exact h2.trans h1
  linarith

lemma lowa_118PW (a b : ℝ) (ha : 2 < a) (hab : 2 * a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, |g t| ≤ 3 * f t / t)
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    f a * a / Real.log a ≤ 16 * ∫ t in a..b, f t / Real.log t := by
  have hab' : a ≤ b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hpc := phi_cont_118PW a b (by linarith) f hfc
  have hsub : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab'
  have hpi : IntervalIntegrable (fun t => f t / Real.log t) MeasureTheory.volume a b :=
    (hpc.mono hsub.le).intervalIntegrable
  have h1 : ∫ t in a..(2*a), f t / Real.log t ≤ ∫ t in a..b, f t / Real.log t := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) hab
    · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      exact div_nonneg (hf0 t this) (Real.log_pos (by linarith [this.1])).le
    · exact hpi
  have hlow := f_lower_a_118PW a b (by linarith) hab' f g hfc hd hg
  have hfa : 0 ≤ f a := hf0 a ⟨le_rfl, hab'⟩
  have h2 : ∫ t in a..(2*a), f a / (16 * Real.log a) ≤ ∫ t in a..(2*a), f t / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · apply (hpc.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl hab
    · intro t ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1, by linarith [ht.2]⟩
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht'.1])
      have hlle : Real.log t ≤ 2 * Real.log a := by
        have : Real.log t ≤ Real.log (2 * a) := Real.log_le_log ht0 ht.2
        rw [Real.log_mul (by norm_num) (by linarith)] at this
        have := Real.log_le_log (by norm_num : (0:ℝ) < 2) ha.le
        linarith
      have key := hlow t ht'
      have hft := hf0 t ht'
      have h8 : f a ≤ 8 * f t := by
        have h3 : f a * a ^ 3 ≤ f t * (2 * a) ^ 3 := by
          refine key.trans ?_
          apply mul_le_mul_of_nonneg_left _ hft
          exact pow_le_pow_left₀ ht0.le ht.2 3
        have : 0 < a ^ 3 := by positivity
        nlinarith
      rw [div_le_div_iff₀ (by positivity) hlt]
      nlinarith [mul_le_mul_of_nonneg_left hlle hft, mul_le_mul_of_nonneg_right h8 hla.le]
  have h3 : ∫ t in a..(2*a), f a / (16 * Real.log a) = a * (f a / (16 * Real.log a)) := by
    rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have h4 : f a * a / Real.log a = 16 * (a * (f a / (16 * Real.log a))) := by
    field_simp
  rw [h4]
  have : a * (f a / (16 * Real.log a)) ≤ ∫ t in a..b, f t / Real.log t := by
    rw [← h3]; exact h2.trans h1
  linarith


lemma eta_small_118PW (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ t : ℝ, X ≤ t → Real.exp (-c * Real.sqrt (Real.log t)) * Real.log t ≤ δ := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Filter.Tendsto (fun t : ℝ => c * Real.sqrt (Real.log t)) Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  have h3 := ((h1.comp h2).const_mul ((c ^ 2)⁻¹))
  rw [mul_zero] at h3
  have h4 := h3.eventually (gt_mem_nhds hδ)
  have h5 := h4.and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h5
  refine ⟨X, fun t ht => ?_⟩
  obtain ⟨h6, h7⟩ := hX t ht
  have hl : 0 ≤ Real.log t := Real.log_nonneg h7
  simp only [Function.comp] at h6
  have e : (c ^ 2)⁻¹ * ((c * Real.sqrt (Real.log t)) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log t)))) =
      Real.exp (-c * Real.sqrt (Real.log t)) * Real.log t := by
    rw [mul_pow, Real.sq_sqrt hl, neg_mul]
    field_simp
  rw [e] at h6
  exact h6.le

lemma eta_ge_118PW (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : Real.exp (c ^ 2) ≤ t) :
    1 ≤ t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlog : c ^ 2 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at this
  have hs : c ≤ Real.sqrt (Real.log t) := by
    rw [show c = Real.sqrt (c ^ 2) by rw [Real.sqrt_sq hc.le]]
    exact Real.sqrt_le_sqrt hlog
  have hl0 : 0 ≤ Real.log t := le_trans (sq_nonneg c) hlog
  have e0 : t * Real.exp (-c * Real.sqrt (Real.log t)) =
      Real.exp (Real.log t + -c * Real.sqrt (Real.log t)) := by
    rw [Real.exp_add, Real.exp_log ht0]
  rw [e0]
  apply Real.one_le_exp
  have e : Real.log t = Real.sqrt (Real.log t) * Real.sqrt (Real.log t) := (Real.mul_self_sqrt hl0).symm
  nlinarith [Real.sqrt_nonneg (Real.log t)]


theorem leaf118TwoH_pnt_weighted_of_pi (hpi : (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → |((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) - li118 x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ a b : ℝ, X0 ≤ a → 2 * a ≤ b → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ f t) →
      (∀ t ∈ Set.Ioo a b, |deriv f t| ≤ 3 * f t / t) →
      ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p ≤
        (1 + ε) * ∫ t in a..b, f t / Real.log t := by
  obtain ⟨c, hc, K, hK⟩ := hpi
  set M : ℝ := max K 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hKM : K ≤ M := le_max_left _ _
  have hK' : ∀ x : ℝ, 2 ≤ x → |((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) - li118 x| ≤
      M * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    intro x hx
    refine (hK x hx).trans ?_
    have : 0 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
    nlinarith
  set δ : ℝ := ε / (40 * M) with hδdef
  have hδ : 0 < δ := by positivity
  have hεδ : 40 * M * δ = ε := by rw [hδdef]; field_simp
  obtain ⟨X1, hX1⟩ := eta_small_118PW c δ hc hδ
  refine ⟨max (max 3 X1) (Real.exp (c ^ 2)), le_trans (by norm_num) (le_trans (le_max_left 3 X1) (le_max_left _ _)), ?_⟩
  intro a b haX hab f hcd hf0 hder
  have ha3 : 3 ≤ a := le_trans (le_trans (le_max_left 3 X1) (le_max_left _ _)) haX
  have haX1 : X1 ≤ a := le_trans (le_trans (le_max_right 3 X1) (le_max_left _ _)) haX
  have haE : Real.exp (c ^ 2) ≤ a := le_trans (le_max_right _ _) haX
  have ha2 : 2 < a := by linarith
  have hab' : a ≤ b := by linarith
  have hbX1 : X1 ≤ b := by linarith
  have hsub : Set.Icc a b ⊆ Set.Icc a b := le_rfl
  have hfc : ContinuousOn f (Set.Icc a b) := hcd.continuousOn
  set g : ℝ → ℝ := derivWithin f (Set.Icc a b) with hgdef
  have hgc : ContinuousOn g (Set.Icc a b) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
  have hgeq : ∀ t ∈ Set.Ioo a b, g t = deriv f t := by
    intro t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hdf : DifferentiableOn ℝ f (Set.Icc a b) := hcd.differentiableOn one_ne_zero
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t := by
    intro t ht
    rw [hgeq t ht]
    exact (hdf.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hg : ∀ t ∈ Set.Ioo a b, |g t| ≤ 3 * f t / t := by
    intro t ht; rw [hgeq t ht]; exact hder t ht
  have hfa : 0 ≤ f a := hf0 a ⟨le_rfl, hab'⟩
  have hfb : 0 ≤ f b := hf0 b ⟨hab', le_rfl⟩
  have hmain := main_upper_118PW a b ha2 (by linarith) f g hfc hgc hd hfa hfb
  have hLb := lowb_118PW a b ha2 hab f g hfc hd hg hf0
  have hLa := lowa_118PW a b ha2 hab f g hfc hd hg hf0
  set I := ∫ t in a..b, f t / Real.log t with hI
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hIn : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hab'
    intro t ht
    exact div_nonneg (hf0 t ht) (Real.log_pos (by linarith [ht.1])).le
  -- boundary at b
  set ηa := Real.exp (-c * Real.sqrt (Real.log a)) with hηa
  set ηb := Real.exp (-c * Real.sqrt (Real.log b)) with hηb
  have hηa0 : 0 < ηa := Real.exp_pos _
  have hηb0 : 0 < ηb := Real.exp_pos _
  have hδa : ηa * Real.log a ≤ δ := hX1 a haX1
  have hδb : ηb * Real.log b ≤ δ := hX1 b hbX1
  have hEb := (abs_le.mp (hK' b (by linarith))).2
  have hEa := (abs_le.mp (hK' a (by linarith))).1
  have hηa1 : 1 ≤ a * ηa := eta_ge_118PW c hc a haE
  have hbound_b : f b * ((Nat.primeCounting ⌊b⌋₊ : ℝ) - li118 b) ≤ (M * δ) * ((64 / 15) * I) := by
    calc f b * ((Nat.primeCounting ⌊b⌋₊ : ℝ) - li118 b) ≤ f b * (M * b * ηb) :=
          mul_le_mul_of_nonneg_left hEb hfb
      _ = (M * (ηb * Real.log b)) * (f b * b / Real.log b) := by field_simp
      _ ≤ (M * δ) * ((64 / 15) * I) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hδb hM0.le
          · exact hLb
          · exact div_nonneg (mul_nonneg hfb (by linarith)) hlogb.le
          · exact mul_nonneg hM0.le hδ.le
  have hbound_a : f a * (li118 a - (Nat.primeCounting ⌊a⌋₊ : ℝ) + 1) ≤ (2 * M * δ) * (16 * I) := by
    have h1 : li118 a - (Nat.primeCounting ⌊a⌋₊ : ℝ) + 1 ≤ 2 * M * (a * ηa) := by
      have : M * a * ηa = M * (a * ηa) := by ring
      nlinarith
    calc f a * (li118 a - (Nat.primeCounting ⌊a⌋₊ : ℝ) + 1) ≤ f a * (2 * M * (a * ηa)) :=
          mul_le_mul_of_nonneg_left h1 hfa
      _ = (2 * M * (ηa * Real.log a)) * (f a * a / Real.log a) := by field_simp
      _ ≤ (2 * M * δ) * (16 * I) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hδa (by positivity)
          · exact hLa
          · exact div_nonneg (mul_nonneg hfa (by linarith)) hloga.le
          · exact mul_nonneg (mul_nonneg (by norm_num) hM0.le) hδ.le
  -- integral term
  have hsubI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab'
  have hliD : ∀ t ∈ Set.Icc a b, HasDerivAt li118 (1 / Real.log t) t :=
    fun t ht => li118_hasDerivAt_118PW t (by linarith [ht.1])
  have hlic : ContinuousOn li118 (Set.Icc a b) :=
    fun t ht => (hliD t ht).continuousAt.continuousWithinAt
  have hgi : IntervalIntegrable g MeasureTheory.volume a b :=
    (hgc.mono hsubI.le).intervalIntegrable
  have hgli : IntervalIntegrable (fun t => g t * li118 t) MeasureTheory.volume a b :=
    hgi.mul_continuousOn (hlic.mono hsubI.le)
  have hgpi := intInt_pi_118PW a b (by linarith) hab' g hgc
  have hgE : IntervalIntegrable (fun t => g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t))
      MeasureTheory.volume a b := by
    have e : (fun t => g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t)) =
        (fun t => g t * (Nat.primeCounting ⌊t⌋₊ : ℝ)) - fun t => g t * li118 t := by
      funext t; simp [mul_sub]
    rw [e]; exact hgpi.sub hgli
  have hpc := phi_cont_118PW a b (by linarith) f hfc
  have hpi : IntervalIntegrable (fun t => f t / Real.log t) MeasureTheory.volume a b :=
    (hpc.mono hsubI.le).intervalIntegrable
  have hgEabs : |∫ t in a..b, g t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) - li118 t)| ≤ (3 * M * δ) * I := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab').trans ?_
    have : (3 * M * δ) * I = ∫ t in a..b, (3 * M * δ) * (f t / Real.log t) := by
      rw [hI, intervalIntegral.integral_const_mul]
    rw [this]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab' hgE.abs (hpi.const_mul _)
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hft : 0 ≤ f t := hf0 t ⟨ht.1.le, ht.2.le⟩
    set ηt := Real.exp (-c * Real.sqrt (Real.log t)) with hηt
    have hηt0 : 0 < ηt := Real.exp_pos _
    have hδt : ηt * Real.log t ≤ δ := hX1 t (by linarith [ht.1])
    have hE := hK' t (by linarith [ht.1])
    rw [abs_mul]
    have h1 : |g t| * |((Nat.primeCounting ⌊t⌋₊ : ℕ) : ℝ) - li118 t| ≤
        (3 * f t / t) * (M * t * ηt) :=
      mul_le_mul (hg t ht) hE (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    have e : (3 * f t / t) * (M * t * ηt) = (3 * M) * (ηt * Real.log t) * (f t / Real.log t) := by
      field_simp
    rw [e]
    have : 0 ≤ f t / Real.log t := div_nonneg hft hlt.le
    have h3 : (3 * M) * (ηt * Real.log t) ≤ (3 * M) * δ :=
      mul_le_mul_of_nonneg_left hδt (by positivity)
    calc (3 * M) * (ηt * Real.log t) * (f t / Real.log t) ≤ (3 * M) * δ * (f t / Real.log t) :=
          mul_le_mul_of_nonneg_right h3 this
      _ = 3 * M * δ * (f t / Real.log t) := by ring
  have hgEl := (abs_le.mp hgEabs).1
  have hεI : ε * I = 40 * M * δ * I := by rw [hεδ]
  show ∑ p ∈ Sp a b, f p ≤ (1 + ε) * I
  nlinarith [hmain, hbound_a, hbound_b, hgEl, hεI]

/-- Cai 2002 page 603 to 604, display 4.13: the generic weighted prime sum bound, from the lab's
prime number theorem with de la Vallée Poussin error term `LeanLab.PNTPort.psi_explicit_strong`.
Proved, so the generic statement is no longer a LEAF. -/
theorem leaf118TwoH_pnt_weighted_closed (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ a b : ℝ, X0 ≤ a → 2 * a ≤ b → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ f t) →
      (∀ t ∈ Set.Ioo a b, |deriv f t| ≤ 3 * f t / t) →
      ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p ≤
        (1 + ε) * ∫ t in a..b, f t / Real.log t :=
  leaf118TwoH_pnt_weighted_of_pi (leaf118_pi_of_psi LeanLab.PNTPort.psi_explicit_strong) ε hε

end LeanLab.Cai2002
