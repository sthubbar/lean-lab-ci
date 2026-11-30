import LeanLab.BHP1997.Fable1129M1ShiftIdentity

/-!
# BHP1997 M1, the Cauchy step on one block of shifts

Baker, Harman, Pintz 1997 (P0069), the far range of the Perron cut: after the shift
identity `Fable1129M1ShiftIdentity.shift_identity`, each block of shifts `u ∈ [U1, U2]`
is bounded by the Cauchy Schwarz inequality with the measure `du / u`, whose total mass
on `[U1, U2]` is `log (U2 / U1)`. Standard: Cauchy Schwarz for integrals.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Fable1129M1CauchyStep

open MeasureTheory Complex
open LeanLab.BHP1997.Fable1129M1CutSteps LeanLab.BHP1997.Fable1129M1ShiftIdentity

/-- Cauchy Schwarz with the measure `du / u` on one block of shifts: for `0 < U1 ≤ U2`
and continuous `g`, `‖∫_{U1}^{U2} g(u)/u du‖^2 ≤ log (U2/U1) * ∫_{U1}^{U2} ‖g(u)‖^2 / u du`. -/
theorem shift_block_norm_sq_le {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) {g : ℝ → ℂ}
    (hg : Continuous g) :
    ‖∫ u in U1..U2, g u / (u : ℂ)‖ ^ 2
      ≤ Real.log (U2 / U1) * ∫ u in U1..U2, ‖g u‖ ^ 2 / u := by
  rcases hU.eq_or_lt with rfl | hlt
  · simp
  have hpos : ∀ u ∈ Set.uIcc U1 U2, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hU] at hu; exact lt_of_lt_of_le hU1 hu.1
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc U1 U2) :=
    fun u hu => (continuousAt_inv₀ (hpos u hu).ne').continuousWithinAt
  have hL : ∫ u in U1..U2, u⁻¹ = Real.log (U2 / U1) :=
    integral_inv_of_pos hU1 (hU1.trans_le hU)
  have hL0 : 0 < Real.log (U2 / U1) := Real.log_pos (by rw [lt_div_iff₀ hU1]; simpa using hlt)
  have hn : Continuous fun u => ‖g u‖ := hg.norm
  have hiA : IntervalIntegrable (fun u => ‖g u‖ * u⁻¹) volume U1 U2 :=
    (hn.continuousOn.mul hinvc).intervalIntegrable
  have hiB : IntervalIntegrable (fun u => ‖g u‖ ^ 2 * u⁻¹) volume U1 U2 :=
    ((hn.pow 2).continuousOn.mul hinvc).intervalIntegrable
  have hiL : IntervalIntegrable (fun u : ℝ => u⁻¹) volume U1 U2 := hinvc.intervalIntegrable
  have h1 : ‖∫ u in U1..U2, g u / (u : ℂ)‖ ≤ ∫ u in U1..U2, ‖g u‖ * u⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hU).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp [div_eq_mul_inv, abs_of_pos (hpos u hu)]
  have hB' : ∫ u in U1..U2, ‖g u‖ ^ 2 / u = ∫ u in U1..U2, ‖g u‖ ^ 2 * u⁻¹ := by
    simp [div_eq_mul_inv]
  rw [hB']
  generalize hA : ∫ u in U1..U2, ‖g u‖ * u⁻¹ = A at h1
  generalize hB : ∫ u in U1..U2, ‖g u‖ ^ 2 * u⁻¹ = B
  generalize hLL : Real.log (U2 / U1) = L at hL hL0
  have hquad : ∀ c : ℝ, 0 ≤ B - 2 * c * A + c ^ 2 * L := by
    intro c
    have h0 : 0 ≤ ∫ u in U1..U2, (‖g u‖ ^ 2 * u⁻¹ - 2 * c * (‖g u‖ * u⁻¹) + c ^ 2 * u⁻¹) := by
      refine intervalIntegral.integral_nonneg hU fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
      have e : ‖g u‖ ^ 2 * u⁻¹ - 2 * c * (‖g u‖ * u⁻¹) + c ^ 2 * u⁻¹
          = (‖g u‖ - c) ^ 2 * u⁻¹ := by ring
      rw [e]; positivity
    rw [intervalIntegral.integral_add (hiB.sub (hiA.const_mul _)) (hiL.const_mul _),
      intervalIntegral.integral_sub hiB (hiA.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hL, hA, hB] at h0
    exact h0
  have hsq : ‖∫ u in U1..U2, g u / (u : ℂ)‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans ?_
  have h2 := hquad (A / L)
  have e : B - 2 * (A / L) * A + (A / L) ^ 2 * L = B - A ^ 2 / L := by
    field_simp; ring
  rw [e] at h2
  have h3 : A ^ 2 / L ≤ B := by linarith
  rw [div_le_iff₀ hL0] at h3
  linarith

/-- Cauchy Schwarz on a block for a difference of two unimodular twists: if
`X = (1/(2πi)) ∫_{U1}^{U2} (p(u) a(u) - q(u) b(u)) du/u` with `|p| = |q| = 1`, then
`|X|^2 ≤ (1/(2π^2)) log (U2/U1) ∫_{U1}^{U2} (|a(u)|^2 + |b(u)|^2) du/u`. -/
theorem twisted_block_norm_sq_le {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2)
    {a b p q : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hq : Continuous q) (hp1 : ∀ u, ‖p u‖ = 1) (hq1 : ∀ u, ‖q u‖ = 1) {X : ℂ}
    (hX : X = 1 / (2 * (Real.pi : ℂ) * I) * ∫ u in U1..U2, (p u * a u - q u * b u) / (u : ℂ)) :
    ‖X‖ ^ 2 ≤ 1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) *
      ∫ u in U1..U2, (‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u) := by
  have hg : Continuous fun u => p u * a u - q u * b u := (hp.mul ha).sub (hq.mul hb)
  have hcs := shift_block_norm_sq_le hU1 hU hg
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc U1 U2) := by
    intro u hu
    rw [Set.uIcc_of_le hU] at hu
    exact (continuousAt_inv₀ (lt_of_lt_of_le hU1 hu.1).ne').continuousWithinAt
  have hi1 : IntervalIntegrable (fun u => ‖p u * a u - q u * b u‖ ^ 2 / u) volume U1 U2 := by
    simp only [div_eq_mul_inv]
    exact ((hg.norm.pow 2).continuousOn.mul hinvc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => 2 * ((‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u)) volume U1 U2 := by
    simp only [div_eq_mul_inv]
    exact (continuousOn_const.mul
      (((ha.norm.pow 2).add (hb.norm.pow 2)).continuousOn.mul hinvc)).intervalIntegrable
  have hmono : ∫ u in U1..U2, ‖p u * a u - q u * b u‖ ^ 2 / u
      ≤ ∫ u in U1..U2, 2 * ((‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u) := by
    refine intervalIntegral.integral_mono_on hU hi1 hi2 fun u hu => ?_
    have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
    have h1 : ‖p u * a u - q u * b u‖ ≤ ‖a u‖ + ‖b u‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hp1, hq1, one_mul, one_mul]
    have h2 : ‖p u * a u - q u * b u‖ ^ 2 ≤ 2 * (‖a u‖ ^ 2 + ‖b u‖ ^ 2) := by
      nlinarith [norm_nonneg (p u * a u - q u * b u), norm_nonneg (a u), norm_nonneg (b u),
        sq_nonneg (‖a u‖ - ‖b u‖)]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hu0.le
  rw [intervalIntegral.integral_const_mul] at hmono
  have hlog : 0 ≤ Real.log (U2 / U1) :=
    Real.log_nonneg (by rw [le_div_iff₀ hU1]; simpa using hU)
  have hc : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ^ 2 = 1 / (4 * Real.pi ^ 2) := by
    simp [abs_of_pos Real.pi_pos]; ring
  rw [hX, norm_mul, mul_pow, hc]
  have hpi : (0 : ℝ) < 1 / (4 * Real.pi ^ 2) := by positivity
  calc 1 / (4 * Real.pi ^ 2) * ‖∫ u in U1..U2, (p u * a u - q u * b u) / (u : ℂ)‖ ^ 2
      ≤ 1 / (4 * Real.pi ^ 2) * (Real.log (U2 / U1) *
          (2 * ∫ u in U1..U2, (‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hmono hlog)) hpi.le
    _ = _ := by ring

/-- The Cauchy step applied to the shift identity, P0069 page 43 display 5.2: the squared
norm of the polynomial cut to the block `[U1, U2]` is at most
`(1/(2π^2)) log (U2/U1) ∫_{U1}^{U2} (|G(t+u)|^2 + |G(t-u)|^2) du/u`, with
`G(s) = ∑ c(m) χ(m) m^(-1/2 - is)`. -/
theorem cut_block_norm_sq_le {U1 U2 N : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (hN : 0 < N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) :
    ‖∑ m ∈ S, (((c m * (cutWeight U2 N m - cutWeight U1 N m) : ℝ) : ℂ) * χ m) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) * ∫ u in U1..U2,
        (‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)‖ ^ 2 +
          ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ^ 2)
          / u) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hG : ∀ f : ℝ → ℝ, Continuous f → Continuous fun u : ℝ =>
      ∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((f u : ℝ) : ℂ) * I) := by
    intro f hf
    refine continuous_finsetSum _ fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
    refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      fun u => ?_
    rw [Complex.cpow_def_of_ne_zero hm0]; exact Complex.exp_ne_zero _
  have hn : ∀ z : ℂ, z.re = 0 → ‖(N : ℂ) ^ z‖ = 1 := by
    intro z hz
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN, hz, Real.rpow_zero]
  exact twisted_block_norm_sq_le hU1 hU (hG (fun u => t + u) (by fun_prop))
    (hG (fun u => t - u) (by fun_prop))
    (p := fun u : ℝ => (N : ℂ) ^ ((u : ℂ) * I)) (q := fun u : ℝ => (N : ℂ) ^ (-((u : ℂ) * I)))
    (Continuous.const_cpow (by fun_prop) (Or.inl hNc))
    (Continuous.const_cpow (by fun_prop) (Or.inl hNc))
    (fun u => hn _ (by simp)) (fun u => hn _ (by simp))
    (shift_identity hU1 hU hN S hS c χ t)

end LeanLab.BHP1997.Fable1129M1CauchyStep
