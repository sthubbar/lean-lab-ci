import LeanLab.ExceptionalSet.DQLemma9Decisions
/-!
Audit of the lab helper leaf_fejer_sum_representation.
The theorem below negates its closed type, copied from the sealed declaration.
The witness uses a zero, b one quarter, s zero and H two with the prescribed coefficients.
The right side is independent of x. The left values at zero and one half are opposite
and nonzero. This is a defect in the lab formalization, not a paper error claim.
Source context: P0082 page359, the omitted finite Fourier counting argument.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.Task723
open Real Finset MeasureTheory
open LeanLab.ExceptionalSet.U1539 (eC)
theorem fejer_sum_representation_false : ¬ (∀ (a b s : ℝ) (H : ℕ) (hH : 1 ≤ H) (x : ℝ) (F : ℕ → ℂ)
    (hF : ∀ h, F h =
      (2 * 12 * (1 - ((h : ℝ) + 1) / (H : ℝ))) •
        ∫ y in (0 : ℝ)..1,
          (if Int.fract (y - (a - s)) < b - a + 2 * s then (1 : ℂ) else 0) *
            eC (-(((h : ℝ) + 1) * y))),
    (∑ h ∈ Finset.range H, (F h * eC (((h : ℝ) + 1) * x)).re) =
      12 * (∫ t in (0 : ℝ)..1,
        (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eC (((k : ℝ) + 1) * (x - t))‖ ^ 2 *
          (if Int.fract (x - t - (a - s)) < b - a + 2 * s then (1 : ℝ) else 0))
      - 12 * (∫ y in (0 : ℝ)..1,
          (if Int.fract (y - (a - s)) < b - a + 2 * s then (1 : ℝ) else 0))) := by
  classical
  intro h
  have he (n : ℤ) : eC (n : ℝ) = 1 := by
    unfold eC
    convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> push_cast <;> ring
  have hperiod (n : ℤ) : Function.Periodic (fun u : ℝ => eC ((n : ℝ) * u)) 1 := by
    intro u
    change eC ((n : ℝ) * (u + 1)) = eC ((n : ℝ) * u)
    rw [show (n : ℝ) * (u + 1) = n * u + n by ring, DQLemma9.eC_add_l9, he, mul_one]
  let G : ℝ → ℝ := fun u => (1 / 2 : ℝ) *
    ‖∑ k ∈ range 2, eC (((k : ℝ) + 1) * u)‖ ^ 2 *
      (if Int.fract u < 1 / 4 then (1 : ℝ) else 0)
  have hp1 (u : ℝ) : eC (u + 1) = eC u := by simpa using hperiod 1 u
  have hp2 (u : ℝ) : eC (2 * (u + 1)) = eC (2 * u) := by simpa using hperiod 2 u
  have hG : Function.Periodic G 1 := by
    intro u
    dsimp [G]
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one, one_mul]
    rw [hp1 u, hp2 u, Int.fract_add_one]
  have hGI (x : ℝ) : (∫ t in (0 : ℝ)..1, G (x - t)) = ∫ t in (0 : ℝ)..1, G t := by
    rw [intervalIntegral.integral_comp_sub_left]
    convert hG.intervalIntegral_add_eq (x - 1) 0 using 1 <;> congr 1 <;> ring
  let K : ℂ := ∫ y in (0 : ℝ)..1,
    (if Int.fract y < 1 / 4 then (1 : ℂ) else 0) * eC (-y)
  have hK : K = ∫ y in (0 : ℝ)..(1 / 4 : ℝ), eC (-y) := by
    let f : ℝ → ℂ := fun y => (if y < 1 / 4 then (1 : ℂ) else 0) * eC (-y)
    have hc : Continuous (fun y : ℝ => eC (-y)) := by unfold eC; fun_prop
    have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
      have hm : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := by
        exact ((Measurable.ite measurableSet_Iio measurable_const measurable_const).mul
          hc.measurable).aestronglyMeasurable
      refine IntervalIntegrable.mono_fun (f := fun _ : ℝ => (1 : ℂ)) intervalIntegrable_const hm ?_
      exact Filter.Eventually.of_forall fun y => by
        dsimp only [f]
        split_ifs <;> simp [U1539.norm_eC]
    have hred : K = ∫ y in (0 : ℝ)..1, f y := by
      apply intervalIntegral.integral_congr_uIoo
      intro y hy
      rw [Set.uIoo_of_le (by norm_num)] at hy
      simp only [K, f, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
    rw [hred, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) 1)]
    have hz : (∫ y in (1 / 4 : ℝ)..1, f y) = 0 := by
      trans ∫ _y in (1 / 4 : ℝ)..1, (0 : ℂ)
      · apply intervalIntegral.integral_congr_uIoo
        intro y hy
        rw [Set.uIoo_of_le (by norm_num)] at hy
        dsimp only [f]
        rw [if_neg (not_lt.mpr hy.1.le), zero_mul]
      · simp
    rw [hz, add_zero]
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [Set.uIoo_of_le (by norm_num)] at hy
    dsimp only [f]
    rw [if_pos hy.2, one_mul]
  have hKre : K.re = 1 / (2 * Real.pi) := by
    rw [hK]
    have hc : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    have heq : (fun y : ℝ => eC (-y)) = fun y : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * y) := by
      funext y; unfold eC; congr 1; push_cast; ring
    rw [heq, integral_exp_mul_complex hc]
    have hq : -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 4 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hq, Complex.exp_neg_pi_div_two_mul_I]
    norm_num [Complex.div_re, Complex.normSq, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im]
  let F : ℕ → ℂ := fun j =>
    (24 * (1 - ((j : ℝ) + 1) / 2)) • ∫ y in (0 : ℝ)..1,
      (if Int.fract y < 1 / 4 then (1 : ℂ) else 0) * eC (-(((j : ℝ) + 1) * y))
  have hF0 : F 0 = (12 : ℝ) • K := by norm_num [F, K]
  have hF1 : F 1 = 0 := by norm_num [F]
  have hhalf : eC (1 / 2) = -1 := by
    unfold eC
    convert Complex.exp_pi_mul_I using 1 <;> push_cast <;> ring
  have hx (x : ℝ) := h 0 (1 / 4) 0 2 (by norm_num) x F (by intro j; norm_num [F])
  have ha := hx 0
  have hb := hx (1 / 2)
  have hr (x : ℝ) :
      (∫ t in (0 : ℝ)..1, (1 / ((2 : ℕ) : ℝ)) *
        ‖∑ k ∈ range 2, eC (((k : ℝ) + 1) * (x - t))‖ ^ 2 *
          (if Int.fract (x - t - ((0 : ℝ) - 0)) < 1 / 4 - 0 + 2 * 0 then (1 : ℝ) else 0))
        = ∫ t in (0 : ℝ)..1, G t := by simpa [G] using hGI x
  rw [hr 0] at ha
  rw [hr (1 / 2)] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hF1, zero_mul,
    Complex.zero_re, add_zero, Nat.cast_zero, zero_add, one_mul] at ha hb
  have he0 : eC 0 = 1 := by simp [eC]
  simp only [zero_mul, he0, mul_one] at ha
  rw [hhalf, mul_neg_one, Complex.neg_re] at hb
  simp only [sub_zero, zero_mul, add_zero] at ha hb
  have hz : (F 0).re = 0 := by linarith
  rw [hF0] at hz
  simp only [Complex.smul_re, smul_eq_mul] at hz
  rw [hKre] at hz
  field_simp [Real.pi_ne_zero] at hz <;> norm_num at hz
end LeanLab.ExceptionalSet.Task723

#print axioms LeanLab.ExceptionalSet.Task723.fejer_sum_representation_false
