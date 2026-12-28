import LeanLab.ChirreHagen2025.SelbergPolynomial
import LeanLab.PNTPort.ExplicitPsi1.TrivialLimit

/-!
P0075 pages 4 and 5, displays 2.7 and 2.10.
https://arxiv.org/abs/2512.23534
The pointwise Selberg estimate is separated from its elementary integration.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.Decomp429b

open MeasureTheory Decomp377a

private lemma deriv_zeta_zero_eq_log2pi_m4w7z :
    deriv riemannZeta 0 / riemannZeta 0 = Real.log (2 * Real.pi) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  have hc : (2 : ℂ) * ↑Real.pi = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ← Complex.ofReal_log (mul_nonneg (by norm_num) Real.pi_pos.le)]
  field_simp

private lemma log_two_pi_bounds_m4w7z :
    (1.8 : ℝ) ≤ Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) ≤ 1.9 := by
  have h2pi0 : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · rw [Real.le_log_iff_exp_le h2pi0]
    have he : Real.exp (0.8 : ℝ) ≤ (∑ m ∈ Finset.range 10,
        (0.8 : ℝ) ^ m / m.factorial) +
        (0.8 : ℝ) ^ 10 * (10 + 1) / ((10 : ℕ).factorial * 10) :=
      Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < (10 : ℕ))
    have hsum : (∑ m ∈ Finset.range 10, (0.8 : ℝ) ^ m / m.factorial) +
        (0.8 : ℝ) ^ 10 * (10 + 1) / ((10 : ℕ).factorial * 10) =
        (220054706129 / 98876953125 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at he
    have he1 := Real.exp_one_lt_d9.le
    have hsplit : Real.exp (1.8 : ℝ) = Real.exp 1 * Real.exp (0.8 : ℝ) := by
      rw [show (1.8 : ℝ) = 1 + 0.8 by norm_num, Real.exp_add]
    rw [hsplit]
    have hprod := mul_le_mul he1 he (Real.exp_pos _).le (by norm_num)
    have hnum : 2.7182818286 * (220054706129 / 98876953125 : ℝ) < 6.28 := by norm_num
    have hpi2 : (6.28 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d6]
    exact hprod.trans (hnum.le.trans hpi2.le)
  · rw [Real.log_le_iff_le_exp h2pi0]
    have hlow : (∑ m ∈ Finset.range 12, (0.9 : ℝ) ^ m / m.factorial) ≤ Real.exp 0.9 :=
      Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9) 12
    have hsum : (∑ m ∈ Finset.range 12, (0.9 : ℝ) ^ m / m.factorial) =
        (121209241286608799 / 49280000000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hlow
    have he1 := Real.exp_one_gt_d9.le
    have hsplit : Real.exp (1.9 : ℝ) = Real.exp 1 * Real.exp (0.9 : ℝ) := by
      rw [show (1.9 : ℝ) = 1 + 0.9 by norm_num, Real.exp_add]
    rw [hsplit]
    have hprod := mul_le_mul he1 hlow (by norm_num) (Real.exp_pos 1).le
    have hnum : (6.29 : ℝ) < 2.7182818283 * (121209241286608799 / 49280000000000000) := by norm_num
    have hpi2 : 2 * Real.pi < 6.29 := by linarith [Real.pi_lt_d6]
    exact hpi2.le.trans (hnum.le.trans hprod)

private lemma integral_Ioi_cpow_m4w7z {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
    (∫ x in Set.Ioi c, (x : ℂ) ^ a) = -(c : ℂ) ^ (a + 1) / (a + 1) :=
  integral_Ioi_cpow_of_lt ha hc

private lemma integral_w1_cpow_Ioi_m4w7z (n : ℕ) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) *
      (x : ℂ) ^ (-s - 1)) = (n : ℂ) ^ (-s) / (s * (s + 1)) := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hsub : Set.Ioi (n : ℝ) ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi hn0
  have hzero : ∀ x ∈ Set.Ioi (1 : ℝ) \ Set.Ioi (n : ℝ),
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1) = 0 := by
    intro x hx
    rw [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioi, not_lt] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hle : (1 : ℝ) ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    have hw : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) = 0 :=
      LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
    simp [hw]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (f := fun x : ℝ => (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) *
      (x : ℂ) ^ (-s - 1)) measurableSet_Ioi hsub hzero]
  have hre1 : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hre2 : (-s - 2).re < -1 := by
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    rw [Complex.sub_re, Complex.neg_re, h2re]; linarith
  have hEq : Set.EqOn (fun x : ℝ => (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) *
      (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Set.Ioi (n : ℝ)) := by
    intro x hx
    have hxn : (n : ℝ) < x := hx
    have hx0 : 0 < x := hnpos.trans hxn
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hle : (n : ℝ) / x ≤ 1 := by rw [div_le_one hx0]; exact hxn.le
    have hw : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) = 1 - (n : ℝ) / x :=
      LeanLab.PNTPort.ZetaZeros.w1_eq hle
    simp only [hw, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast]
    have hcp : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) := by
      rw [← Complex.cpow_neg_one (x : ℂ), ← Complex.cpow_add _ _ hxne]
      congr 1
      ring
    calc (1 - (n : ℂ) * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s - 1)
        = (x : ℂ) ^ (-s - 1) - (n : ℂ) * ((x : ℂ)⁻¹ * (x : ℂ) ^ (-s - 1)) := by ring
      _ = (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2) := by rw [hcp]
  have hA : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hre1 hnpos
  have hB : IntegrableOn (fun x : ℝ => (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Set.Ioi (n : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hre2 hnpos).const_mul _
  have h1 : (∫ x in Set.Ioi (n : ℝ), (x : ℂ) ^ (-s - 1)) = (n : ℂ) ^ (-s) / s := by
    rw [integral_Ioi_cpow_of_lt hre1 hnpos]
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
    have he : (-s - 1) + 1 = -s := by ring
    have hcast : (((n : ℝ) : ℂ)) = (n : ℂ) := by norm_num
    rw [he, hcast]
    field_simp
  have h2 : (∫ x in Set.Ioi (n : ℝ), (x : ℂ) ^ (-s - 2)) =
      (n : ℂ) ^ (-(s + 1)) / (s + 1) := by
    rw [integral_Ioi_cpow_of_lt hre2 hnpos]
    have hs1 : s + 1 ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have he : (-s - 2) + 1 = -(s + 1) := by ring
    have hcast : (((n : ℝ) : ℂ)) = (n : ℂ) := by norm_num
    rw [he, hcast]
    field_simp
  have heq : Set.EqOn (fun x : ℝ => (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) *
      (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Set.Ioi (n : ℝ)) := hEq
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  rw [integral_sub hA hB, integral_const_mul, h1, h2]
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hs1 : s + 1 ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hpow : (n : ℂ) * (n : ℂ) ^ (-(s + 1)) = (n : ℂ) ^ (-s) := by
    have h := Complex.cpow_add (x := (n : ℂ)) (-(s + 1)) 1 hnn
    rw [show -(s + 1) + 1 = -s by ring, Complex.cpow_one] at h
    rw [mul_comm, ← h]
  have hterm : (n : ℂ) * ((n : ℂ) ^ (-(s + 1)) / (s + 1)) = (n : ℂ) ^ (-s) / (s + 1) := by
    rw [← mul_div_assoc, hpow]
  rw [hterm]
  field_simp <;> ring

private lemma zterm_mul_integrableOn_m4w7z {s : ℂ} (hs : 1 < s.re)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    IntegrableOn (fun x : ℝ =>
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)) =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
        (1 / (s - (ρ : ℂ))) := by
  have hρ : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
  have ha : ((ρ : ℂ) - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have heq : Set.EqOn (fun x : ℝ =>
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (x : ℂ) ^ ((ρ : ℂ) - s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    dsimp only
    unfold LeanLab.PNTPort.ExplicitPsi1.zterm
    have hcp : (x : ℂ) ^ (ρ : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ ((ρ : ℂ) - s - 1) := by
      rw [← Complex.cpow_add _ _ hxne, show (ρ : ℂ) + (-s - 1) = (ρ : ℂ) - s - 1 by ring]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ)) *
          (((x : ℂ) ^ (ρ : ℂ)) * ((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹) * (x : ℂ) ^ (-s - 1)
        = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ)) * ((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹ *
            ((x : ℂ) ^ (ρ : ℂ) * (x : ℂ) ^ (-s - 1)) := by ring
      _ = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ)) * ((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹ *
            (x : ℂ) ^ ((ρ : ℂ) - s - 1) := by rw [hcp]
  have hint : IntegrableOn (fun x : ℝ =>
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (x : ℂ) ^ ((ρ : ℂ) - s - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine ⟨hint.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  have he : ((ρ : ℂ) - s - 1) + 1 = -((s - (ρ : ℂ))) := by ring
  have hne : s - (ρ : ℂ) ≠ 0 := by
    intro h0
    have hre : s.re - (ρ : ℂ).re = 0 := by
      have := congr_arg Complex.re h0; simpa using this
    linarith
  have hval : -(((1 : ℝ) : ℂ) ^ (-(s - (ρ : ℂ)))) / (-(s - (ρ : ℂ))) =
      1 / (s - (ρ : ℂ)) := by
    rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, Complex.one_cpow]
    field_simp
  rw [he, hval]

private lemma tterm_mul_integrableOn_m4w7z {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ =>
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)) =
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (1 / (s - (-(2 * ((k : ℂ) + 1))))) := by
  set ρk : ℂ := (-2 : ℂ) * ((k : ℂ) + 1) with hρk
  have hρkre : ρk.re = -2 * ((k : ℝ) + 1) := by
    rw [hρk]; push_cast; simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : (ρk - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.one_re]
    have : (-2 * ((k : ℝ) + 1) : ℝ) ≤ -2 := by nlinarith
    linarith
  have heq : Set.EqOn (fun x : ℝ =>
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => (1 / (ρk * (ρk + 1))) * (x : ℂ) ^ (ρk - s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    dsimp only
    unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
    have hcp : (x : ℂ) ^ ρk * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (ρk - s - 1) := by
      rw [← Complex.cpow_add _ _ hxne, show ρk + (-s - 1) = ρk - s - 1 by ring]
    rw [show (-2 : ℂ) * ((k : ℂ) + 1) = ρk from hρk.symm]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [show ((x : ℂ) ^ ρk) * (ρk * (ρk + 1))⁻¹ * (x : ℂ) ^ (-s - 1)
        = (ρk * (ρk + 1))⁻¹ * ((x : ℂ) ^ ρk * (x : ℂ) ^ (-s - 1)) by ring]
    rw [hcp]
    ring
  have hint : IntegrableOn (fun x : ℝ =>
      (1 / (ρk * (ρk + 1))) * (x : ℂ) ^ (ρk - s - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine ⟨hint.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  have he : (ρk - s - 1) + 1 = -(s - ρk) := by ring
  have hne : s - ρk ≠ 0 := by
    intro h0
    have hre : s.re - ρk.re = 0 := by
      have := congr_arg Complex.re h0; simpa using this
    rw [hρkre] at hre
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk2 : (-2 * ((k : ℝ) + 1) : ℝ) ≤ 0 := by nlinarith
    linarith
  have hval : -(((1 : ℝ) : ℂ) ^ (-(s - ρk))) / (-(s - ρk)) = 1 / (s - ρk) := by
    rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, Complex.one_cpow]
    field_simp
  rw [he, hval]
  rw [show -(2 * ((k : ℂ) + 1)) = ρk by rw [hρk]; ring]

private lemma summable_integral_norm_zterm_m4w7z {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ∫ x in Set.Ioi (1 : ℝ),
        ‖LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)‖) := by
  have hσ1 : (0 : ℝ) < s.re - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun ρ => ?_) ((LeanLab.PNTPort.ExplicitPsi1.summable_hw).mul_left (1 / (s.re - 1)))
  have hint := (zterm_mul_integrableOn_m4w7z hs ρ).1
  have hρ : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
  have hbound : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
        (LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) * x ^ (-s.re) := by
    intro x hx
    have hx1' : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1 : (1 : ℝ) ≤ x := by linarith
    unfold LeanLab.PNTPort.ExplicitPsi1.zterm LeanLab.PNTPort.ExplicitPsi1.hw
    have h1 : ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))‖ =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (x ^ ((ρ : ℂ).re) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
      rw [norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have h2 : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
      have hexp : (-s - 1).re = -s.re - 1 := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hexp]
    rw [norm_mul, h1, h2]
    have hre : (ρ : ℂ).re - s.re - 1 ≤ -s.re := by linarith
    have hpow : x ^ ((ρ : ℂ).re - s.re - 1) ≤ x ^ (-s.re) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 hre
      simpa using h
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
    have hxpow : x ^ ((ρ : ℂ).re) * x ^ (-s.re - 1) = x ^ ((ρ : ℂ).re - s.re - 1) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (x ^ (ρ : ℂ).re / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖)) * x ^ (-s.re - 1)
        = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) *
            (x ^ ((ρ : ℂ).re) * x ^ (-s.re - 1)) := by ring
      _ = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) *
            x ^ ((ρ : ℂ).re - s.re - 1) := by rw [hxpow]
      _ ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) *
            x ^ (-s.re) := by gcongr
      _ = _ := by ring
  have hg : IntegrableOn (fun x : ℝ => x ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hhw0 : 0 ≤ LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) :=
    LeanLab.PNTPort.ExplicitPsi1.hw_nonneg _
  have hgint : IntegrableOn (fun x : ℝ =>
      LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * x ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    hg.const_mul _
  calc (∫ x in Set.Ioi (1 : ℝ),
        ‖LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)‖)
      ≤ ∫ x in Set.Ioi (1 : ℝ), LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * x ^ (-s.re) := by
        refine setIntegral_mono_on hint.norm hgint measurableSet_Ioi (fun x hx => ?_)
        exact hbound x hx
    _ = LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * ∫ x in Set.Ioi (1 : ℝ), x ^ (-s.re) := by
        rw [integral_const_mul]
    _ = LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * (1 / (s.re - 1)) := by
        have hval : - (1 : ℝ) ^ (-s.re + 1) / (-s.re + 1) = 1 / (s.re - 1) := by
          rw [Real.one_rpow]
          have hne : s.re - 1 ≠ 0 := by linarith
          have hne2 : -s.re + 1 ≠ 0 := by linarith
          field_simp <;> ring
        rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num), hval]
    _ = (1 / (s.re - 1)) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by ring

private lemma summable_integral_norm_tterm_m4w7z {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ =>
      ∫ x in Set.Ioi (1 : ℝ),
        ‖LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)‖) := by
  have hσ1 : (0 : ℝ) < s.re + 1 := by linarith
  have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv (p := (2 : ℝ))).mpr (by norm_num)
    have h2 : Summable (fun k : ℕ => (((Nat.succ k : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      h.comp_injective (fun a b hab => Nat.succ_injective hab)
    simpa [Nat.cast_add, Nat.cast_one, Real.rpow_two] using h2
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun k => ?_) (hbase.mul_left (1 / (s.re + 1)))
  have hint := (tterm_mul_integrableOn_m4w7z hs k).1
  set ρk : ℂ := (-2 : ℂ) * ((k : ℂ) + 1) with hρk
  have hρkre : ρk.re = -2 * ((k : ℝ) + 1) := by
    rw [hρk]; norm_num
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hbound : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)‖ ≤
        (1 / ‖ρk * (ρk + 1)‖) * x ^ (-s.re - 2) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1le : (1 : ℝ) ≤ x := by linarith
    unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
    rw [show (-2 : ℂ) * ((k : ℂ) + 1) = ρk from hρk.symm]
    have hnorm1 : ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1)) * (x : ℂ) ^ (-s - 1)‖ =
        (1 / ‖ρk * (ρk + 1)‖) * (x ^ (ρk.re) * x ^ (-s.re - 1)) := by
      have hnormdiv : ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1))‖ =
          x ^ (ρk.re) / ‖ρk * (ρk + 1)‖ := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hnormpow : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hexp : (-s - 1).re = -s.re - 1 := by simp [Complex.sub_re]
        rw [hexp]
      rw [show ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1)) * (x : ℂ) ^ (-s - 1)‖ =
          ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1))‖ * ‖(x : ℂ) ^ (-s - 1)‖ from norm_mul _ _,
        hnormdiv, hnormpow]
      ring
    rw [hnorm1]
    have hρkle : ρk.re ≤ -2 := by rw [hρkre]; nlinarith
    have hexp : ρk.re + (-s.re - 1) ≤ -s.re - 2 := by linarith
    have hxpow : x ^ (ρk.re) * x ^ (-s.re - 1) = x ^ (ρk.re + (-s.re - 1)) := by
      rw [Real.rpow_add hx0]
    rw [hxpow]
    have hle := Real.rpow_le_rpow_of_exponent_le hx1le hexp
    have hnn : 0 ≤ 1 / ‖ρk * (ρk + 1)‖ := by positivity
    exact mul_le_mul_of_nonneg_left hle hnn
  have hg : IntegrableOn (fun x : ℝ => x ^ (-s.re - 2)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hgint : IntegrableOn (fun x : ℝ => (1 / ‖ρk * (ρk + 1)‖) * x ^ (-s.re - 2))
      (Set.Ioi (1 : ℝ)) := hg.const_mul _
  have hbound_int : (∫ x in Set.Ioi (1 : ℝ),
        ‖LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)‖) ≤
      ∫ x in Set.Ioi (1 : ℝ), (1 / ‖ρk * (ρk + 1)‖) * x ^ (-s.re - 2) :=
    setIntegral_mono_on hint.norm hgint measurableSet_Ioi hbound
  have hint2 : (∫ x in Set.Ioi (1 : ℝ), (1 / ‖ρk * (ρk + 1)‖) * x ^ (-s.re - 2)) =
      (1 / ‖ρk * (ρk + 1)‖) * (1 / (s.re + 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
    have h2 : - (1 : ℝ) ^ (-s.re - 2 + 1) / (-s.re - 2 + 1) = 1 / (s.re + 1) := by
      rw [show (-s.re - 2 + 1 : ℝ) = -(s.re + 1) by ring, Real.one_rpow]
      field_simp
    rw [h2]
  rw [hint2] at hbound_int
  have hknorm : (((k : ℝ) + 1) ^ 2) ≤ ‖ρk * (ρk + 1)‖ := by
    have hcast1 : ρk = ((-2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
      rw [hρk]; push_cast; ring
    have hcast2 : ρk + 1 = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
      rw [hρk]; push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have n1 : ‖ρk‖ = 2 * ((k : ℝ) + 1) := by
      rw [hcast1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
      · ring
      · nlinarith
    have n2 : ‖ρk + 1‖ = 2 * (k : ℝ) + 1 := by
      rw [hcast2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
      · ring
      · nlinarith
    rw [norm_mul, n1, n2]
    set a := (k : ℝ) + 1 with ha
    have ha1 : 1 ≤ a := by rw [ha]; linarith
    have hthis : 2 * (k : ℝ) + 1 = 2 * a - 1 := by rw [ha]; ring
    rw [hthis]
    nlinarith [sq_nonneg (a - 1)]
  calc (∫ x in Set.Ioi (1 : ℝ),
        ‖LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)‖)
      ≤ (1 / ‖ρk * (ρk + 1)‖) * (1 / (s.re + 1)) := hbound_int
    _ ≤ ((k : ℝ) + 1) ^ (-(2 : ℝ)) * (1 / (s.re + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hposa : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        have hle : 1 / ‖ρk * (ρk + 1)‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le hposa hknorm
        have hpow : ((k : ℝ) + 1) ^ (-(2 : ℝ)) = 1 / ((k : ℝ) + 1) ^ 2 := by
          rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.rpow_two]
          ring
        rw [hpow]
        exact hle
    _ = (1 / (s.re + 1)) * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by ring

private lemma summable_vonMangoldt_rpow_m4w7z {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
    (by simpa using hσ)).norm
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => ?_) hL
  rw [LSeries.norm_term_eq]
  split_ifs with hn0
  · subst hn0
    have hnot : ¬ IsPrimePow (0 : ℕ) := not_isPrimePow_zero
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot]
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hre : (σ : ℂ).re = σ := by simp
    rw [hre, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma cont_w1_div_m4w7z (n : ℕ) :
    ContinuousOn (fun x : ℝ => (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ))
      (Set.Ioi (1 : ℝ)) := by
  have hdiv : ContinuousOn (fun x : ℝ => (n : ℝ) / x) (Set.Ioi (1 : ℝ)) :=
    continuousOn_const.div continuousOn_id (by
      intro x hx; simp only [Set.mem_Ioi] at hx
      exact (lt_trans zero_lt_one hx).ne')
  have hw : ContinuousOn (fun x : ℝ => LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x))
      (Set.Ioi (1 : ℝ)) :=
    LeanLab.PNTPort.ZetaZeros.w1_continuous.comp_continuousOn hdiv
  exact Complex.continuous_ofReal.comp_continuousOn hw

private lemma cont_cpow_m4w7z (a : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ a) (Set.Ioi (1 : ℝ)) := by
  refine Complex.continuous_ofReal.continuousOn.cpow_const ?_
  intro x hx
  simp only [Set.mem_Ioi] at hx
  exact Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)

private lemma Fn_norm_integral_le_m4w7z (n : ℕ) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ),
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖) ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) / s.re := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hσ1 : (0 : ℝ) < s.re := by linarith
  let H : ℝ → ℝ := fun x => ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖
  have hcontH : ContinuousOn H (Set.Ioi (1 : ℝ)) := by
    refine ContinuousOn.norm ?_
    exact (continuousOn_const.mul (cont_w1_div_m4w7z n)).mul (cont_cpow_m4w7z (-s - 1))
  have hmaj1 : ∀ x ∈ Set.Ioi (1 : ℝ),
      H x ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1le : (1 : ℝ) ≤ x := by linarith
    have hΛ0 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hnposx : (0 : ℝ) < (n : ℝ) / x := div_pos hnpos hx0
    have hw0 : (0 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) := by
      unfold LeanLab.PNTPort.ZetaZeros.w1; positivity
    have hw1 : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) ≤ 1 := by
      unfold LeanLab.PNTPort.ZetaZeros.w1
      apply max_le
      · norm_num
      · have hle : (0 : ℝ) ≤ (n : ℝ) / x := hnposx.le
        linarith
    have hnorm : H x = (ArithmeticFunction.vonMangoldt n : ℝ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x)) * x ^ (-s.re - 1) := by
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΛ0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hwabs : ‖(LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)‖ =
          LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      rw [hwabs]
      have hexp : (-s - 1).re = -s.re - 1 := by simp [Complex.sub_re]
      rw [hexp]
    rw [hnorm]
    have hxpow : x ^ (-s.re - 1) ≤ x ^ (-s.re - 1) := le_rfl
    have hboundw : (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) * x ^ (-s.re - 1) ≤
        (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1) := by
      have hmul : (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) ≤
          (ArithmeticFunction.vonMangoldt n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hw1 hΛ0
      rw [mul_one] at hmul
      exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx0.le _)
    exact hboundw
  have hIntMaj1 : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hImaj : IntegrableOn (fun x : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    hIntMaj1.const_mul _
  have hHint : IntegrableOn H (Set.Ioi (1 : ℝ)) := by
    refine hImaj.mono' (hcontH.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hmaj1 x hx
  have hsub : Set.Ioi (n : ℝ) ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi hn0
  have hzero : ∀ x ∈ Set.Ioi (1 : ℝ) \ Set.Ioi (n : ℝ), H x = 0 := by
    intro x hx
    rw [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioi, not_lt] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hle : (1 : ℝ) ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    have hwz : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) = 0 :=
      LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
    dsimp only [H]
    rw [hwz]
    simp
  have hsplitint : (∫ x in Set.Ioi (1 : ℝ), H x) = ∫ x in Set.Ioi (n : ℝ), H x := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := H)
      measurableSet_Ioi hsub hzero
  have hHint2 : IntegrableOn H (Set.Ioi (n : ℝ)) := hHint.mono_set hsub
  have hgmaj2 : IntegrableOn (fun x : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1)) (Set.Ioi (n : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hnpos).const_mul _
  have hmaj2 : ∀ x ∈ Set.Ioi (n : ℝ),
      H x ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1) := by
    intro x hx
    exact hmaj1 x (hsub hx)
  have hmono := setIntegral_mono_on hHint2 hgmaj2 measurableSet_Ioi hmaj2
  rw [hsplitint]
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hnpos]
  have hval : -(n : ℝ) ^ (-s.re - 1 + 1) / (-s.re - 1 + 1) = (n : ℝ) ^ (-s.re) / s.re := by
    rw [show -s.re - 1 + 1 = -s.re by ring]
    field_simp
  rw [hval] <;> ring

private lemma summable_integral_norm_Fn_m4w7z {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ),
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖) := by
  have hσ1 : (0 : ℝ) < s.re := by linarith
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) ((summable_vonMangoldt_rpow_m4w7z hs).mul_left (1 / s.re))
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hv0 : ArithmeticFunction.vonMangoldt (0 : ℕ) = 0 := by
      have hnot : ¬ IsPrimePow (0 : ℕ) := not_isPrimePow_zero
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot]
    have hzero : (fun x : ℝ => ‖(ArithmeticFunction.vonMangoldt 0 : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 (((0 : ℕ) : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖) =
        fun _ => 0 := by
      funext x
      rw [hv0]
      simp
    rw [hzero, hv0]
    simp
  · have hn : 1 ≤ n := hpos
    have := Fn_norm_integral_le_m4w7z n hn hs
    calc (∫ x in Set.Ioi (1 : ℝ),
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖)
        ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re) / s.re := this
      _ = (1 / s.re) * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-s.re)) := by
          ring

private lemma zall_countable_m4w7z : Countable (LeanLab.PNTPort.ExplicitPsi1.Zall) := by
  have hzeros : riemannZetaZeros.Countable :=
    (HereditarilyLindelofSpace.isLindelof riemannZetaZeros).countable_of_isDiscrete
      isDiscrete_riemannZetaZeros
  have hZ : (LeanLab.PNTPort.ExplicitPsi1.Zall : Set ℂ).Countable :=
    hzeros.mono (fun z hz => hz.1)
  exact Set.countable_coe_iff.mp hZ

private lemma zterm_mul_norm_m4w7z (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) {s : ℂ} {x : ℝ}
    (hx : 0 < x) :
    ‖LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)‖ =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ *
        x ^ ((ρ : ℂ).re - s.re - 1) := by
  unfold LeanLab.PNTPort.ExplicitPsi1.zterm
  have h1 : ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))‖ =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (x ^ ((ρ : ℂ).re) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
    rw [norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h2 : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    have hexp : (-s - 1).re = -s.re - 1 := by simp [Complex.sub_re]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hexp]
  rw [show ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (x : ℂ) ^ (-s - 1)‖ =
        ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
          ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))‖ * ‖(x : ℂ) ^ (-s - 1)‖
        from norm_mul _ _, h1, h2]
  have hxpow : x ^ ((ρ : ℂ).re) * x ^ (-s.re - 1) = x ^ ((ρ : ℂ).re - s.re - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [← hxpow]
  ring

private lemma zsum_mul_m4w7z {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ =>
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) * (x : ℂ) ^ (-s - 1)) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ))) := by
  let F : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ → ℂ := fun ρ x =>
    LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) * (x : ℂ) ^ (-s - 1)
  have hterm := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
    zterm_mul_integrableOn_m4w7z hs ρ
  have hsum : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ∫ x in Set.Ioi (1 : ℝ), ‖F ρ x‖) := by
    simpa [F] using summable_integral_norm_zterm_m4w7z hs
  have hcont_sum : ContinuousOn (fun x : ℝ =>
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, F ρ x) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_tsum (f := F) (u := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
      (fun ρ => ?_) LeanLab.PNTPort.ExplicitPsi1.summable_hw (fun ρ x hx => ?_)
    · have hρ0 : (ρ : ℂ) ≠ 0 := by
        intro h0
        have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
        rw [h0, riemannZeta_zero] at hz
        norm_num at hz
      have hρm1 : (ρ : ℂ) ≠ -1 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.neg_re, Complex.one_re] at hre
        have := ρ.2.2
        linarith
      dsimp only [F]
      unfold LeanLab.PNTPort.ExplicitPsi1.zterm
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (cont_cpow_m4w7z (-s - 1))
      refine (cont_cpow_m4w7z (ρ : ℂ)).div continuousOn_const ?_
      intro x hx
      have hρp1 : (ρ : ℂ) + 1 ≠ 0 := by
        intro h; exact hρm1 (by linear_combination h)
      exact mul_ne_zero hρ0 hρp1
    · have hx' : (1 : ℝ) < x := hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hx1le : (1 : ℝ) ≤ x := by linarith
      have hρ : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
      dsimp only [F]
      rw [zterm_mul_norm_m4w7z ρ hx0]
      have hexp_le : (ρ : ℂ).re - s.re - 1 ≤ 0 := by linarith
      have hpow_le : x ^ ((ρ : ℂ).re - s.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1le hexp_le
      have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by positivity
      calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ *
            x ^ ((ρ : ℂ).re - s.re - 1)
          ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
              ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ * 1 := mul_le_mul_of_nonneg_left hpow_le hm
        _ = _ := by rw [LeanLab.PNTPort.ExplicitPsi1.hw]; ring
  have hInt2 : IntegrableOn (fun x : ℝ =>
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, F ρ x) (Set.Ioi (1 : ℝ)) := by
    have hSsum : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) :=
      LeanLab.PNTPort.ExplicitPsi1.summable_hw
    have hmaj : IntegrableOn (fun x : ℝ => (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) * x ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    refine hmaj.mono' (hcont_sum.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1le : (1 : ℝ) ≤ x := by linarith
    have hpt : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ‖F ρ x‖ ≤ LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * x ^ (-s.re) := by
      intro ρ
      have hρ : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
      dsimp only [F]
      rw [zterm_mul_norm_m4w7z ρ hx0]
      have hexp_le : (ρ : ℂ).re - s.re - 1 ≤ -s.re := by linarith
      have hpow_le : x ^ ((ρ : ℂ).re - s.re - 1) ≤ x ^ (-s.re) :=
        Real.rpow_le_rpow_of_exponent_le hx1le hexp_le
      have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by positivity
      calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ *
            x ^ ((ρ : ℂ).re - s.re - 1)
          ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
              ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ * x ^ (-s.re) :=
            mul_le_mul_of_nonneg_left hpow_le hm
        _ = _ := by rw [LeanLab.PNTPort.ExplicitPsi1.hw]
    have hsum_pt : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        ‖F ρ x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
        (hSsum.mul_right (x ^ (-s.re)))
    have hsum_maj : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * x ^ (-s.re)) :=
      hSsum.mul_right (x ^ (-s.re))
    calc ‖∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, F ρ x‖
        ≤ ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, ‖F ρ x‖ :=
          norm_tsum_le_tsum_norm hsum_pt
      _ ≤ ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) * x ^ (-s.re) :=
          hsum_pt.tsum_le_tsum hpt hsum_maj
      _ = _ := by rw [tsum_mul_right]
  haveI : Countable (LeanLab.PNTPort.ExplicitPsi1.Zall) := zall_countable_m4w7z
  have hlin := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (1 : ℝ))) (F := F)
    (fun ρ => (hterm ρ).1) hsum
  have hEqfun : Set.EqOn (fun x : ℝ => (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, F ρ x) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    exact (tsum_mul_right).symm
  constructor
  · exact hInt2.congr_fun (fun x hx => (hEqfun hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hEqfun, ← hlin]
    exact tsum_congr (fun ρ => (hterm ρ).2)

private lemma tterm_mul_norm_m4w7z (k : ℕ) {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)‖ =
      (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) *
        x ^ ((-(2 * ((k : ℂ) + 1))).re - s.re - 1) := by
  set ρk : ℂ := (-2 : ℂ) * ((k : ℂ) + 1) with hρk
  have hρkre : ρk.re = -2 * ((k : ℝ) + 1) := by
    rw [hρk]; norm_num
  have hρeq : (-(2 * ((k : ℂ) + 1))) = ρk := by rw [hρk]; ring
  rw [hρeq]
  unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
  rw [show (-2 : ℂ) * ((k : ℂ) + 1) = ρk from hρk.symm]
  rw [show (-2 : ℂ) * ((k : ℂ) + 1) + 1 = ρk + 1 by rw [← hρk]]
  have h1 : ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1))‖ =
      x ^ (ρk.re) / ‖ρk * (ρk + 1)‖ := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h2 : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    have hexp : (-s - 1).re = -s.re - 1 := by simp [Complex.sub_re]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hexp]
  rw [show ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1)) * (x : ℂ) ^ (-s - 1)‖ =
      ‖(x : ℂ) ^ ρk / (ρk * (ρk + 1))‖ * ‖(x : ℂ) ^ (-s - 1)‖ from norm_mul _ _, h1, h2]
  have hxpow : x ^ (ρk.re) * x ^ (-s.re - 1) = x ^ (ρk.re - s.re - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [← hxpow]
  field_simp

private lemma summable_inv_triv_m4w7z :
    Summable (fun k : ℕ =>
      (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by
  have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv (p := (2 : ℝ))).mpr (by norm_num)
    have h2 : Summable (fun k : ℕ => (((Nat.succ k : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      h.comp_injective (fun a b hab => Nat.succ_injective hab)
    simpa [Nat.cast_add, Nat.cast_one, Real.rpow_two] using h2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hbase
  set ρk : ℂ := (-2 : ℂ) * ((k : ℂ) + 1) with hρk
  have hcast1 : ρk = ((-2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
    rw [hρk]; push_cast; ring
  have hcast2 : ρk + 1 = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
    rw [hρk]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have n1 : ‖ρk‖ = 2 * ((k : ℝ) + 1) := by
    rw [hcast1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
    · ring
    · nlinarith
  have n2 : ‖ρk + 1‖ = 2 * (k : ℝ) + 1 := by
    rw [hcast2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
    · ring
    · nlinarith
  have hnorm : ‖ρk * (ρk + 1)‖ = 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    rw [norm_mul, n1, n2]
  have hρeq : (-(2 * ((k : ℂ) + 1))) = ρk := by rw [hρk]; ring
  rw [hρeq, hnorm]
  have hpow : ((k : ℝ) + 1) ^ (-(2 : ℝ)) = 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.rpow_two]
    ring
  rw [hpow]
  apply one_div_le_one_div_of_le (by positivity)
  set a := (k : ℝ) + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have hthis : 2 * (k : ℝ) + 1 = 2 * a - 1 := by rw [ha]; ring
  rw [hthis]
  nlinarith [sq_nonneg (a - 1)]

private lemma trivsum_mul_m4w7z {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ =>
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) * (x : ℂ) ^ (-s - 1)) =
      ∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (1 / (s - (-(2 * ((k : ℂ) + 1))))) := by
  let F : ℕ → ℝ → ℂ := fun k x =>
    LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k * (x : ℂ) ^ (-s - 1)
  have hterm := fun k : ℕ => tterm_mul_integrableOn_m4w7z hs k
  have hsum : Summable (fun k : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖F k x‖) := by
    simpa [F] using summable_integral_norm_tterm_m4w7z hs
  have hcont_term : ∀ k : ℕ, ContinuousOn (F k) (Set.Ioi (1 : ℝ)) := by
    intro k
    dsimp only [F]
    unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
    refine ContinuousOn.mul (ContinuousOn.div (cont_cpow_m4w7z _) continuousOn_const ?_)
      (cont_cpow_m4w7z (-s - 1))
    intro x hx
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (-2 : ℂ) * ((k : ℂ) + 1) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
      nlinarith
    have h2 : (-2 : ℂ) * ((k : ℂ) + 1) + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
      nlinarith
    exact mul_ne_zero h1 h2
  have hcont_sum : ContinuousOn (fun x : ℝ =>
      ∑' k : ℕ, F k x) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_tsum (f := F) (u := fun k : ℕ =>
      (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)
      hcont_term summable_inv_triv_m4w7z (fun k x hx => ?_)
    have hx' : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1le : (1 : ℝ) ≤ x := by linarith
    dsimp only [F]
    rw [tterm_mul_norm_m4w7z k hx0]
    have hρk : ((-(2 * ((k : ℂ) + 1))).re) = -2 * ((k : ℝ) + 1) := by norm_num
    have hexp_le : ((-(2 * ((k : ℂ) + 1))).re - s.re - 1) ≤ 0 := by
      rw [hρk]; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hpow_le : x ^ ((-(2 * ((k : ℂ) + 1))).re - s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1le hexp_le
    have hm : (0 : ℝ) ≤ 1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by positivity
    simpa using mul_le_mul_of_nonneg_left hpow_le hm
  have hInt2 : IntegrableOn (fun x : ℝ => ∑' k : ℕ, F k x) (Set.Ioi (1 : ℝ)) := by
    have hSsum := summable_inv_triv_m4w7z
    have hmaj : IntegrableOn (fun x : ℝ => (∑' k : ℕ,
        (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) *
        x ^ (-s.re - 2)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    refine hmaj.mono' (hcont_sum.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1le : (1 : ℝ) ≤ x := by linarith
    have hpt : ∀ k : ℕ, ‖F k x‖ ≤
        (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ * x ^ (-s.re - 2) := by
      intro k
      dsimp only [F]
      rw [tterm_mul_norm_m4w7z k hx0]
      have hρk : ((-(2 * ((k : ℂ) + 1))).re) = -2 * ((k : ℝ) + 1) := by norm_num
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hexp_le : ((-(2 * ((k : ℂ) + 1))).re - s.re - 1) ≤ -s.re - 2 := by
        rw [hρk]; linarith
      have hpow_le : x ^ ((-(2 * ((k : ℂ) + 1))).re - s.re - 1) ≤ x ^ (-s.re - 2) :=
        Real.rpow_le_rpow_of_exponent_le hx1le hexp_le
      have hm : (0 : ℝ) ≤ 1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by positivity
      exact mul_le_mul_of_nonneg_left hpow_le hm
    have hsum_pt : Summable (fun k : ℕ => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
        (hSsum.mul_right (x ^ (-s.re - 2)))
    calc ‖∑' k : ℕ, F k x‖ ≤ ∑' k : ℕ, ‖F k x‖ := norm_tsum_le_tsum_norm hsum_pt
      _ ≤ ∑' k : ℕ,
            (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ *
              x ^ (-s.re - 2) :=
          hsum_pt.tsum_le_tsum hpt (hSsum.mul_right (x ^ (-s.re - 2)))
      _ = (∑' k : ℕ,
            (1 : ℝ) / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) *
            x ^ (-s.re - 2) := by rw [tsum_mul_right]
  have hlin := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (1 : ℝ))) (F := F)
    (fun k => (hterm k).1) hsum
  have hEqfun : Set.EqOn (fun x : ℝ => (∑' k : ℕ,
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => ∑' k : ℕ, F k x) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    exact (tsum_mul_right).symm
  constructor
  · exact hInt2.congr_fun (fun x hx => (hEqfun hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hEqfun, ← hlin]
    exact tsum_congr (fun k => (hterm k).2)

private lemma Fn_integrableOn_m4w7z (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  have hσ : (0 : ℝ) < s.re := by linarith
  have hcont : ContinuousOn (fun x : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) :=
    (continuousOn_const.mul (cont_w1_div_m4w7z n)).mul (cont_cpow_m4w7z (-s - 1))
  have hmaj : IntegrableOn (fun x : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hΛ0 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hw0 : (0 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) := by
    unfold LeanLab.PNTPort.ZetaZeros.w1; positivity
  have hw1 : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) ≤ 1 := by
    unfold LeanLab.PNTPort.ZetaZeros.w1
    apply max_le
    · norm_num
    · have hnn : (0 : ℝ) ≤ (n : ℝ) / x := div_nonneg (Nat.cast_nonneg n) hx0.le
      linarith
  have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)‖ =
      (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) * x ^ (-s.re - 1) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hexp : (-s - 1).re = -s.re - 1 := by simp [Complex.sub_re]
    rw [hexp]
  rw [hnorm]
  have hmul : (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hw1 hΛ0
  rw [mul_one] at hmul
  exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx0.le _)

private lemma integral_cpow_Ioi_one_m4w7z {a : ℂ} (ha : a.re < -1) :
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ a) = -(a + 1)⁻¹ := by
  rw [integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  rw [h1, Complex.one_cpow, div_eq_mul_inv]
  ring

private lemma tsum_vonMangoldt_cpow_neg_m4w7z {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) =
      - deriv riemannZeta s / riemannZeta s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  unfold LSeries
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hnot : ¬ IsPrimePow (0 : ℕ) := not_isPrimePow_zero
    have hv0 : ArithmeticFunction.vonMangoldt (0 : ℕ) = 0 := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot]
    rw [hv0]
    simp [LSeries.term]
  · have hterm := LSeries.term_of_ne_zero (show n ≠ 0 from Nat.pos_iff_ne_zero.mp hpos)
    rw [hterm, Complex.cpow_neg, div_eq_mul_inv]

private lemma integral_Fn_m4w7z (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-s) / (s * (s + 1))) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hnot : ¬ IsPrimePow (0 : ℕ) := not_isPrimePow_zero
    have hv0 : ArithmeticFunction.vonMangoldt (0 : ℕ) = 0 := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot]
    have hzero : (fun x : ℝ => (ArithmeticFunction.vonMangoldt 0 : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 (((0 : ℕ) : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)) =
        fun _ => 0 := by
      funext x; rw [hv0]; simp
    rw [hzero, hv0]
    simp
  · have hn : 1 ≤ n := hpos
    have hfun : (fun x : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)) =
        fun x : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
      funext x; ring
    rw [hfun, integral_const_mul, integral_w1_cpow_Ioi_m4w7z n hn hs]

private lemma integral_x_neg_s_m4w7z {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s)) = 1 / (s - 1) := by
  rw [integral_cpow_Ioi_one_m4w7z (a := -s) (by simp [Complex.neg_re]; linarith),
    show -s + 1 = -(s - 1) by ring, inv_neg, neg_neg, one_div]

private lemma integral_x_neg_s_sub_one_m4w7z {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1)) = 1 / s := by
  rw [integral_cpow_Ioi_one_m4w7z (a := -s - 1) (by simp [Complex.sub_re]; linarith),
    show -s - 1 + 1 = -s by ring, inv_neg, neg_neg, one_div]

private lemma integral_x_neg_s_sub_two_m4w7z {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 2)) = 1 / (s + 1) := by
  rw [integral_cpow_Ioi_one_m4w7z (a := -s - 2) (by
    have h2 : ((2 : ℂ)).re = 2 := by norm_num
    simp only [Complex.sub_re, Complex.neg_re]; rw [h2]; linarith),
    show -s - 2 + 1 = -(s + 1) by ring, inv_neg, neg_neg, one_div]

private lemma Efun_m4w7z {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ =>
      (((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1))) (Set.Ioi (1 : ℝ)) ∧
    (∫ x in Set.Ioi (1 : ℝ),
      (((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1))) =
      (1 / 2 : ℂ) * (1 / (s - 1)) - (deriv riemannZeta 0 / riemannZeta 0) * (1 / s) +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (1 / (s + 1)) := by
  let g1 : ℝ → ℂ := fun x => (1 / 2 : ℂ) * (x : ℂ) ^ (-s)
  let g2 : ℝ → ℂ := fun x => (deriv riemannZeta 0 / riemannZeta 0) * (x : ℂ) ^ (-s - 1)
  let g3 : ℝ → ℂ := fun x => (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-s - 2)
  have hre1 : (-s : ℂ).re < -1 := by simp [Complex.neg_re]; linarith
  have hre2 : (-s - 1 : ℂ).re < -1 := by simp [Complex.sub_re]; linarith
  have hre3 : (-s - 2 : ℂ).re < -1 := by
    have h2 : ((2 : ℂ)).re = 2 := by norm_num
    simp only [Complex.sub_re, Complex.neg_re]; rw [h2]; linarith
  have hg1 : IntegrableOn g1 (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hre1 (by norm_num)).const_mul _
  have hg2 : IntegrableOn g2 (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hre2 (by norm_num)).const_mul _
  have hg3 : IntegrableOn g3 (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hre3 (by norm_num)).const_mul _
  have hEq : Set.EqOn (fun x : ℝ =>
      (((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1))) (fun x : ℝ => g1 x - g2 x + g3 x) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx' : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hpow1 : (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
      calc (x : ℂ) * (x : ℂ) ^ (-s - 1)
          = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) := by rw [Complex.cpow_one]
        _ = (x : ℂ) ^ (1 + (-s - 1)) := by
            rw [Complex.cpow_add (x := (x : ℂ)) (1 : ℂ) (-s - 1) hxne]
        _ = (x : ℂ) ^ (-s) := by congr 1; ring
    have hpow3 : (x : ℂ) ^ (-1 : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) := by
      rw [← Complex.cpow_add _ _ hxne]
      congr 1; ring
    dsimp only [g1, g2, g3]
    calc (((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1))
        = ((x : ℂ) * (x : ℂ) ^ (-s - 1)) / 2 -
            (deriv riemannZeta 0 / riemannZeta 0) * (x : ℂ) ^ (-s - 1) +
            (deriv riemannZeta (-1) / riemannZeta (-1)) *
              ((x : ℂ) ^ (-1 : ℂ) * (x : ℂ) ^ (-s - 1)) := by ring
      _ = (1 / 2 : ℂ) * (x : ℂ) ^ (-s) -
            (deriv riemannZeta 0 / riemannZeta 0) * (x : ℂ) ^ (-s - 1) +
            (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-s - 2) := by
          rw [hpow1, hpow3]
          ring_nf
  have hIntE : IntegrableOn (fun x : ℝ => g1 x - g2 x + g3 x) (Set.Ioi (1 : ℝ)) :=
    (hg1.sub hg2).add hg3
  constructor
  · exact hIntE.congr_fun (fun x hx => (hEq hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    have hsplitint : (∫ x in Set.Ioi (1 : ℝ), g1 x - g2 x + g3 x) =
        (∫ x in Set.Ioi (1 : ℝ), g1 x) - (∫ x in Set.Ioi (1 : ℝ), g2 x) +
          (∫ x in Set.Ioi (1 : ℝ), g3 x) := by
      have hA : (∫ x in Set.Ioi (1 : ℝ), g1 x - g2 x + g3 x) =
          (∫ x in Set.Ioi (1 : ℝ), (g1 x - g2 x)) + ∫ x in Set.Ioi (1 : ℝ), g3 x :=
        integral_add (hg1.sub hg2) hg3
      have hB : (∫ x in Set.Ioi (1 : ℝ), g1 x - g2 x) =
          (∫ x in Set.Ioi (1 : ℝ), g1 x) - ∫ x in Set.Ioi (1 : ℝ), g2 x :=
        integral_sub hg1 hg2
      rw [hA, hB]
    rw [hsplitint]
    have hi1 : (∫ x in Set.Ioi (1 : ℝ), g1 x) = (1 / 2 : ℂ) * (1 / (s - 1)) := by
      dsimp only [g1]
      rw [integral_const_mul, integral_x_neg_s_m4w7z hs]
    have hi2 : (∫ x in Set.Ioi (1 : ℝ), g2 x) =
        (deriv riemannZeta 0 / riemannZeta 0) * (1 / s) := by
      dsimp only [g2]
      rw [integral_const_mul, integral_x_neg_s_sub_one_m4w7z hs]
    have hi3 : (∫ x in Set.Ioi (1 : ℝ), g3 x) =
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (1 / (s + 1)) := by
      dsimp only [g3]
      rw [integral_const_mul, integral_x_neg_s_sub_two_m4w7z hs]
    rw [hi1, hi2, hi3]

private lemma integrated_identity_m4w7z {s : ℂ} (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s / (s * (s + 1)) =
      1 / (2 * (s - 1)) - (Real.log (2 * Real.pi) : ℂ) / s +
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1)
      - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ))))
      - (∑' k : ℕ,
          (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (1 / (s - (-(2 * ((k : ℂ) + 1)))))) := by
  have hσ : (1 : ℝ) < s.re := hs
  let F : ℕ → ℝ → ℂ := fun n x =>
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) * (x : ℂ) ^ (-s - 1)
  let Zfun : ℝ → ℂ := fun x =>
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) * (x : ℂ) ^ (-s - 1)
  let Tfun : ℝ → ℂ := fun x =>
    (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) * (x : ℂ) ^ (-s - 1)
  let Efun : ℝ → ℂ := fun x =>
    (((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
      (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
      (x : ℂ) ^ (-s - 1))
  have hZ := zsum_mul_m4w7z hs
  have hT := trivsum_mul_m4w7z hs
  have hE := Efun_m4w7z hs
  have hZn : IntegrableOn Zfun (Set.Ioi (1 : ℝ)) := hZ.1
  have hTn : IntegrableOn Tfun (Set.Ioi (1 : ℝ)) := hT.1
  have hEn : IntegrableOn Efun (Set.Ioi (1 : ℝ)) := hE.1
  have hZint : (∫ x in Set.Ioi (1 : ℝ), Zfun x) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ))) := hZ.2
  have hTint : (∫ x in Set.Ioi (1 : ℝ), Tfun x) =
      ∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (1 / (s - (-(2 * ((k : ℂ) + 1))))) := hT.2
  have hEint : (∫ x in Set.Ioi (1 : ℝ), Efun x) =
      (1 / 2 : ℂ) * (1 / (s - 1)) - (deriv riemannZeta 0 / riemannZeta 0) * (1 / s) +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (1 / (s + 1)) := hE.2
  -- LHS
  have hFint : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (1 : ℝ)) :=
    fun n => Fn_integrableOn_m4w7z n hs
  have hFsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖F n x‖) := by
    simpa [F] using summable_integral_norm_Fn_m4w7z hs
  have hlin := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (1 : ℝ))) (F := F) hFint hFsum
  have hEqL : Set.EqOn (fun x : ℝ =>
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => ∑' n : ℕ, F n x) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    exact (tsum_mul_right).symm
  have hLcalc : (∫ x in Set.Ioi (1 : ℝ),
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) * (x : ℂ) ^ (-s - 1)) =
      - deriv riemannZeta s / riemannZeta s / (s * (s + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEqL, ← hlin]
    have hstep : ∀ n : ℕ, (∫ x in Set.Ioi (1 : ℝ), F n x) =
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) *
          (1 / (s * (s + 1))) := by
      intro n
      have h1 := integral_Fn_m4w7z n hs
      have h2 : (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((n : ℂ) ^ (-s) / (s * (s + 1))) =
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) *
            (1 / (s * (s + 1))) := by ring
      rw [h1, h2]
    simp_rw [hstep]
    rw [tsum_mul_right, tsum_vonMangoldt_cpow_neg_m4w7z hs]
    rw [div_eq_mul_inv]
    ring
  -- RHS
  have hEqR : Set.EqOn (fun x : ℝ =>
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => Efun x - Zfun x - Tfun x) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx' : (1 : ℝ) < x := hx
    have hform := LeanLab.PNTPort.ExplicitPsi1.Trivial.explicit_formula_psi1_trivial hx'
    dsimp only [Efun, Zfun, Tfun]
    rw [hform]
    ring
  have hRcalc : (∫ x in Set.Ioi (1 : ℝ),
      (Efun x - Zfun x - Tfun x)) =
      (1 / 2 : ℂ) * (1 / (s - 1)) - (deriv riemannZeta 0 / riemannZeta 0) * (1 / s) +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (1 / (s + 1)) -
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ)))) -
        (∑' k : ℕ,
          (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (1 / (s - (-(2 * ((k : ℂ) + 1)))))) := by
    have hsub1 : IntegrableOn (fun x : ℝ => Efun x - Zfun x) (Set.Ioi (1 : ℝ)) :=
      hEn.sub hZn
    rw [integral_sub hsub1 hTn, integral_sub hEn hZn, hEint, hZint, hTint]
  have hmain : (∫ x in Set.Ioi (1 : ℝ),
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in Set.Ioi (1 : ℝ), (Efun x - Zfun x - Tfun x)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEqR]
  rw [← hLcalc, hmain, hRcalc]
  rw [deriv_zeta_zero_eq_log2pi_m4w7z]
  field_simp

private lemma ball_re_gt_m4w7z {z0 z : ℂ} (hz0 : z0.re = 1)
    (hz : z ∈ Metric.ball z0 (1 / 4)) : (3 / 4 : ℝ) < z.re := by
  have hdist : dist z z0 < 1 / 4 := by simpa [Metric.mem_ball] using hz
  rw [dist_eq_norm] at hdist
  have h1 := Complex.abs_re_le_norm (z - z0)
  have h2 : |(z - z0).re| < 1 / 4 := lt_of_le_of_lt h1 hdist
  have h3 := (abs_lt.mp h2).1
  have hre : (z - z0).re = z.re - 1 := by simp [Complex.sub_re, hz0]
  linarith

private lemma zall_re_half_m4w7z (hRH : RiemannHypothesis)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) : (ρ : ℂ).re = 1 / 2 := by
  refine hRH (ρ : ℂ) ρ.2.1 ?_ ?_
  · rintro ⟨n, hn⟩
    have hre : (ρ : ℂ).re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.ofReal_im, Complex.one_im, mul_zero, sub_zero]
      norm_num
    have hZ := ρ.2.2
    rw [hre] at hZ
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h1
    have hz : riemannZeta 1 = 0 := by rw [← h1]; exact ρ.2.1
    exact riemannZeta_one_ne_zero hz

private lemma zsum_diff_ball_m4w7z (hRH : RiemannHypothesis) {z0 : ℂ} (hz0 : z0.re = 1) :
    DifferentiableOn ℂ (fun z : ℂ =>
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (z - (ρ : ℂ))))
      (Metric.ball z0 (1 / 4)) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) (z : ℂ) =>
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (z - (ρ : ℂ))))
    (u := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      4 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
    (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left 4) ?_ Metric.isOpen_ball ?_
  · intro ρ
    have hne : ∀ z ∈ Metric.ball z0 (1 / 4), z - (ρ : ℂ) ≠ 0 := by
      intro z hz hzero
      have hzre : (3 / 4 : ℝ) < z.re := ball_re_gt_m4w7z hz0 hz
      have hρre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
      have := congrArg Complex.re hzero
      simp only [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hsub : DifferentiableOn ℂ (fun z : ℂ => z - (ρ : ℂ))
        (Metric.ball z0 (1 / 4)) := differentiableOn_id.sub_const _
    rw [show (fun z : ℂ => ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (z - (ρ : ℂ)))) =
      fun z : ℂ => ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (z - (ρ : ℂ))⁻¹ by
        funext z; rw [one_div]]
    exact (hsub.inv hne).const_mul _
  · intro ρ z hz
    have hzre : (3 / 4 : ℝ) < z.re := ball_re_gt_m4w7z hz0 hz
    have hρre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hnormge : (1 / 4 : ℝ) ≤ ‖z - (ρ : ℂ)‖ := by
      have h1 := Complex.abs_re_le_norm (z - (ρ : ℂ))
      have hre : (z - (ρ : ℂ)).re = z.re - 1 / 2 := by
        simp only [Complex.sub_re, hρre]
      rw [hre, abs_of_pos (by linarith)] at h1
      linarith
    have hne : z - (ρ : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hnormge; norm_num at hnormge
    have h1 : ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))‖ =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
      rw [norm_div, Complex.norm_natCast]
    have h2 : ‖1 / (z - (ρ : ℂ))‖ = (‖z - (ρ : ℂ)‖)⁻¹ := by
      rw [norm_div, norm_one, one_div]
    have h3 : ‖z - (ρ : ℂ)‖⁻¹ ≤ 4 := by
      have hpos : 0 < ‖z - (ρ : ℂ)‖ := norm_pos_iff.mpr hne
      rw [inv_le_comm₀ hpos (by norm_num : (0:ℝ) < 4)]
      norm_num
      linarith
    rw [norm_mul, h1, h2]
    have hnn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by positivity
    have := mul_le_mul_of_nonneg_left h3 hnn
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ * ‖z - (ρ : ℂ)‖⁻¹
        ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ * 4 := this
      _ = 4 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
          rw [LeanLab.PNTPort.ExplicitPsi1.hw]; ring

private lemma trivsum_diff_ball_m4w7z {z0 : ℂ} (hz0 : z0.re = 1) :
    DifferentiableOn ℂ (fun z : ℂ =>
      ∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (1 / (z - (-(2 * ((k : ℂ) + 1))))))
      (Metric.ball z0 (1 / 4)) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (k : ℕ) (z : ℂ) =>
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (1 / (z - (-(2 * ((k : ℂ) + 1))))))
    (u := fun k : ℕ =>
      1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)
    summable_inv_triv_m4w7z ?_ Metric.isOpen_ball ?_
  · intro k
    have hne : ∀ z ∈ Metric.ball z0 (1 / 4), z - (-(2 * ((k : ℂ) + 1))) ≠ 0 := by
      intro z hz hzero
      have hzre : (3 / 4 : ℝ) < z.re := ball_re_gt_m4w7z hz0 hz
      have hkre : (-(2 * ((k : ℂ) + 1))).re = -2 * ((k : ℝ) + 1) := by norm_num
      have := congrArg Complex.re hzero
      simp only [Complex.sub_re, Complex.zero_re] at this
      rw [hkre] at this
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hsub : DifferentiableOn ℂ (fun z : ℂ => z - (-(2 * ((k : ℂ) + 1))))
        (Metric.ball z0 (1 / 4)) := differentiableOn_id.sub_const _
    rw [show (fun z : ℂ =>
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (1 / (z - (-(2 * ((k : ℂ) + 1)))))) =
      fun z : ℂ =>
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (z - (-(2 * ((k : ℂ) + 1))))⁻¹ by
        funext z; simp only [one_div]]
    exact (hsub.inv hne).const_mul _
  · intro k z hz
    have hzre : (3 / 4 : ℝ) < z.re := ball_re_gt_m4w7z hz0 hz
    have hkre : (-(2 * ((k : ℂ) + 1))).re = -2 * ((k : ℝ) + 1) := by norm_num
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnormge : (1 : ℝ) ≤ ‖z - (-(2 * ((k : ℂ) + 1)))‖ := by
      have h1 := Complex.abs_re_le_norm (z - (-(2 * ((k : ℂ) + 1))))
      have hre : (z - (-(2 * ((k : ℂ) + 1)))).re = z.re + 2 * ((k : ℝ) + 1) := by
        simp only [Complex.sub_re, hkre]; ring
      rw [hre, abs_of_pos (by nlinarith)] at h1
      linarith
    have hne : z - (-(2 * ((k : ℂ) + 1))) ≠ 0 := by
      intro h; rw [h, norm_zero] at hnormge; norm_num at hnormge
    have h1 : ‖1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))‖ =
        1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by
      rw [norm_div, norm_one]
    have h2 : ‖1 / (z - (-(2 * ((k : ℂ) + 1))))‖ = (‖z - (-(2 * ((k : ℂ) + 1)))‖)⁻¹ := by
      rw [norm_div, norm_one, one_div]
    have h3 : (‖z - (-(2 * ((k : ℂ) + 1)))‖)⁻¹ ≤ 1 := by
      have hpos : 0 < ‖z - (-(2 * ((k : ℂ) + 1)))‖ := norm_pos_iff.mpr hne
      rw [inv_le_one₀ hpos]
      exact hnormge
    rw [norm_mul, h1, h2]
    have hnn : (0 : ℝ) ≤ 1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by
      positivity
    calc (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) *
          (‖z - (-(2 * ((k : ℂ) + 1)))‖)⁻¹
        ≤ (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) * 1 :=
          mul_le_mul_of_nonneg_left h3 hnn
      _ = _ := by rw [mul_one]

private lemma integrated_identity_re_one_m4w7z (hRH : RiemannHypothesis)
    (t : ℝ) (ht : 1 ≤ t) :
    - deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) /
        ((1 + t * Complex.I) * ((1 + t * Complex.I) + 1)) =
      1 / (2 * ((1 + t * Complex.I) - 1)) -
        (Real.log (2 * Real.pi) : ℂ) / (1 + t * Complex.I) +
        (deriv riemannZeta (-1) / riemannZeta (-1)) / ((1 + t * Complex.I) + 1)
      - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / ((1 + t * Complex.I) - (ρ : ℂ))))
      - (∑' k : ℕ,
          (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (1 / ((1 + t * Complex.I) - (-(2 * ((k : ℂ) + 1)))))) := by
  set z0 : ℂ := 1 + (t : ℂ) * Complex.I with hz0def
  have hz0re : z0.re = 1 := by simp [z0]
  let Zs : ℂ → ℂ := fun z => ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (z - (ρ : ℂ)))
  let Ts : ℂ → ℂ := fun z => ∑' k : ℕ,
    (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
      (1 / (z - (-(2 * ((k : ℂ) + 1)))))
  let L : ℂ → ℂ := fun z =>
    - deriv riemannZeta z / riemannZeta z / (z * (z + 1)) - 1 / (2 * (z - 1)) +
      (Real.log (2 * Real.pi) : ℂ) / z -
      (deriv riemannZeta (-1) / riemannZeta (-1)) / (z + 1) + Zs z + Ts z
  let B : Set ℂ := Metric.ball z0 (1 / 4)
  have hZdiff : DifferentiableOn ℂ Zs B :=
    zsum_diff_ball_m4w7z hRH hz0re
  have hTdiff : DifferentiableOn ℂ Ts B := trivsum_diff_ball_m4w7z hz0re
  have hL_an : AnalyticOnNhd ℂ L B := by
    intro z hz
    have hzre : (3 / 4 : ℝ) < z.re := ball_re_gt_m4w7z hz0re hz
    have hz1 : z ≠ 1 := by
      intro h
      have hdist : dist z z0 < 1 / 4 := by
        have hzB : z ∈ Metric.ball z0 (1 / 4) := hz
        simpa [Metric.mem_ball] using hzB
      rw [h, dist_eq_norm] at hdist
      have hnorm : ‖(1 : ℂ) - z0‖ = t := by
        rw [hz0def]
        have he : (1 : ℂ) - (1 + (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by ring
        rw [he, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      rw [hnorm] at hdist
      linarith
    have hz0ne : z ≠ 0 := by
      intro h
      have hre : z.re = 0 := by rw [h]; norm_num
      linarith
    have hzp1 : z + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hζ : riemannZeta z ≠ 0 := by
      intro hζ0
      have hntriv : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre : z.re = -2 * ((n : ℝ) + 1) := by
          rw [hn]
          simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
            Complex.ofReal_im, Complex.one_im, mul_zero, sub_zero]
          norm_num
        have hnk : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hhalf := hRH z hζ0 hntriv hz1
      linarith
    have hlog : AnalyticAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) z :=
      LeanLab.PNTPort.ExplicitPsi1.analyticAt_logDeriv hz1 hζ
    have hden : AnalyticAt ℂ (fun w : ℂ => w * (w + 1)) z :=
      analyticAt_id.mul (analyticAt_id.add analyticAt_const)
    have h1 : AnalyticAt ℂ (fun w => - deriv riemannZeta w / riemannZeta w / (w * (w + 1))) z := by
      have hneg_pi : AnalyticAt ℂ (-fun w => deriv riemannZeta w / riemannZeta w) z := hlog.neg
      have hfun1 : (-fun w => deriv riemannZeta w / riemannZeta w) =
          fun w => -(deriv riemannZeta w / riemannZeta w) := by
        funext w; rw [Pi.neg_apply]
      rw [hfun1] at hneg_pi
      have hfun2 : (fun w => -(deriv riemannZeta w / riemannZeta w)) =
          fun w => - deriv riemannZeta w / riemannZeta w := by
        funext w; rw [neg_div]
      rw [hfun2] at hneg_pi
      have hdiv := hneg_pi.div hden (mul_ne_zero hz0ne hzp1)
      have hfun3 : ((fun w => - deriv riemannZeta w / riemannZeta w) /
          (fun w : ℂ => w * (w + 1))) =
          fun w => - deriv riemannZeta w / riemannZeta w / (w * (w + 1)) := by
        funext w; rw [Pi.div_apply]
      rw [hfun3] at hdiv
      exact hdiv
    have h2 : AnalyticAt ℂ (fun w : ℂ => 1 / (2 * (w - 1))) z := by
      have hc1 : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
      have hc2 : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) z := analyticAt_const
      have hsub : AnalyticAt ℂ (fun w : ℂ => w - 1) z :=
        analyticAt_id.sub analyticAt_const
      have hden2 : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1)) z := hc2.mul hsub
      have h := hc1.div hden2 (by
        have : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        exact mul_ne_zero two_ne_zero this)
      have hfun : ((fun _ : ℂ => (1 : ℂ)) /
          (fun w : ℂ => 2 * (w - 1))) = fun w : ℂ => 1 / (2 * (w - 1)) := by
        funext w; rw [Pi.div_apply]
      rwa [hfun] at h
    have h3 : AnalyticAt ℂ (fun w : ℂ => (Real.log (2 * Real.pi) : ℂ) / w) z := by
      have hc : AnalyticAt ℂ (fun _ : ℂ => (Real.log (2 * Real.pi) : ℂ)) z :=
        analyticAt_const
      have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
      have h := hc.div hid hz0ne
      have hfun : ((fun _ : ℂ => (Real.log (2 * Real.pi) : ℂ)) / (fun w : ℂ => w)) =
          fun w : ℂ => (Real.log (2 * Real.pi) : ℂ) / w := by
        funext w; rw [Pi.div_apply]
      rwa [hfun] at h
    have h4 : AnalyticAt ℂ (fun w : ℂ =>
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (w + 1)) z := by
      have hc : AnalyticAt ℂ
          (fun _ : ℂ => (deriv riemannZeta (-1) / riemannZeta (-1))) z :=
        analyticAt_const
      have hadd : AnalyticAt ℂ (fun w : ℂ => w + 1) z :=
        analyticAt_id.add analyticAt_const
      have h := hc.div hadd hzp1
      have hfun : ((fun _ : ℂ => (deriv riemannZeta (-1) / riemannZeta (-1))) /
          (fun w : ℂ => w + 1)) =
          fun w : ℂ => (deriv riemannZeta (-1) / riemannZeta (-1)) / (w + 1) := by
        funext w; rw [Pi.div_apply]
      rwa [hfun] at h
    have hZan : AnalyticAt ℂ Zs z := hZdiff.analyticOnNhd Metric.isOpen_ball z hz
    have hTan : AnalyticAt ℂ Ts z := hTdiff.analyticOnNhd Metric.isOpen_ball z hz
    dsimp only [L]
    exact ((((h1.sub h2).add h3).sub h4).add hZan).add hTan
  set z1 : ℂ := z0 + (1 / 8 : ℂ) with hz1def
  have hz1mem : z1 ∈ B := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z1 - z0 = (1 / 8 : ℂ) := by rw [hz1def]; ring
    rw [hdiff]
    norm_num
  have hz1re : (1 : ℝ) < z1.re := by
    have : z1 = (9 / 8 : ℝ) + (t : ℂ) * Complex.I := by
      rw [hz1def, hz0def]; push_cast; ring
    rw [this]; simp; norm_num
  have hevent : L =ᶠ[nhds z1] 0 := by
    have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz1re] with z hz
    have h := integrated_identity_m4w7z hz
    simp only [Pi.zero_apply]
    dsimp only [L, Zs, Ts]
    rw [h]
    ring_nf
  have hzero : Set.EqOn L 0 B :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hL_an
      Metric.isPreconnected_ball hz1mem hevent
  have hz0mem : z0 ∈ B := Metric.mem_ball_self (by norm_num)
  have hL0 : L z0 = 0 := hzero hz0mem
  dsimp only [L, Zs, Ts] at hL0
  rw [hz0def] at hL0
  linear_combination hL0

private lemma zall_one_sub_mem_m4w7z (hRH : RiemannHypothesis)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    (1 - (ρ : ℂ)) ∈ LeanLab.PNTPort.ExplicitPsi1.Zall := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  have h0 : 0 < (ρ : ℂ).re := by linarith
  have h1 : (ρ : ℂ).re < 1 := by linarith
  refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero h0 h1 ρ.2.1, ?_⟩
  simp only [Complex.sub_re, Complex.one_re, hre]
  norm_num

private lemma zall_one_sub_ord_m4w7z (hRH : RiemannHypothesis)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    analyticOrderNatAt riemannZeta (1 - (ρ : ℂ)) =
      analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  exact LeanLab.PNTPort.ZetaZeros.ord_one_sub (by linarith) (by linarith)

private lemma zall_symavg_tsum_eq_m4w7z (hRH : RiemannHypothesis)
    {f : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ} (hf : Summable f) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, f ρ) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (f ρ + f ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩) / 2 := by
  let e : LeanLab.PNTPort.ExplicitPsi1.Zall ≃ LeanLab.PNTPort.ExplicitPsi1.Zall :=
    { toFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
      invFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
      left_inv := by
        intro ρ
        apply Subtype.ext
        change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ)
        ring
      right_inv := by
        intro ρ
        apply Subtype.ext
        change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ)
        ring }
  change (∑' ρ, f ρ) =
    ∑' ρ, (f ρ + f (e ρ)) / 2
  have hcomp : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall => f (e ρ)) := by
    simpa [Function.comp_def] using (e.summable_iff.mpr hf)
  have hsum : (∑' ρ, (f ρ + f (e ρ)) / 2) =
      (1 / 2 : ℂ) * ((∑' ρ, f ρ) + ∑' ρ, f (e ρ)) := by
    rw [← hf.tsum_add hcomp, ← tsum_mul_left]
    apply tsum_congr
    intro ρ
    ring
  have heq : (∑' ρ, f (e ρ)) = ∑' ρ, f ρ := e.tsum_eq f
  rw [hsum, heq]
  ring

private lemma zall_norm_le_abs_im_add_two_m4w7z
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    ‖(ρ : ℂ)‖ ≤ |(ρ : ℂ).im| + 2 := by
  have hsq : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply]
    ring
  have hrelo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
  have hrehi : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
  have hre2 : (ρ : ℂ).re ^ 2 ≤ 1 := by nlinarith
  have hle : ‖(ρ : ℂ)‖ ^ 2 ≤ (|(ρ : ℂ).im| + 2) ^ 2 := by
    rw [hsq]
    have himsq : (ρ : ℂ).im ^ 2 = |(ρ : ℂ).im| ^ 2 := by rw [sq_abs]
    have him0 : (0 : ℝ) ≤ |(ρ : ℂ).im| := abs_nonneg _
    nlinarith [sq_nonneg (|(ρ : ℂ).im|)]
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma zall_add_one_norm_le_abs_im_add_two_m4w7z
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    ‖(ρ : ℂ) + 1‖ ≤ |(ρ : ℂ).im| + 2 := by
  have hsq : ‖(ρ : ℂ) + 1‖ ^ 2 = ((ρ : ℂ) + 1).re ^ 2 + ((ρ : ℂ) + 1).im ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply]
    ring
  have hrelo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
  have hrehi : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
  have hre : ((ρ : ℂ) + 1).re = (ρ : ℂ).re + 1 := by simp
  have him : ((ρ : ℂ) + 1).im = (ρ : ℂ).im := by simp
  have hre2 : ((ρ : ℂ) + 1).re ^ 2 ≤ 4 := by
    rw [hre]
    nlinarith
  have hle : ‖(ρ : ℂ) + 1‖ ^ 2 ≤ (|(ρ : ℂ).im| + 2) ^ 2 := by
    rw [hsq, him]
    have himsq : (ρ : ℂ).im ^ 2 = |(ρ : ℂ).im| ^ 2 := by rw [sq_abs]
    have him0 : (0 : ℝ) ≤ |(ρ : ℂ).im| := abs_nonneg _
    nlinarith [sq_nonneg (|(ρ : ℂ).im|)]
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma zall_norm_mul_le_abs_im_add_two_m4w7z
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤ (|(ρ : ℂ).im| + 2) ^ 2 := by
  rw [norm_mul]
  calc ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖
      ≤ (|(ρ : ℂ).im| + 2) * (|(ρ : ℂ).im| + 2) :=
        mul_le_mul (zall_norm_le_abs_im_add_two_m4w7z ρ)
          (zall_add_one_norm_le_abs_im_add_two_m4w7z ρ) (norm_nonneg _) (by positivity)
    _ = (|(ρ : ℂ).im| + 2) ^ 2 := by ring

private lemma zeroKernel_summable_m4w7z (hRH : RiemannHypothesis) (a t : ℝ) (ha : 0 < a) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (a + (t - (ρ : ℂ).im) ^ 2)) := by
  set M : ℝ := |t| + 2 with hM
  set C : ℝ := 2 * M ^ 2 / a + 2 with hC
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpoint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (a + (t - (ρ : ℂ).im) ^ 2) ≤
        C * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
    intro ρ
    set γ : ℝ := (ρ : ℂ).im with hγ
    set d : ℝ := t - γ with hd
    have hγle : |γ| + 2 ≤ M + |d| := by
      have h1 : γ = t - d := by rw [hd]; ring
      calc |γ| + 2 = |t - d| + 2 := by rw [h1]
        _ ≤ |t| + |d| + 2 := by
            gcongr
            exact abs_sub t d
        _ = M + |d| := by rw [hM]; ring
    have hsqle : (|γ| + 2) ^ 2 ≤ 2 * (M ^ 2 + d ^ 2) := by
      have h0 : 0 ≤ M := hM0
      have hd0 : 0 ≤ |d| := abs_nonneg _
      have hcross : 2 * M * |d| ≤ M ^ 2 + d ^ 2 := by
        have := sq_nonneg (M - |d|)
        have hd2 : |d| ^ 2 = d ^ 2 := sq_abs d
        nlinarith
      have hMabs : M + |d| ≤ M ^ 2 + |d| ^ 2 + 1 := by
        nlinarith [sq_nonneg (M - 1), sq_nonneg (|d| - 0)]
      -- use expansion and cross bound
      have hsq : (|γ| + 2) ^ 2 ≤ (M + |d|) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hγle 2
      have hexp : (M + |d|) ^ 2 = M ^ 2 + 2 * M * |d| + d ^ 2 := by
        calc (M + |d|) ^ 2 = M ^ 2 + 2 * M * |d| + |d| ^ 2 := by ring
          _ = M ^ 2 + 2 * M * |d| + d ^ 2 := by rw [sq_abs]
      calc (|γ| + 2) ^ 2 ≤ (M + |d|) ^ 2 := hsq
        _ = M ^ 2 + 2 * M * |d| + d ^ 2 := hexp
        _ ≤ M ^ 2 + (M ^ 2 + d ^ 2) + d ^ 2 := by linarith
        _ = 2 * (M ^ 2 + d ^ 2) := by ring
    have hfactor : 2 * (M ^ 2 + d ^ 2) ≤ C * (a + d ^ 2) := by
      rw [hC]
      have hCexp : (2 * M ^ 2 / a + 2) * (a + d ^ 2) =
          2 * M ^ 2 + 2 * d ^ 2 + (2 * M ^ 2 / a) * d ^ 2 + 2 * a := by
        field_simp [ha.ne'] <;> ring
      rw [hCexp]
      have hposa : 0 < a := ha
      have hposd : 0 ≤ d ^ 2 := sq_nonneg d
      have hMterm : 0 ≤ (2 * M ^ 2 / a) * d ^ 2 := by positivity
      linarith
    have hnorm : ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤ C * (a + d ^ 2) := by
      calc ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
          ≤ (|γ| + 2) ^ 2 := by simpa [hγ] using zall_norm_mul_le_abs_im_add_two_m4w7z ρ
        _ ≤ 2 * (M ^ 2 + d ^ 2) := hsqle
        _ ≤ C * (a + d ^ 2) := hfactor
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at hre
      have hlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
      linarith
    have hnormpos : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
      rw [norm_pos_iff]
      exact mul_ne_zero hρ0 hρ1
    have hden : 0 < a + (t - (ρ : ℂ).im) ^ 2 := by positivity
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hinv : 1 / (a + (t - (ρ : ℂ).im) ^ 2) ≤
        C / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
      rw [div_le_div_iff₀ hden hnormpos]
      have hd' : t - (ρ : ℂ).im = d := by
        rw [show (ρ : ℂ).im = γ from hγ.symm, hd.symm]
      rw [show a + (t - (ρ : ℂ).im) ^ 2 = a + d ^ 2 by rw [hd']]
      simpa using hnorm
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (a + (t - (ρ : ℂ).im) ^ 2)
        = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (1 / (a + (t - (ρ : ℂ).im) ^ 2)) := by ring
      _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (C / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
          exact mul_le_mul_of_nonneg_left hinv hm
      _ = C * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
          rw [LeanLab.PNTPort.ExplicitPsi1.hw]
          ring
  exact Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => hpoint ρ)
    (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left C)

private lemma partial_fraction_zero_term_m4w7z {r s : ℂ}
    (hr : r ≠ 0) (hr1 : r + 1 ≠ 0) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hsr : s - r ≠ 0) :
    1 / (r * (r + 1) * (s - r)) =
      1 / (s * r) - 1 / ((s + 1) * (r + 1)) +
        1 / (s * (s + 1) * (s - r)) := by
  field_simp [hr, hr1, hs, hs1, hsr] <;> ring

private lemma zall_gA_value_m4w7z (hRH : RiemannHypothesis)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ))) =
    (((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (2 * (1 / 4 + (ρ : ℂ).im ^ 2)) : ℝ) : ℂ) := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  have hρ0 : (ρ : ℂ) ≠ 0 := by
    intro h0
    have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
    rw [h0, riemannZeta_zero] at hz
    norm_num at hz
  have h1ρ : 1 - (ρ : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hre] at this
    norm_num at this
  have hprod : (ρ : ℂ) * (1 - (ρ : ℂ)) =
      (((1 / 4 + (ρ : ℂ).im ^ 2 : ℝ)) : ℂ) := by
    have hval : (ρ : ℂ) =
        ((1 / 2 : ℝ) : ℂ) + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (ρ : ℂ)]
      rw [hre]
    conv_lhs => rw [hval]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    ring_nf
    rw [hI]
    ring
  have hD : 0 < (1 / 4 : ℝ) + (ρ : ℂ).im ^ 2 := by positivity
  have hsum : 1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)) =
      1 / ((ρ : ℂ) * (1 - (ρ : ℂ))) := by
    field_simp [hρ0, h1ρ] <;> ring
  rw [hsum, hprod]
  rw [← Complex.ofReal_natCast]
  push_cast
  have hDc : (((1 / 4 + (ρ : ℂ).im ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hD.ne'
  field_simp [hDc] <;> ring

private lemma zall_gB_value_m4w7z (hRH : RiemannHypothesis)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1)) =
    (((3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
        (2 * (9 / 4 + (ρ : ℂ).im ^ 2)) : ℝ) : ℂ) := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  have hρp1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at this
    have hlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
    linarith
  have h2ρ : 2 - (ρ : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.zero_re, hre] at this
    norm_num at this
  have hprod : ((ρ : ℂ) + 1) * (2 - (ρ : ℂ)) =
      (((9 / 4 + (ρ : ℂ).im ^ 2 : ℝ)) : ℂ) := by
    have hval : (ρ : ℂ) =
        ((1 / 2 : ℝ) : ℂ) + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (ρ : ℂ)]
      rw [hre]
    conv_lhs => rw [hval]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    ring_nf
    rw [hI]
    ring
  have hD : 0 < (9 / 4 : ℝ) + (ρ : ℂ).im ^ 2 := by positivity
  have hsum : 1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1) =
      3 / (((ρ : ℂ) + 1) * (2 - (ρ : ℂ))) := by
    have h2eq : (1 - (ρ : ℂ)) + 1 = 2 - (ρ : ℂ) := by ring
    rw [h2eq]
    field_simp [hρp1, h2ρ] <;> ring
  rw [hsum, hprod]
  rw [← Complex.ofReal_natCast]
  push_cast
  have hDc : (((9 / 4 + (ρ : ℂ).im ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hD.ne'
  field_simp [hDc] <;> ring

private lemma zall_gA_summable_m4w7z (hRH : RiemannHypothesis) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))) := by
  have hbase := zeroKernel_summable_m4w7z hRH (1 : ℝ) 0 (by norm_num)
  have hnorm : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hbase.mul_left (2 : ℝ))
    rw [zall_gA_value_m4w7z hRH ρ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    set m : ℝ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hγ : 0 ≤ (ρ : ℂ).im ^ 2 := sq_nonneg _
    have hden : (1 + (ρ : ℂ).im ^ 2) / 2 ≤ 2 * (1 / 4 + (ρ : ℂ).im ^ 2) := by
      nlinarith
    calc m / (2 * (1 / 4 + (ρ : ℂ).im ^ 2))
        ≤ m / ((1 + (ρ : ℂ).im ^ 2) / 2) := by
          exact div_le_div_of_nonneg_left hm (by positivity) hden
      _ = 2 * (m / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
          rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring]
          have h1 : (1 : ℝ) + (ρ : ℂ).im ^ 2 ≠ 0 := by positivity
          field_simp [h1] <;> ring
  exact hnorm.of_norm

private lemma zall_gB_summable_m4w7z (hRH : RiemannHypothesis) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))) := by
  have hbase := zeroKernel_summable_m4w7z hRH (1 : ℝ) 0 (by norm_num)
  have hnorm : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hbase.mul_left (2 : ℝ))
    rw [zall_gB_value_m4w7z hRH ρ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    set m : ℝ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hγ : 0 ≤ (ρ : ℂ).im ^ 2 := sq_nonneg _
    have hden : (1 + (ρ : ℂ).im ^ 2) / 2 ≤ (2 / 3) * (9 / 4 + (ρ : ℂ).im ^ 2) := by
      nlinarith
    have hK0 : (0 : ℝ) < 9 / 4 + (ρ : ℂ).im ^ 2 := by positivity
    calc 3 * m / (2 * (9 / 4 + (ρ : ℂ).im ^ 2))
        = m / ((2 / 3) * (9 / 4 + (ρ : ℂ).im ^ 2)) := by
          field_simp [hK0.ne'] <;> ring
      _ ≤ m / ((1 + (ρ : ℂ).im ^ 2) / 2) := by
          exact div_le_div_of_nonneg_left hm (by positivity) hden
      _ = 2 * (m / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
          rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring]
          have h1 : (1 : ℝ) + (ρ : ℂ).im ^ 2 ≠ 0 := by positivity
          field_simp [h1] <;> ring
  exact hnorm.of_norm

private lemma zall_kernelA_summable_m4w7z (hRH : RiemannHypothesis) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) := by
  have hbase := zeroKernel_summable_m4w7z hRH (1 : ℝ) 0 (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ρ => ?_)
    (hbase.mul_left (2 : ℝ))
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hγ : 0 ≤ (ρ : ℂ).im ^ 2 := sq_nonneg _
  have hden : (1 + (ρ : ℂ).im ^ 2) / 2 ≤ 2 * (1 / 4 + (ρ : ℂ).im ^ 2) := by nlinarith
  calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (2 * (1 / 4 + (ρ : ℂ).im ^ 2))
      ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        ((1 + (ρ : ℂ).im ^ 2) / 2) := by
          exact div_le_div_of_nonneg_left hm (by positivity) hden
    _ = 2 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
          rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring]
          have h1 : (1 : ℝ) + (ρ : ℂ).im ^ 2 ≠ 0 := by positivity
          field_simp [h1] <;> ring

private lemma zall_kernelB_summable_m4w7z (hRH : RiemannHypothesis) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
        (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) := by
  have hbase := zeroKernel_summable_m4w7z hRH (1 : ℝ) 0 (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ρ => ?_)
    (hbase.mul_left (2 : ℝ))
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hγ : 0 ≤ (ρ : ℂ).im ^ 2 := sq_nonneg _
  have hden : (1 + (ρ : ℂ).im ^ 2) / 2 ≤ (2 / 3) * (9 / 4 + (ρ : ℂ).im ^ 2) := by nlinarith
  have hK0 : (0 : ℝ) < 9 / 4 + (ρ : ℂ).im ^ 2 := by positivity
  calc 3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (2 * (9 / 4 + (ρ : ℂ).im ^ 2))
      = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        ((2 / 3) * (9 / 4 + (ρ : ℂ).im ^ 2)) := by
          field_simp [hK0.ne'] <;> ring
    _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        ((1 + (ρ : ℂ).im ^ 2) / 2) := by
          exact div_le_div_of_nonneg_left hm (by positivity) hden
    _ = 2 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
          rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring]
          have h1 : (1 : ℝ) + (ρ : ℂ).im ^ 2 ≠ 0 := by positivity
          field_simp [h1] <;> ring

private lemma zall_gA_tsum_eq_real_m4w7z (hRH : RiemannHypothesis) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))) =
    (((∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr (fun ρ => zall_gA_value_m4w7z hRH ρ)

private lemma zall_gB_tsum_eq_real_m4w7z (hRH : RiemannHypothesis) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))) =
    (((∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
          (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr (fun ρ => zall_gB_value_m4w7z hRH ρ)

private lemma zall_gT_pair_norm_le_m4w7z (hRH : RiemannHypothesis) (t : ℝ)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    ‖1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
        1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ)))‖ ≤
      (9 + 4 * t ^ 2) * (5 * (9 / 4 + (3 * |t| + 2) ^ 2)) *
        (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  set s : ℂ := (2 : ℂ) + t * Complex.I with hs
  set A : ℂ := s - (ρ : ℂ) with hAdef
  set B : ℂ := s - (1 - (ρ : ℂ)) with hBdef
  set γ : ℝ := (ρ : ℂ).im with hγ
  set u : ℝ := 9 / 4 + (t - γ) ^ 2 with hu
  set v : ℝ := 9 / 4 + (t + γ) ^ 2 with hv
  have hAre : A.re = 3 / 2 := by simp [A, s, hre]; norm_num
  have hAim : A.im = t - γ := by simp [A, s, hγ]
  have hBre : B.re = 3 / 2 := by simp [B, s, hre]; norm_num
  have hBim : B.im = t + γ := by simp [B, s, hγ]
  have hA_sq : ‖A‖ ^ 2 = u := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply, hAre, hAim, u, γ] <;> ring
  have hB_sq : ‖B‖ ^ 2 = v := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply, hBre, hBim, v, γ] <;> ring
  have hu_pos : 0 < u := by rw [hu]; positivity
  have hv_pos : 0 < v := by rw [hv]; positivity
  have hA0 : A ≠ 0 := by
    intro h0; have := congrArg Complex.re h0
    simp only [hAre, Complex.zero_re] at this; norm_num at this
  have hB0 : B ≠ 0 := by
    intro h0; have := congrArg Complex.re h0
    simp only [hBre, Complex.zero_re] at this; norm_num at this
  have hsum_inv : 1 / A + 1 / B = (A + B) / (A * B) := by
    field_simp [hA0, hB0] <;> ring
  have hABsum : A + B = (3 : ℂ) + (2 * t) * Complex.I := by
    simp only [A, B, s]
    ring
  have hnum_sq : ‖A + B‖ ^ 2 = 9 + 4 * t ^ 2 := by
    rw [hABsum, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply]
    ring
  have hpair_norm : ‖1 / A + 1 / B‖ = ‖A + B‖ / (‖A‖ * ‖B‖) := by
    rw [hsum_inv, norm_div, norm_mul]
  have hpair_sq : ‖1 / A + 1 / B‖ ^ 2 = (9 + 4 * t ^ 2) / (u * v) := by
    rw [hpair_norm, div_pow, mul_pow, hA_sq, hB_sq, hnum_sq]
  set U : ℝ := 9 / 4 + (3 * |t| + 2) ^ 2 with hU
  set c : ℝ := 1 / (5 * U) with hc
  have hU_pos : 0 < U := by
    rw [hU]
    have h0 : (0 : ℝ) ≤ (3 * |t| + 2) ^ 2 := sq_nonneg _
    linarith
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hU_ge : (9 / 4 : ℝ) ≤ U := by
    rw [hU]
    have h0 : (0 : ℝ) ≤ (3 * |t| + 2) ^ 2 := sq_nonneg _
    linarith
  have hc_le : c ≤ 1 := by
    rw [hc, div_le_one (by positivity : (0 : ℝ) < 5 * U)]
    nlinarith [hU_ge]
  have hc_le_frac : c ≤ 4 / 45 := by
    rw [hc, div_le_iff₀ (by positivity : (0 : ℝ) < 5 * U)]
    nlinarith [hU_ge]
  have hv_ge : c * u ≤ v := by
    rcases le_or_gt |γ| (2 * |t| + 2) with hle | hgt
    · have hu_le : u ≤ U := by
        rw [hu, hU]
        have hd : |t - γ| ≤ 3 * |t| + 2 := by
          calc |t - γ| ≤ |t| + |γ| := abs_sub t γ
            _ ≤ |t| + (2 * |t| + 2) := by linarith
            _ = 3 * |t| + 2 := by ring
        have hsq : (t - γ) ^ 2 ≤ (3 * |t| + 2) ^ 2 := by
          rw [← sq_abs (t - γ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        linarith
      have hv_ge' : (9 / 4 : ℝ) ≤ v := by
        rw [hv]; have h0 := sq_nonneg (t + γ); linarith
      calc c * u ≤ (1 / (5 * U)) * U := by
            rw [hc]
            exact mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = 1 / 5 := by field_simp [hU_pos.ne']
        _ ≤ 9 / 4 := by norm_num
        _ ≤ v := hv_ge'
    · have ht_lt : |t| < |γ| / 2 := by
        linarith
      have hγ2_ge : (4 : ℝ) ≤ γ ^ 2 := by
        have hMpos : (0 : ℝ) ≤ 2 * |t| + 2 := by linarith [abs_nonneg t]
        have h2 : (2 : ℝ) ≤ 2 * |t| + 2 := by linarith [abs_nonneg t]
        have hsq1 : (2 : ℝ) ^ 2 ≤ (2 * |t| + 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h2 2
        have hsq2 : (2 * |t| + 2) ^ 2 ≤ γ ^ 2 := by
          have := pow_le_pow_left₀ hMpos hgt.le 2
          simpa [sq_abs γ] using this
        linarith
      have h1 : |t - γ| ≤ (3 / 2) * |γ| := by
        calc |t - γ| ≤ |t| + |γ| := abs_sub t γ
          _ ≤ (1 / 2) * |γ| + |γ| := by linarith
          _ = (3 / 2) * |γ| := by ring
      have h2 : (1 / 2) * |γ| ≤ |t + γ| := by
        have h := abs_sub_abs_le_abs_sub γ (-t)
        rw [abs_neg, sub_neg_eq_add] at h
        have hle1 : (1 / 2) * |γ| ≤ |γ| - |t| := by linarith
        have hcomm : |γ + t| = |t + γ| := by rw [add_comm]
        rw [← hcomm]
        exact hle1.trans h
      have hu_le : u ≤ (45 / 16) * γ ^ 2 := by
        rw [hu]
        have hsq : (t - γ) ^ 2 ≤ ((3 / 2) * |γ|) ^ 2 := by
          rw [← sq_abs (t - γ)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hsq' : ((3 / 2) * |γ|) ^ 2 = (9 / 4) * γ ^ 2 := by
          rw [mul_pow, sq_abs]
          norm_num
        have hmid : 9 / 4 + (t - γ) ^ 2 ≤ 9 / 4 + (9 / 4) * γ ^ 2 := by linarith
        have hlast : 9 / 4 + (9 / 4) * γ ^ 2 ≤ (45 / 16) * γ ^ 2 := by linarith
        exact hmid.trans hlast
      have hv_ge' : (1 / 4) * γ ^ 2 ≤ v := by
        rw [hv]
        have hsq : ((1 / 2) * |γ|) ^ 2 ≤ (t + γ) ^ 2 := by
          rw [← sq_abs (t + γ)]
          exact pow_le_pow_left₀ (by positivity) h2 2
        have hsq' : ((1 / 2) * |γ|) ^ 2 = (1 / 4) * γ ^ 2 := by
          rw [mul_pow, sq_abs]
          norm_num
        linarith
      calc c * u ≤ (4 / 45) * u := by
            exact mul_le_mul_of_nonneg_right hc_le_frac hu_pos.le
        _ ≤ (4 / 45) * ((45 / 16) * γ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hu_le (by norm_num)
        _ = (1 / 4) * γ ^ 2 := by ring
        _ ≤ v := hv_ge'
  set K : ℝ := (9 + 4 * t ^ 2) * (5 * U) with hK
  have hK_nonneg : 0 ≤ K := by rw [hK]; positivity
  have hK1 : 1 ≤ K := by
    rw [hK]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hN1 : (1 : ℝ) ≤ 9 + 4 * t ^ 2 := by linarith
    have h5U1 : (1 : ℝ) ≤ 5 * U := by linarith [hU_ge]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (9 + 4 * t ^ 2) * (5 * U) :=
          mul_le_mul hN1 h5U1 (by norm_num) (by positivity)
  have hmain : (9 + 4 * t ^ 2) * u ≤ K ^ 2 * v := by
    have h5Upos : 0 < 5 * U := by positivity
    have hle1 : u ≤ (5 * U) * v := by
      have := mul_le_mul_of_nonneg_left hv_ge h5Upos.le
      have hc5 : (5 * U) * c = 1 := by
        rw [hc]; field_simp [hU_pos.ne']
      have hleft : (5 * U) * (c * u) = u := by
        rw [← mul_assoc, hc5, one_mul]
      calc u = (5 * U) * (c * u) := hleft.symm
        _ ≤ (5 * U) * v := this
    have hle2 : (9 + 4 * t ^ 2) * u ≤ K * v := by
      have hN0 : 0 ≤ 9 + 4 * t ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hle1 hN0
      rw [hK]
      simpa [mul_assoc] using this
    have hKle : K ≤ K ^ 2 := by
      have := mul_le_mul_of_nonneg_left hK1 hK_nonneg
      simpa [pow_two] using this
    have hle3 : K * v ≤ K ^ 2 * v := mul_le_mul_of_nonneg_right hKle hv_pos.le
    linarith
  have hsq_le : ‖1 / A + 1 / B‖ ^ 2 ≤ (K / u) ^ 2 := by
    rw [hpair_sq, div_pow]
    have hden1 : (0 : ℝ) < u * v := mul_pos hu_pos hv_pos
    have hden2 : (0 : ℝ) < u ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul := mul_le_mul_of_nonneg_right hmain hu_pos.le
    calc (9 + 4 * t ^ 2) * u ^ 2
        = ((9 + 4 * t ^ 2) * u) * u := by ring
      _ ≤ (K ^ 2 * v) * u := hmul
      _ = K ^ 2 * (u * v) := by ring
  have hfrac_nonneg : 0 ≤ K / u := div_nonneg hK_nonneg hu_pos.le
  have hle := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hfrac_nonneg] at hle
  rw [show K / u = (9 + 4 * t ^ 2) *
      (5 * (9 / 4 + (3 * |t| + 2) ^ 2)) *
      (1 / (9 / 4 + (t - γ) ^ 2)) by
    rw [hK, hU, hu, hγ]
    ring] at hle
  exact hle

private lemma zall_gT_summable_m4w7z (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
          1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ))))) := by
  have hbase := zeroKernel_summable_m4w7z hRH (9 / 4 : ℝ) t (by norm_num)
  set K : ℝ := (9 + 4 * t ^ 2) * (5 * (9 / 4 + (3 * |t| + 2) ^ 2)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hnorm : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
          1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ))))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hbase.mul_left K)
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hden : 0 < 9 / 4 + (t - (ρ : ℂ).im) ^ 2 := by positivity
    have hpair := zall_gT_pair_norm_le_m4w7z hRH t ρ
    have hhalf : (1 / 2 : ℝ) *
        ‖1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
          1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ)))‖ ≤
        K * (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
      have h1 : (1 / 2 : ℝ) *
          ‖1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
            1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ)))‖ ≤
          (1 / 2 : ℝ) * (K * (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2))) := by
        exact mul_le_mul_of_nonneg_left hpair (by norm_num)
      have hKterm : 0 ≤ K * (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hhalf hm
    rw [norm_mul, norm_mul, Complex.norm_natCast, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / 2 : ℝ) *
          ‖1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
            1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ)))‖
        = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) *
              ‖1 / ((2 : ℂ) + t * Complex.I - (ρ : ℂ)) +
                1 / ((2 : ℂ) + t * Complex.I - (1 - (ρ : ℂ)))‖) := by ring
      _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (K * (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2))) := hmul
      _ = K * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
          field_simp [hden.ne'] <;> ring
  exact hnorm.of_norm

private lemma wZero_summable_m4w7z (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) *
          ((2 : ℂ) + t * Complex.I - (ρ : ℂ)))) := by
  have hbound : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) *
          ((2 : ℂ) + t * Complex.I - (ρ : ℂ)))‖ ≤
        (2 / 3 : ℝ) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      have hlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
      linarith
    have hs0 : (2 : ℂ) + t * Complex.I - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.zero_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, zero_mul, sub_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, add_zero] at h
      linarith
    have hden : ‖(2 : ℂ) + t * Complex.I - (ρ : ℂ)‖ ≥ 3 / 2 := by
      have h := Complex.abs_re_le_norm ((2 : ℂ) + t * Complex.I - (ρ : ℂ))
      have hre' : ((2 : ℂ) + t * Complex.I - (ρ : ℂ)).re = 3 / 2 := by
        simp [hre]; norm_num
      rw [hre', abs_of_pos (by norm_num)] at h
      linarith
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have hnum : ‖(2 : ℂ) + t * Complex.I - (ρ : ℂ)‖ ≠ 0 := by positivity
    have hdenpos : 0 < ‖(2 : ℂ) + t * Complex.I - (ρ : ℂ)‖ := norm_pos_iff.mpr hs0
    rw [LeanLab.PNTPort.ExplicitPsi1.hw]
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hprodpos : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
      rw [norm_pos_iff]
      exact mul_ne_zero hρ0 hρ1
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ * ‖(2 : ℂ) + t * Complex.I - (ρ : ℂ)‖)
        = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) /
            ‖(2 : ℂ) + t * Complex.I - (ρ : ℂ)‖ := by
          field_simp [hprodpos.ne', hdenpos.ne']
      _ ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) / (3 / 2) := by
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (2 / 3 : ℝ) * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by ring
  refine Summable.of_norm_bounded
    (g := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (2 / 3 : ℝ) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
    (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left (2 / 3 : ℝ)) (fun ρ => ?_)
  simpa using hbound ρ

private lemma wZero_decomp_m4w7z (hRH : RiemannHypothesis) (t : ℝ) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) *
          ((2 : ℂ) + t * Complex.I - (ρ : ℂ)))) =
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))) /
          ((2 : ℂ) + t * Complex.I)
      - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
            (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))) /
          (((2 : ℂ) + t * Complex.I) + 1)
      + (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
            (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
              1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) /
          (((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) := by
  let s : ℂ := (2 : ℂ) + t * Complex.I
  let W : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1) * (s - (ρ : ℂ)))
  let gA : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))
  let gB : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))
  let gT : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (s - (ρ : ℂ)) + 1 / (s - (1 - (ρ : ℂ))))
  change (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, W ρ) =
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gA ρ) / s -
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gB ρ) / (s + 1) +
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gT ρ) / (s * (s + 1))
  have hWs : Summable W := by
    change Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1) *
          ((2 : ℂ) + t * Complex.I - (ρ : ℂ))))
    exact wZero_summable_m4w7z hRH t
  have hAs : Summable gA := by
    simpa [gA, s] using zall_gA_summable_m4w7z hRH
  have hBs : Summable gB := by
    simpa [gB, s] using zall_gB_summable_m4w7z hRH
  have hTs : Summable gT := by
    simpa [gT, s] using zall_gT_summable_m4w7z hRH t
  have hpoint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (W ρ + W ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩) / 2 =
        (1 / s) * gA ρ - (1 / (s + 1)) * gB ρ +
          (1 / (s * (s + 1))) * gT ρ := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      have hlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
      linarith
    have h1ρ0 : 1 - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hre] at h
      norm_num at h
    have h1ρ1 : (1 - (ρ : ℂ)) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re, hre] at h
      norm_num at h
    have hs0 : s ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp [s] at h
    have hs1 : s + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp [s] at h
      norm_num at h
    have hsρ : s - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re, hre] at h
      simp [s] at h
      norm_num at h
    have hs1ρ : s - (1 - (ρ : ℂ)) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re, Complex.one_re, hre] at h
      simp [s] at h
      norm_num at h
    have hterm1 : W ρ = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        (1 / (s * (ρ : ℂ)) - 1 / ((s + 1) * ((ρ : ℂ) + 1)) +
          1 / (s * (s + 1) * (s - (ρ : ℂ)))) := by
      dsimp only [W]
      rw [div_eq_mul_one_div, partial_fraction_zero_term_m4w7z hρ0 hρ1 hs0 hs1 hsρ]
    have hterm2 : W ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩ =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        (1 / (s * (1 - (ρ : ℂ))) - 1 / ((s + 1) * ((1 - (ρ : ℂ)) + 1)) +
          1 / (s * (s + 1) * (s - (1 - (ρ : ℂ))))) := by
      have hord := zall_one_sub_ord_m4w7z hRH ρ
      dsimp only [W]
      rw [show analyticOrderNatAt riemannZeta (1 - (ρ : ℂ)) =
        analyticOrderNatAt riemannZeta (ρ : ℂ) from hord]
      rw [div_eq_mul_one_div,
        partial_fraction_zero_term_m4w7z h1ρ0 h1ρ1 hs0 hs1 hs1ρ]
    dsimp only [gA, gB, gT]
    rw [hterm1, hterm2]
    field_simp [hρ0, hρ1, h1ρ0, h1ρ1, hs0, hs1, hsρ, hs1ρ] <;> ring
  have hsym := zall_symavg_tsum_eq_m4w7z hRH hWs
  have hsum1 : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, W ρ) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((1 / s) * gA ρ - (1 / (s + 1)) * gB ρ +
          (1 / (s * (s + 1))) * gT ρ) := by
    rw [hsym]
    exact tsum_congr (fun ρ => hpoint ρ)
  have hA' : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall => (1 / s) * gA ρ) :=
    hAs.mul_left (1 / s)
  have hB' : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (1 / (s + 1)) * gB ρ) := hBs.mul_left (1 / (s + 1))
  have hT' : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (1 / (s * (s + 1))) * gT ρ) := hTs.mul_left (1 / (s * (s + 1)))
  have hlin : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((1 / s) * gA ρ - (1 / (s + 1)) * gB ρ +
          (1 / (s * (s + 1))) * gT ρ)) =
      (1 / s) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gA ρ) -
        (1 / (s + 1)) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gB ρ) +
        (1 / (s * (s + 1))) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, gT ρ) := by
    rw [(hA'.sub hB').tsum_add hT', hA'.tsum_sub hB',
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hfinal := hsum1.trans hlin
  rw [hfinal]
  ring

private lemma log_four_ge_m4w7z : (4 : ℝ) / 3 ≤ Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  push_cast
  linarith

private lemma tele_step_m4w7z {a : ℝ} (ha : 4 ≤ a) :
    Real.log a / a ^ 2 ≤
      (Real.log (a - 1) + 1) / (a - 1) - (Real.log a + 1) / a := by
  have ha1 : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  set L := Real.log a with hLdef
  have hL : a ≤ L * (a - 1) := by
    have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) ha
    have h2 := log_four_ge_m4w7z
    nlinarith
  have hlog1 : L - 1 / (a - 1) ≤ Real.log (a - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < a / (a - 1) by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at this
    have e : a / (a - 1) - 1 = 1 / (a - 1) := by field_simp; ring
    linarith
  have step1 : (L - 1 / (a - 1) + 1) / (a - 1) ≤
      (Real.log (a - 1) + 1) / (a - 1) := by
    apply div_le_div_of_nonneg_right _ ha1.le
    linarith
  have key : (L - 1 / (a - 1) + 1) / (a - 1) - (L + 1) / a - L / a ^ 2 =
      (L * (a - 1) - a) / (a ^ 2 * (a - 1) ^ 2) := by
    field_simp <;> ring
  have hpos : 0 ≤ (L * (a - 1) - a) / (a ^ 2 * (a - 1) ^ 2) := by
    apply div_nonneg (by linarith)
    positivity
  linarith

private lemma sum_range_log_div_sq_le_m4w7z (M : ℕ) :
    ∑ n ∈ Finset.range M, Real.log n / (n : ℝ) ^ 2 ≤ 0.97 := by
  let fl : ℕ → ℝ := fun n => Real.log n / (n : ℝ) ^ 2
  let gt : ℝ → ℝ := fun a => (Real.log a + 1) / a
  have fl_nonneg : ∀ n : ℕ, 0 ≤ fl n := by
    intro n
    dsimp only [fl]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      have := Real.log_nonneg this
      positivity
  have gt_nonneg : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ gt a := by
    intro a ha
    dsimp only [gt]
    have := Real.log_nonneg ha
    positivity
  have sum_nine_le : ∑ n ∈ Finset.range 9, fl n + gt 8 ≤ 0.97 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, fl, gt]
    have l2 := Real.log_two_lt_d9
    have l2' := Real.log_two_gt_d9
    have l3 : Real.log 3 ≤ Real.log 2 + 1 / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at this
      linarith
    have l5 : Real.log 5 ≤ 2 * Real.log 2 + 1 / 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this
      linarith
    have l7 : Real.log 7 ≤ 3 * Real.log 2 - 1 / 8 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
      push_cast at this
      linarith
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have l8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    push_cast
    simp only [Real.log_zero, Real.log_one, zero_div]
    rw [l4, l6, l8]
    norm_num
    nlinarith
  have sum_range_le_aux : ∀ M : ℕ, 9 ≤ M →
      ∑ n ∈ Finset.range M, fl n ≤
        ∑ n ∈ Finset.range 9, fl n + gt 8 - gt ((M : ℝ) - 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ M hM ih =>
        rw [Finset.sum_range_succ]
        have hM4 : (4 : ℝ) ≤ M := by
          have : (9 : ℝ) ≤ M := by exact_mod_cast hM
          linarith
        have := tele_step_m4w7z hM4
        have e : ((M + 1 : ℕ) : ℝ) - 1 = M := by push_cast; ring
        rw [e]
        have hflM : fl M ≤ gt ((M : ℝ) - 1) - gt M := by
          simpa [fl, gt] using this
        linarith
  rcases le_or_gt 9 M with hM | hM
  · have h1 := sum_range_le_aux M hM
    have h2 : 0 ≤ gt ((M : ℝ) - 1) := by
      apply gt_nonneg
      have : (9 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    linarith
  · have : ∑ n ∈ Finset.range M, fl n ≤ ∑ n ∈ Finset.range 9, fl n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hM.le)
        (fun n _ _ => fl_nonneg n)
    have hgt0 : 0 ≤ gt 8 := by
      apply gt_nonneg
      norm_num
    linarith [sum_nine_le]

private lemma summable_log_div_sq_m4w7z :
    Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  refine summable_of_sum_range_le (c := 0.97) (fun n => ?_) (fun M => ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      have := Real.log_nonneg this
      positivity
  · exact sum_range_log_div_sq_le_m4w7z M

private lemma norm_logDeriv_zeta_two_le_m4w7z :
    ‖deriv riemannZeta 2 / riemannZeta 2‖ ≤ 0.97 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have e : deriv riemannZeta 2 / riemannZeta 2 =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 := by
    rw [hL]; ring
  rw [e, norm_neg]
  have hb : ∀ n : ℕ,
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ ≤
        Real.log n / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        have := Real.log_nonneg this
        positivity
    · have hre : (2 : ℂ).re = 2 := by norm_num
      rw [hre, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 by norm_cast]
      gcongr
      exact ArithmeticFunction.vonMangoldt_le_log
  have hsum : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb summable_log_div_sq_m4w7z
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2‖
      ≤ ∑' n : ℕ,
          ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 :=
        hsum.tsum_le_tsum hb summable_log_div_sq_m4w7z
    _ ≤ 0.97 := by
        refine Real.tsum_le_of_sum_range_le (c := 0.97) (fun n => ?_)
          (fun M => sum_range_log_div_sq_le_m4w7z M)
        rcases Nat.eq_zero_or_pos n with rfl | h
        · simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          have := Real.log_nonneg this
          positivity

private lemma deriv_zeta_neg_one_real_and_bound_m4w7z :
    (deriv riemannZeta (-1) / riemannZeta (-1)).im = 0 ∧
      (deriv riemannZeta (-1) / riemannZeta (-1)).re ≤ 3 := by
  have him2 : (deriv riemannZeta 2 / riemannZeta 2).im = 0 := by
    have hconj := logDerivZeta_conj (2 : ℂ)
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      apply Complex.ext <;> simp
    rw [h2] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  have hval : deriv riemannZeta (-1) / riemannZeta (-1) =
      ((Real.log (2 * Real.pi) - 1 + Real.eulerMascheroniConstant -
        (deriv riemannZeta 2 / riemannZeta 2).re : ℝ) : ℂ) := by
    rw [LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_zeta_neg_one]
    have hlog : Complex.log (2 * (Real.pi : ℂ)) =
        ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
      exact (Complex.ofReal_log (by positivity)).symm
    have h2cast : deriv riemannZeta 2 / riemannZeta 2 =
        Complex.ofReal ((deriv riemannZeta 2 / riemannZeta 2).re) := by
      apply Complex.ext
      · simp
      · simp [him2]
    conv_lhs => rw [hlog, h2cast]
    push_cast
    ring
  constructor
  · rw [hval]
    simp
  · rw [hval]
    simp only [Complex.ofReal_re]
    have hlog := log_two_pi_bounds_m4w7z
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have hnorm := norm_logDeriv_zeta_two_le_m4w7z
    have hre_ge : -(0.97 : ℝ) ≤ (deriv riemannZeta 2 / riemannZeta 2).re := by
      have h1 : |(deriv riemannZeta 2 / riemannZeta 2).re| ≤
          ‖deriv riemannZeta 2 / riemannZeta 2‖ :=
        Complex.abs_re_le_norm _
      have h2 : |(deriv riemannZeta 2 / riemannZeta 2).re| ≤ 0.97 := h1.trans hnorm
      exact (abs_le.mp h2).1
    linarith [hlog.2, hγ, hre_ge]

private lemma sum_range_inv_succ_eq_harmonic_m4w7z (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) = (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      ring

private lemma tsum_shifted_rpow_neg_le_m4w7z (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ (-p))) ≤
      ((N : ℝ) ^ (1 - p)) / (p - 1) := by
  have hPa : -p < -1 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Ici (N : ℝ)) := by
    refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : (-p : ℝ) ≤ 0)).mono ?_
    intro x hx
    simp only [Set.mem_Ici] at hx
    simp only [Set.mem_Ioi]
    linarith [hNpos]
  have hint : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hPa hNpos
  have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ t ^ (-p) := by
    intro t ht
    have htN : (N : ℝ) < t := ht
    have ht0 : (0 : ℝ) ≤ t := by linarith [hNpos, htN]
    exact Real.rpow_nonneg ht0 _
  have h := hanti.tsum_comp_add_le_integral (N := N) hint hnonneg
  rw [integral_Ioi_rpow_of_lt hPa hNpos] at h
  have hsimp : -((N : ℝ) ^ (-p + 1)) / (-p + 1) = ((N : ℝ) ^ (1 - p)) / (p - 1) := by
    have e : -p + 1 = 1 - p := by ring
    have ep : -p + 1 = -(p - 1) := by ring
    rw [ep]
    field_simp <;> ring
  rwa [hsimp] at h

private lemma re_s_succ_div_m4w7z (M t : ℝ) (hM : 1 ≤ M) :
    Complex.re ((((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) /
      (((2 : ℂ) + t * Complex.I) + (2 * M : ℂ))) =
      (12 * M + 3 * t ^ 2 - 2 * M * t ^ 2 + 12) /
        (4 * M ^ 2 + 8 * M + t ^ 2 + 4) := by
  have hden : (((2 : ℂ) + t * Complex.I) + (2 * M : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hden_sq : Complex.normSq (((2 : ℂ) + t * Complex.I) + (2 * M : ℂ)) =
      (2 * M + 2) ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [hden_sq]
  have hD : (2 * M + 2) ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp [hD] <;> ring

private lemma triv_term_bound_m4w7z (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    -Complex.re ((((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) *
      ((1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (1 / (((2 : ℂ) + t * Complex.I) + 2 * ((k : ℂ) + 1))))) ≤
      (1 / 2 : ℝ) * t ^ 2 /
        (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2)) := by
  set M : ℝ := (k : ℝ) + 1 with hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hMpos : 0 < M := by linarith
  set s : ℂ := (2 : ℂ) + t * Complex.I with hs
  have hcast : (k : ℂ) + 1 = (M : ℂ) := by rw [hM]; push_cast; ring
  set D : ℝ := 2 * M * (2 * M - 1) with hD
  have hDpos : 0 < D := by rw [hD]; nlinarith
  have hprod : (-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1) = (D : ℂ) := by
    rw [hcast, hD]
    apply Complex.ext <;>
      simp [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] <;> ring
  have hsM : s + (2 * M : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s] at hre
    nlinarith
  have hterm : ((((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) *
      ((1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (1 / (((2 : ℂ) + t * Complex.I) + 2 * ((k : ℂ) + 1))))) =
      ((D⁻¹ : ℝ) : ℂ) * (s * (s + 1) / (s + (2 * M : ℂ))) := by
    rw [hprod, hs, hcast, Complex.ofReal_inv]
    have hplus : (2 : ℂ) + t * Complex.I + 2 * (M : ℂ) = s + (2 * M : ℂ) := by rw [hs]
    rw [hplus]
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    field_simp [hDc, hsM] <;> ring
  rw [hterm, Complex.re_ofReal_mul]
  have hre := re_s_succ_div_m4w7z M t hM1
  rw [hre]
  set K : ℝ := 4 * M ^ 2 + 8 * M + t ^ 2 + 4 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hrewrite : - (D⁻¹ * ((12 * M + 3 * t ^ 2 - 2 * M * t ^ 2 + 12) / K)) =
      (2 * M * t ^ 2 - 3 * t ^ 2 - 12 * M - 12) / (D * K) := by
    field_simp [hDpos.ne', hKpos.ne'] <;> ring
  rw [hrewrite]
  have htpos : 0 < t := by linarith
  have ht2pos : 0 < t ^ 2 := pow_pos htpos 2
  have hden2 : 0 < M * (t ^ 2 + 4 * M ^ 2) :=
    mul_pos hMpos (add_pos_of_pos_of_nonneg ht2pos (by positivity))
  rw [div_le_div_iff₀ (mul_pos hDpos hKpos) hden2]
  have hnum_le : 2 * M * t ^ 2 - 3 * t ^ 2 - 12 * M - 12 ≤ (2 * M - 3) * t ^ 2 := by
    nlinarith
  have hstepA : (2 * M * t ^ 2 - 3 * t ^ 2 - 12 * M - 12) * (t ^ 2 + 4 * M ^ 2) ≤
      (2 * M - 3) * t ^ 2 * (t ^ 2 + 4 * M ^ 2) :=
    mul_le_mul_of_nonneg_right hnum_le (by positivity)
  have hdiff : (2 * M - 1) * K - (2 * M - 3) * (t ^ 2 + 4 * M ^ 2) =
      2 * (t ^ 2 + 4 * M ^ 2) + (2 * M - 1) * (8 * M + 4) := by
    rw [hK]; ring
  have hstepB : (2 * M - 3) * (t ^ 2 + 4 * M ^ 2) ≤ (2 * M - 1) * K := by
    have h2M : 0 ≤ 2 * M - 1 := by linarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hpos84 : 0 ≤ 8 * M + 4 := by linarith
    nlinarith [mul_nonneg h2M hpos84]
  have hstepC : (2 * M - 3) * t ^ 2 * (t ^ 2 + 4 * M ^ 2) ≤
      (2 * M - 1) * K * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hstepB (sq_nonneg t)
    nlinarith
  have hstepD : (2 * M * t ^ 2 - 3 * t ^ 2 - 12 * M - 12) *
        (t ^ 2 + 4 * M ^ 2) ≤ (2 * M - 1) * K * t ^ 2 := by
    linarith
  have hstepE : (2 * M * t ^ 2 - 3 * t ^ 2 - 12 * M - 12) *
        (M * (t ^ 2 + 4 * M ^ 2)) ≤ (1 / 2 * t ^ 2) * (D * K) := by
    rw [hD]
    have hmul := mul_le_mul_of_nonneg_left hstepD hMpos.le
    nlinarith
  exact hstepE

private lemma triv_majorant_summable_m4w7z (t : ℝ) :
    Summable (fun k : ℕ =>
      (1 / 2 : ℝ) * t ^ 2 /
        (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2))) := by
  have hpow : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 3)) :=
    (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) ^ 3)) := by
    have h := hpow.comp_injective (fun a b hab => Nat.succ_injective hab)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using h
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (hshift.mul_left ((1 / 2 : ℝ) * t ^ 2 / 4))
  have hm : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hm2 : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
  have hden_ge : 4 * ((k : ℝ) + 1) ^ 3 ≤
      ((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2) := by nlinarith
  have hm3 : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  have hbound : (1 / 2 : ℝ) * t ^ 2 /
      (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2)) ≤
      ((1 / 2 : ℝ) * t ^ 2 / 4) * (1 / (((k : ℝ) + 1) ^ 3)) := by
    have hRHS : ((1 / 2 : ℝ) * t ^ 2 / 4) * (1 / (((k : ℝ) + 1) ^ 3)) =
        ((1 / 2 : ℝ) * t ^ 2) / (4 * (((k : ℝ) + 1) ^ 3)) := by
      field_simp <;> ring
    rw [hRHS, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ (1 / 2) * t ^ 2)
  exact hbound

private lemma triv_majorant_tsum_le_m4w7z (t : ℝ) (ht : 1 ≤ t) :
    (∑' k : ℕ,
      (1 / 2 : ℝ) * t ^ 2 /
        (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2))) ≤
      (1 / 2 : ℝ) * Real.log t + 2 := by
  set F : ℕ → ℝ := fun k =>
    t ^ 2 / (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2)) with hF
  have hF_summ : Summable F := by
    have h := triv_majorant_summable_m4w7z t
    have h2 := h.mul_left (2 : ℝ)
    refine h2.congr (fun k => ?_)
    dsimp only [F]
    field_simp <;> ring
  set N : ℕ := ⌊t⌋₊ + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have ht_le_N : t < (N : ℝ) := by
    rw [hN]
    push_cast
    exact Nat.lt_floor_add_one t
  have hN_le_t1 : (N : ℝ) ≤ t + 1 := by
    rw [hN]
    push_cast
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    linarith
  have hsplit := hF_summ.sum_add_tsum_nat_add N
  have hfirst : ∑ k ∈ Finset.range N, F k ≤ 1 + Real.log t + 1 := by
    have hle : ∀ k ∈ Finset.range N, F k ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k hk
      dsimp only [F]
      have hm : 0 < ((k : ℝ) + 1) := by positivity
      have ht2pos : 0 < t ^ 2 := by nlinarith
      have hden : ((k : ℝ) + 1) * t ^ 2 ≤
          ((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2) := by
        have : (0 : ℝ) ≤ 4 * ((k : ℝ) + 1) ^ 2 := by positivity
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ∑ k ∈ Finset.range N, F k
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) :=
          Finset.sum_le_sum hle
      _ = (harmonic N : ℝ) := sum_range_inv_succ_eq_harmonic_m4w7z N
      _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (t + 1) := by
          have hNpos' : (0 : ℝ) < N := hNpos
          gcongr
      _ ≤ 1 + (1 + Real.log t) := by
          have htpos : 0 < t := by linarith
          have hlog : Real.log (t + 1) ≤ Real.log (2 * t) := by
            apply Real.log_le_log (by linarith) (by linarith)
          rw [Real.log_mul (by norm_num) htpos.ne'] at hlog
          have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
          linarith
      _ = 1 + Real.log t + 1 := by ring
  have htail : ∑' k : ℕ, F (k + N) ≤ 1 / 8 := by
    have hmaj : ∀ k : ℕ, F (k + N) ≤
        (t ^ 2 / 4) * (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
      intro k
      set a : ℝ := ((k + N + 1 : ℕ) : ℝ) with ha
      have hapos : 0 < a := by rw [ha]; positivity
      have hmcast : ((k + N : ℕ) : ℝ) + 1 = a := by rw [ha]; push_cast; ring
      have hneg : a ^ (-(3 : ℝ)) = 1 / (a ^ 3) := by
        have h1 : a ^ (-(3 : ℝ)) = (a ^ 3)⁻¹ := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hapos.le, Real.rpow_natCast]
        rw [h1]
        exact (one_div (a ^ 3)).symm
      dsimp only [F]
      rw [hmcast, hneg]
      have hden_ge : 4 * a ^ 3 ≤ a * (t ^ 2 + 4 * a ^ 2) := by
        have ha2 : 0 ≤ a ^ 2 := by positivity
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      have hRHS : (t ^ 2 / 4) * (1 / (a ^ 3)) = t ^ 2 / (4 * a ^ 3) := by
        field_simp <;> ring
      rw [hRHS, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left hden_ge (sq_nonneg t)
    have hmaj_summ : Summable (fun k : ℕ =>
        (t ^ 2 / 4) * (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))) := by
      have hshift : Summable (fun k : ℕ =>
          (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))) := by
        have hpow : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 3)) :=
          (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
        have hshift2 : Summable (fun k : ℕ =>
            (1 : ℝ) / ((((k + N + 1 : ℕ)) : ℝ) ^ 3)) := by
          have h := (summable_nat_add_iff (N + 1)).mpr hpow
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using h
        refine hshift2.congr (fun k => ?_)
        have hm : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
        have h1 : (((k + N + 1 : ℕ) : ℝ)) ^ (-(3 : ℝ)) =
            ((((k + N + 1 : ℕ) : ℝ)) ^ 3)⁻¹ := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hm.le, Real.rpow_natCast]
        rw [h1]
        exact one_div ((((k + N + 1 : ℕ) : ℝ)) ^ 3)
      exact hshift.mul_left (t ^ 2 / 4)
    have hFshift_summ : Summable (fun k : ℕ => F (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k => by dsimp [F]; positivity)
        (fun k => hmaj k) hmaj_summ
    have htail1 : ∑' k : ℕ, F (k + N) ≤
        ∑' k : ℕ, (t ^ 2 / 4) * (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
      hFshift_summ.tsum_le_tsum hmaj hmaj_summ
    have htail2 : ∑' k : ℕ, (t ^ 2 / 4) *
        (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) =
        (t ^ 2 / 4) * ∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
      tsum_mul_left
    have htail3 : ∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) ≤
        ((N : ℝ) ^ (1 - 3 : ℝ)) / (3 - 1) := by
      have := tsum_shifted_rpow_neg_le_m4w7z N hN1 (p := 3) (by norm_num)
      exact this
    have hnorm : ((N : ℝ) ^ (1 - 3 : ℝ)) / (3 - 1) = 1 / (2 * (N : ℝ) ^ 2) := by
      rw [show (1 - 3 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hNpos.le, Real.rpow_two]
      norm_num
      field_simp [hNpos.ne'] <;> ring
    have htail4 : (t ^ 2 / 4) * (1 / (2 * (N : ℝ) ^ 2)) ≤ 1 / 8 := by
      have ht2 : 0 < t ^ 2 := by nlinarith
      have hN2 : t ^ 2 < (N : ℝ) ^ 2 := by
        have h1 : 0 < (N : ℝ) := hNpos
        nlinarith
      rw [mul_one_div]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 8)]
      nlinarith
    calc ∑' k : ℕ, F (k + N)
        ≤ (t ^ 2 / 4) * ∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
          rw [← htail2]; exact htail1
      _ ≤ (t ^ 2 / 4) * (((N : ℝ) ^ (1 - 3 : ℝ)) / (3 - 1)) := by
          apply mul_le_mul_of_nonneg_left htail3 (by positivity)
      _ = (t ^ 2 / 4) * (1 / (2 * (N : ℝ) ^ 2)) := by rw [hnorm]
      _ ≤ 1 / 8 := htail4
  have hF_bound : (∑' k : ℕ, F k) ≤ Real.log t + 3 := by
    have h := hsplit
    -- h : sum range N + tsum shift = tsum
    have hsum_eq : (∑' k : ℕ, F k) =
        (∑ k ∈ Finset.range N, F k) + ∑' k : ℕ, F (k + N) := by
      linarith [h]
    rw [hsum_eq]
    linarith
  have hhalf : (∑' k : ℕ,
      (1 / 2 : ℝ) * t ^ 2 /
        (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2))) =
      (1 / 2 : ℝ) * (∑' k : ℕ, F k) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [F]
    ring
  rw [hhalf]
  linarith [hF_bound]

private lemma trivsum_neg_re_le_m4w7z (t : ℝ) (ht : 1 ≤ t) :
    - Complex.re ((((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) *
      (∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          (1 / (((2 : ℂ) + t * Complex.I) + 2 * ((k : ℂ) + 1)))))
      ≤ (1 / 2 : ℝ) * Real.log t + 2 := by
  set s : ℂ := (2 : ℂ) + t * Complex.I with hs
  let W : ℕ → ℂ := fun k =>
    (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
      (1 / (s + 2 * ((k : ℂ) + 1)))
  have hW_summ : Summable W := by
    have hbase := summable_inv_triv_m4w7z
    refine Summable.of_norm_bounded
      (g := fun k : ℕ =>
        1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)
      hbase (fun k => ?_)
    have hden : ‖s + 2 * ((k : ℂ) + 1)‖ ≥ 1 := by
      have h1 : |(s + 2 * ((k : ℂ) + 1)).im| ≤ ‖s + 2 * ((k : ℂ) + 1)‖ :=
        Complex.abs_im_le_norm _
      have him : (s + 2 * ((k : ℂ) + 1)).im = t := by simp [s]
      rw [him, abs_of_pos (by linarith : 0 < t)] at h1
      linarith
    have hdenpos : 0 < ‖s + 2 * ((k : ℂ) + 1)‖ := by linarith
    dsimp only [W]
    rw [norm_mul, norm_div, norm_one, norm_div, norm_one]
    have hbase_nonneg : (0 : ℝ) ≤
        1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by positivity
    have hinvle : 1 / ‖s + 2 * ((k : ℂ) + 1)‖ ≤ 1 := by
      rw [div_le_one hdenpos]
      exact hden
    nlinarith [mul_le_mul_of_nonneg_left hinvle hbase_nonneg]
  have hmul_summ : Summable (fun k : ℕ => (s * (s + 1)) * W k) :=
    hW_summ.mul_left (s * (s + 1))
  have hstep : (s * (s + 1)) * (∑' k : ℕ, W k) =
      ∑' k : ℕ, (s * (s + 1)) * W k := (tsum_mul_left).symm
  have hre_tsum : Complex.re ((s * (s + 1)) * (∑' k : ℕ, W k)) =
      ∑' k : ℕ, Complex.re ((s * (s + 1)) * W k) := by
    rw [hstep]
    exact Complex.re_tsum hmul_summ
  change - Complex.re ((s * (s + 1)) * (∑' k : ℕ, W k)) ≤
    (1 / 2 : ℝ) * Real.log t + 2
  rw [hre_tsum]
  have hre_summ : Summable (fun k : ℕ =>
      Complex.re ((s * (s + 1)) * W k)) :=
    (Complex.hasSum_re hmul_summ.hasSum).summable
  have hbound_summ : Summable (fun k : ℕ =>
      (1 / 2 : ℝ) * t ^ 2 /
        (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2))) :=
    triv_majorant_summable_m4w7z t
  have hterm_le : ∀ k : ℕ,
      -Complex.re ((s * (s + 1)) * W k) ≤
        (1 / 2 : ℝ) * t ^ 2 /
          (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have := triv_term_bound_m4w7z k t ht
    simpa [s, W] using this
  calc - (∑' k : ℕ, Complex.re ((s * (s + 1)) * W k))
      = ∑' k : ℕ, -Complex.re ((s * (s + 1)) * W k) := by rw [tsum_neg]
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * t ^ 2 /
          (((k : ℝ) + 1) * (t ^ 2 + 4 * ((k : ℝ) + 1) ^ 2)) :=
        hre_summ.neg.tsum_le_tsum hterm_le hbound_summ
    _ ≤ (1 / 2 : ℝ) * Real.log t + 2 := triv_majorant_tsum_le_m4w7z t ht

private lemma re_s_rat_term_le_three_m4w7z (t : ℝ) (ht : (100 : ℝ) ≤ |t|) :
    Complex.re ((((2 : ℂ) + t * Complex.I) * (((2 : ℂ) + t * Complex.I) + 1)) /
      (2 * (((2 : ℂ) + t * Complex.I) - 1))) ≤ (21 / 10 : ℝ) := by
  have hnsq : Complex.normSq (2 * (((2 : ℂ) + t * Complex.I) - 1)) =
      4 * (1 + t ^ 2) := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.div_re, hnsq]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hD : 0 < 4 * (1 + t ^ 2) := by positivity
  rw [← add_div, div_le_iff₀ hD]
  ring_nf
  have ht2 : (10000 : ℝ) ≤ t ^ 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) ht 2
    norm_num at hpow
    exact hpow
  nlinarith [ht2]

private lemma re_inv_shift_m4w7z (t γ : ℝ) :
    Complex.re (1 / (((2 : ℂ) + t * Complex.I) -
      (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I))) =
      (3 / 2) / (9 / 4 + (t - γ) ^ 2) := by
  have hz : ((2 : ℂ) + t * Complex.I) -
      (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) =
      (((3 / 2 : ℝ) : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz]
  simp only [one_div, Complex.inv_re, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

private lemma zall_gT_re_value_m4w7z (hRH : RiemannHypothesis) (t : ℝ)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    Complex.re ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
        1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (3 / 4) *
        (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2) +
          1 / (9 / 4 + (t + (ρ : ℂ).im) ^ 2)) := by
  have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
  set γ : ℝ := (ρ : ℂ).im with hγ
  have hρval : (ρ : ℂ) = ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (ρ : ℂ), hre, hγ]
  have hden1 : ((2 : ℂ) + t * Complex.I) - (ρ : ℂ) =
      ((2 : ℂ) + t * Complex.I) - (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by
    rw [hρval]
  have h1ρval : 1 - (ρ : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + (((-γ : ℝ) : ℂ) * Complex.I) := by
    rw [hρval]
    push_cast
    ring
  have hden2 : ((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ)) =
      ((2 : ℂ) + t * Complex.I) -
        (((1 / 2 : ℝ) : ℂ) + (((-γ : ℝ) : ℂ) * Complex.I)) := by
    rw [h1ρval]
  have hA : Complex.re (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ))) =
      (3 / 2) / (9 / 4 + (t - γ) ^ 2) := by
    rw [hden1]
    exact re_inv_shift_m4w7z t γ
  have hB : Complex.re (1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ)))) =
      (3 / 2) / (9 / 4 + (t + γ) ^ 2) := by
    rw [hden2]
    have h := re_inv_shift_m4w7z t (-γ)
    simpa [sub_neg_eq_add] using h
  have hcoef : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) =
      (((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcoef, Complex.re_ofReal_mul]
  have hsum : Complex.re (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
      1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ)))) =
      (3 / 2) / (9 / 4 + (t - γ) ^ 2) +
        (3 / 2) / (9 / 4 + (t + γ) ^ 2) := by
    simp only [Complex.add_re, hA, hB]
  rw [hsum]
  rw [hγ]
  ring

private lemma zall_kernel94_eq_re_T_m4w7z (hRH : RiemannHypothesis) (t : ℝ) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) =
      (2 / 3 : ℝ) * Complex.re (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) := by
  let U : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (9 / 4 + (t - (ρ : ℂ).im) ^ 2)
  let V : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (9 / 4 + (t + (ρ : ℂ).im) ^ 2)
  have hUs : Summable U :=
    zeroKernel_summable_m4w7z hRH (9 / 4 : ℝ) t (by norm_num)
  have hVs : Summable V := by
    let e : LeanLab.PNTPort.ExplicitPsi1.Zall ≃ LeanLab.PNTPort.ExplicitPsi1.Zall :=
      { toFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
        invFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
        left_inv := by intro ρ; apply Subtype.ext; change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ); ring
        right_inv := by intro ρ; apply Subtype.ext; change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ); ring }
    have hcomp : Summable (fun ρ => U (e ρ)) := by
      simpa [Function.comp_def] using (e.summable_iff.mpr hUs)
    refine hcomp.congr (fun ρ => ?_)
    have hord := zall_one_sub_ord_m4w7z hRH ρ
    change (analyticOrderNatAt riemannZeta (1 - (ρ : ℂ)) : ℝ) /
        (9 / 4 + (t - (1 - (ρ : ℂ)).im) ^ 2) =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (9 / 4 + (t + (ρ : ℂ).im) ^ 2)
    rw [hord]
    simp only [Complex.sub_im, Complex.one_im, zero_sub, sub_neg_eq_add]
  have hre_tsum : Complex.re (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        Complex.re ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) :=
    Complex.re_tsum (zall_gT_summable_m4w7z hRH t)
  rw [hre_tsum]
  have hval_tsum : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        Complex.re ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ)))))) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (3 / 4) *
          (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2) +
            1 / (9 / 4 + (t + (ρ : ℂ).im) ^ 2))) :=
    tsum_congr (fun ρ => zall_gT_re_value_m4w7z hRH t ρ)
  rw [hval_tsum]
  let W : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (3 / 4) *
      (1 / (9 / 4 + (t - (ρ : ℂ).im) ^ 2) +
        1 / (9 / 4 + (t + (ρ : ℂ).im) ^ 2))
  have hW_summ : Summable W := by
    refine Summable.of_nonneg_of_le (fun ρ => by dsimp [W]; positivity) (fun ρ => ?_)
      ((hUs.add hVs).mul_left (3 / 4))
    dsimp only [W, U, V]
    apply le_of_eq
    ring
  have hsum_eq : (∑' ρ, W ρ) =
      (3 / 4) * ((∑' ρ, U ρ) + (∑' ρ, V ρ)) := by
    rw [← hUs.tsum_add hVs, ← tsum_mul_left]
    apply tsum_congr
    intro ρ
    dsimp only [W, U, V]
    ring
  have hVU : (∑' ρ, V ρ) = (∑' ρ, U ρ) := by
    let e : LeanLab.PNTPort.ExplicitPsi1.Zall ≃ LeanLab.PNTPort.ExplicitPsi1.Zall :=
      { toFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
        invFun := fun ρ => ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩
        left_inv := by intro ρ; apply Subtype.ext; change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ); ring
        right_inv := by intro ρ; apply Subtype.ext; change 1 - (1 - (ρ : ℂ)) = (ρ : ℂ); ring }
    have hcomp : (fun ρ => U (e ρ)) = V := by
      funext ρ
      have hord := zall_one_sub_ord_m4w7z hRH ρ
      change (analyticOrderNatAt riemannZeta (1 - (ρ : ℂ)) : ℝ) /
          (9 / 4 + (t - (1 - (ρ : ℂ)).im) ^ 2) =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (9 / 4 + (t + (ρ : ℂ).im) ^ 2)
      rw [hord]
      simp only [Complex.sub_im, Complex.one_im, zero_sub, sub_neg_eq_add]
    calc (∑' ρ, V ρ) = ∑' ρ, U (e ρ) := by rw [hcomp]
      _ = ∑' ρ, U ρ := e.tsum_eq U
  rw [hsum_eq, hVU]
  ring

private lemma logDeriv_zeta_two_real_m4w7z :
    (deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).im = 0 := by
  have hconj := logDerivZeta_conj (2 : ℂ)
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    apply Complex.ext <;> simp
  rw [h2] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

private lemma deriv_zeta_neg_one_eq_m4w7z :
    deriv riemannZeta (-1) / riemannZeta (-1) =
      (((Real.log (2 * Real.pi) - 1 + Real.eulerMascheroniConstant -
        (deriv riemannZeta 2 / riemannZeta 2).re : ℝ) : ℂ)) := by
  rw [LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_zeta_neg_one]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) =
      ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log (by positivity)).symm
  have him2 : (deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).im = 0 :=
    logDeriv_zeta_two_real_m4w7z
  have h2cast : deriv riemannZeta 2 / riemannZeta 2 =
      Complex.ofReal ((deriv riemannZeta 2 / riemannZeta 2).re) := by
    apply Complex.ext
    · simp
    · simp [him2]
  conv_lhs => rw [hlog, h2cast]
  push_cast
  ring

private lemma re_deriv_neg_one_mul_s_le_m4w7z (t : ℝ) :
    Complex.re ((deriv riemannZeta (-1) / riemannZeta (-1)) *
      ((2 : ℂ) + t * Complex.I)) ≤ (26 / 5 : ℝ) := by
  have hval := deriv_zeta_neg_one_eq_m4w7z
  rw [hval, Complex.re_ofReal_mul]
  have hre : (((2 : ℂ) + t * Complex.I)).re = 2 := by simp
  rw [hre]
  have hlog := log_two_pi_bounds_m4w7z
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hnorm := norm_logDeriv_zeta_two_le_m4w7z
  have hD2ge : -(0.97 : ℝ) ≤ (deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re := by
    have h1 : |(deriv riemannZeta 2 / riemannZeta 2).re| ≤
        ‖deriv riemannZeta 2 / riemannZeta 2‖ := Complex.abs_re_le_norm _
    have h2 : |(deriv riemannZeta 2 / riemannZeta 2).re| ≤ 0.97 := h1.trans hnorm
    exact (abs_le.mp h2).1
  have hc1 : Real.log (2 * Real.pi) - 1 + Real.eulerMascheroniConstant -
      (deriv riemannZeta 2 / riemannZeta 2).re ≤ (13 / 5 : ℝ) := by
    linarith [hlog.2, hγ, hD2ge]
  nlinarith

private lemma re_neg_one_mul_log_two_pi_le_m4w7z (t : ℝ) :
    Complex.re (-(((2 : ℂ) + t * Complex.I) + 1) *
      (Real.log (2 * Real.pi) : ℂ)) ≤ -(27 / 5 : ℝ) := by
  have hlog := log_two_pi_bounds_m4w7z
  have hreq : Complex.re (-(((2 : ℂ) + t * Complex.I) + 1) *
      (Real.log (2 * Real.pi) : ℂ)) = -3 * Real.log (2 * Real.pi) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hreq]
  linarith [hlog.1]

private lemma norm_logDeriv_two_add_it_le_m4w7z (t : ℝ) :
    ‖deriv riemannZeta ((2 : ℂ) + t * Complex.I) /
      riemannZeta ((2 : ℂ) + t * Complex.I)‖ ≤ 0.97 := by
  set s : ℂ := (2 : ℂ) + t * Complex.I with hs
  have hsre : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have e : deriv riemannZeta s / riemannZeta s =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [hL]; ring
  rw [e, norm_neg]
  have hb : ∀ n : ℕ,
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ ≤
        Real.log n / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        have := Real.log_nonneg this
        positivity
    · have hre : s.re = 2 := hsre
      rw [hre, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 by norm_cast]
      gcongr
      exact ArithmeticFunction.vonMangoldt_le_log
  have hsum : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb summable_log_div_sq_m4w7z
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      ≤ ∑' n : ℕ,
          ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 :=
        hsum.tsum_le_tsum hb summable_log_div_sq_m4w7z
    _ ≤ 0.97 := by
        refine Real.tsum_le_of_sum_range_le (c := 0.97) (fun n => ?_)
          (fun M => sum_range_log_div_sq_le_m4w7z M)
        rcases Nat.eq_zero_or_pos n with rfl | h
        · simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          have := Real.log_nonneg this
          positivity

private lemma re_logDeriv_two_nonpos_m4w7z :
    (deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re ≤ 0 := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (2 : ℂ)) (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  have hD : deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ) =
      - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) := by
    rw [hL]; ring
  rw [hD, Complex.neg_re]
  have hLre_nonneg :
      0 ≤ (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ)).re := by
    have hsum : Summable (fun n : ℕ =>
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) n) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    rw [LSeries, Complex.re_tsum hsum]
    apply tsum_nonneg
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hnposNat : 0 < n := Nat.pos_of_ne_zero hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
      have hden : ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        rw [pow_two, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        rw [pow_two]
      have hterm : LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) n =
          (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn, hden, ← Complex.ofReal_div]
      rw [hterm, Complex.ofReal_re]
      apply div_nonneg
      · simpa using ArithmeticFunction.vonMangoldt_nonneg (n := n)
      · positivity
  linarith

private lemma triv_tsum_re_le_one_m4w7z :
    Complex.re (∑' k : ℕ,
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)))) ≤ 1 := by
  let D : ℕ → ℂ := fun k =>
    (-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)
  let F : ℕ → ℂ := fun k => 1 / D k
  have hDcast : ∀ k : ℕ,
      D k = (((2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
    intro k
    dsimp only [D]
    push_cast
    ring
  have hDnorm : ∀ k : ℕ,
      ‖D k‖ = (2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) := by
    intro k
    rw [hDcast k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    positivity
  have hsum_norm : Summable (fun k : ℕ => ‖F k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      summable_inv_triv_m4w7z
    dsimp only [F]
    rw [norm_div, norm_one, hDnorm k]
  have hsumF : Summable F := Summable.of_norm hsum_norm
  have hEq : (∑' k : ℕ,
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)))) =
      ∑' k : ℕ, F k := by rfl
  rw [hEq, Complex.re_tsum hsumF]
  refine Real.tsum_le_of_sum_range_le (fun k => ?_) (fun N => ?_)
  · dsimp only [F]
    have hRpos : (0 : ℝ) < (2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) := by positivity
    have hre : Complex.re (1 / D k) = 1 / ((2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1)) := by
      rw [hDcast k]
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]
    positivity
  · have hsum_le : ∑ k ∈ Finset.range N, Complex.re (F k) ≤
        ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      dsimp only [F]
      have hRpos : (0 : ℝ) < (2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) := by positivity
      have hre : Complex.re (1 / D k) =
          1 / ((2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1)) := by
        rw [hDcast k]
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hden_ge : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤
          (2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden_ge
    have htele : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
          have hN2 : ((N : ℝ) + 2) ≠ 0 := by positivity
          rw [show ((N.succ : ℕ) : ℝ) + 1 = (N : ℝ) + 2 by push_cast; ring]
          field_simp [hN1, hN2] <;> ring
    have hNnonneg : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    calc ∑ k ∈ Finset.range N, Complex.re (F k)
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := hsum_le
      _ = 1 - 1 / ((N : ℝ) + 1) := htele N
      _ ≤ 1 := by linarith

private lemma zall_tsum_inv_eq_A_sub_B_m4w7z (hRH : RiemannHypothesis) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) =
    (((∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) -
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
          (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) : ℝ) : ℂ) := by
  let W : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
  have hWs : Summable W := by
    refine Summable.of_norm_bounded (g := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
      LeanLab.PNTPort.ExplicitPsi1.summable_hw (fun ρ => ?_)
    dsimp only [W]
    rw [norm_div, Complex.norm_natCast, LeanLab.PNTPort.ExplicitPsi1.hw]
  have hsym := zall_symavg_tsum_eq_m4w7z hRH hWs
  let gA : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))
  let gB : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))
  have hpoint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (W ρ + W ⟨1 - (ρ : ℂ), zall_one_sub_mem_m4w7z hRH ρ⟩) / 2 = gA ρ - gB ρ := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hm := zall_one_sub_ord_m4w7z hRH ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      have hlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
      linarith
    have h1ρ : 1 - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hre] at h
      norm_num at h
    have h2ρ : 2 - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.re_ofNat, Complex.zero_re, hre] at h
      norm_num at h
    have h2eq : (1 - (ρ : ℂ)) + 1 = 2 - (ρ : ℂ) := by ring
    change (((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) +
      ((analyticOrderNatAt riemannZeta (1 - (ρ : ℂ)) : ℂ) /
        ((1 - (ρ : ℂ)) * ((1 - (ρ : ℂ)) + 1)))) / 2 =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ))) -
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))
    rw [hm, h2eq]
    field_simp [hρ0, hρ1, h1ρ, h2ρ] <;> ring
  change (∑' ρ, W ρ) = _
  rw [hsym, tsum_congr hpoint]
  have hAs : Summable gA := zall_gA_summable_m4w7z hRH
  have hBs : Summable gB := zall_gB_summable_m4w7z hRH
  rw [hAs.tsum_sub hBs]
  rw [zall_gA_tsum_eq_real_m4w7z hRH, zall_gB_tsum_eq_real_m4w7z hRH]
  rw [← Complex.ofReal_sub]

private lemma cont_cpow_pos_m4w7z (a : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ a) (Set.Ioi (0 : ℝ)) := by
  refine Complex.continuous_ofReal.continuousOn.cpow_const ?_
  intro x hx
  exact Complex.ofReal_mem_slitPlane.mpr hx

private lemma zall_tendsto_tsum_inv_m4w7z (hRH : RiemannHypothesis) :
    Filter.Tendsto (fun x : ℝ => ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ))
      (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2))
      (nhds (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      5 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
    (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left 5) ?_ ?_
  · intro ρ
    have hcont : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (ρ : ℂ)) (1 : ℝ) :=
      (cont_cpow_pos_m4w7z (ρ : ℂ)).continuousAt (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
    have hlim1 : Filter.Tendsto (fun x : ℝ => ((x : ℂ) ^ (ρ : ℂ)) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1)))
        (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2))
        (nhds (1 / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
      have hmono : Filter.Tendsto (fun x : ℝ => (x : ℂ) ^ (ρ : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2))
          (nhds (((1 : ℝ) : ℂ) ^ (ρ : ℂ))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h := hmono.div_const ((ρ : ℂ) * ((ρ : ℂ) + 1))
      simpa [Complex.one_cpow] using h
    have h := hlim1.const_mul (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ)
    simpa [LeanLab.PNTPort.ExplicitPsi1.zterm, div_eq_mul_inv, mul_assoc] using h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro ρ
    have hx1 : (1 : ℝ) < x := hx.1
    have hx2 : x ≤ 2 := hx.2.le
    have hxpos : 0 < x := by linarith
    have hz := LeanLab.PNTPort.ExplicitPsi1.norm_zterm_le hxpos ρ.2
    have hpow : x ^ (2 : ℝ) ≤ 4 := by
      have h := pow_le_pow_left₀ hxpos.le hx2 2
      norm_num [pow_two] at h ⊢
      nlinarith
    have hneghalf : x ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
    have hXb : LeanLab.PNTPort.ExplicitPsi1.Xb x ≤ 5 := by
      unfold LeanLab.PNTPort.ExplicitPsi1.Xb
      linarith
    exact hz.trans (mul_le_mul_of_nonneg_right hXb
      (LeanLab.PNTPort.ExplicitPsi1.hw_nonneg _))

private lemma triv_tendsto_tsum_inv_m4w7z :
    Filter.Tendsto (fun x : ℝ => ∑' k : ℕ,
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k)
      (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2))
      (nhds (∑' k : ℕ,
        1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)))) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ =>
      1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)
    summable_inv_triv_m4w7z ?_ ?_
  · intro k
    set ρk : ℂ := -2 * ((k : ℂ) + 1) with hρk
    set D : ℂ := (-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1) with hD
    have hfun : (fun x : ℝ => LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) =
        fun x : ℝ => (x : ℂ) ^ ρk / D := by
      funext x
      unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
      rw [hρk, hD]
      ring
    rw [hfun]
    have hcont : ContinuousAt (fun x : ℝ => (x : ℂ) ^ ρk) (1 : ℝ) :=
      (cont_cpow_pos_m4w7z ρk).continuousAt (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
    have hmono : Filter.Tendsto (fun x : ℝ => (x : ℂ) ^ ρk)
        (nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2))
        (nhds (((1 : ℝ) : ℂ) ^ ρk)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h := hmono.div_const D
    have htarget : (1 : ℂ) ^ ρk / D = 1 / D := by rw [Complex.one_cpow]
    simpa [htarget] using h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro k
    set ρk : ℂ := -2 * ((k : ℂ) + 1) with hρk
    set D : ℂ := (-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1) with hD
    have hx1 : (1 : ℝ) < x := hx.1
    have hxpos : 0 < x := by linarith
    have hfun : LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k = (x : ℂ) ^ ρk / D := by
      unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
      rw [hρk, hD]
      ring
    rw [hfun, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hρkre : ρk.re = -2 * ((k : ℝ) + 1) := by
      rw [hρk]
      simp
    rw [hρkre]
    have hexp : -2 * ((k : ℝ) + 1) ≤ 0 := by
      have hk := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hpow_le : x ^ (-2 * ((k : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1.le hexp
    exact div_le_div_of_nonneg_right hpow_le (norm_nonneg _)

private lemma zall_tsum_inv_add_triv_eq_m4w7z (hRH : RiemannHypothesis) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) +
      (∑' k : ℕ,
        1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) =
      1 / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        deriv riemannZeta (-1) / riemannZeta (-1) := by
  let Z0 : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
  let K0 : ℂ := ∑' k : ℕ,
    1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))
  let F : Filter ℝ := nhdsWithin (1 : ℝ) (Set.Ioo (1 : ℝ) 2)
  have hZlim : Filter.Tendsto (fun x : ℝ => ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) F (nhds Z0) :=
    zall_tendsto_tsum_inv_m4w7z hRH
  have hKlim : Filter.Tendsto (fun x : ℝ => ∑' k : ℕ,
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) F (nhds K0) :=
    triv_tendsto_tsum_inv_m4w7z
  have hsumlim : Filter.Tendsto (fun x : ℝ =>
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) +
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k))
      F (nhds (Z0 + K0)) := hZlim.add hKlim
  have hformula : ∀ x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 →
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) +
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) =
      (x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx.1
    have hx2 : x < 2 := hx.2
    have hxpos : 0 < x := by linarith
    have hterm : ∀ n : ℕ,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ) = 0 := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hv : ArithmeticFunction.vonMangoldt 0 = 0 := by
          rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
        simp [hv]
      · rcases eq_or_ne n 1 with rfl | hn1
        · have hv : ArithmeticFunction.vonMangoldt 1 = 0 := by
            rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_one]
          simp [hv]
        · have hn2 : 2 ≤ n := by omega
          have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have hgt : (1 : ℝ) < (n : ℝ) / x := by
            rw [lt_div_iff₀ hxpos]
            linarith
          have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hgt.le
          rw [hw]; simp
    have hts : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) = 0 := by
      calc (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ))
          = ∑' n : ℕ, (0 : ℂ) := tsum_congr hterm
        _ = 0 := tsum_zero
    have hf := LeanLab.PNTPort.ExplicitPsi1.Trivial.explicit_formula_psi1_trivial hx1
    rw [hts] at hf
    linear_combination hf
  have hRcont : ContinuousAt (fun x : ℝ => (x : ℂ) / 2 -
      deriv riemannZeta 0 / riemannZeta 0 +
      (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) (1 : ℝ) := by
    have hxcont : ContinuousAt (fun x : ℝ => (x : ℂ)) (1 : ℝ) :=
      Complex.continuous_ofReal.continuousAt
    have hinvcont : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-1 : ℂ)) (1 : ℝ) :=
      (cont_cpow_pos_m4w7z (-1)).continuousAt (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
    exact ((hxcont.div_const 2).sub_const _).add (continuousAt_const.mul hinvcont)
  have hRlim : Filter.Tendsto (fun x : ℝ => (x : ℂ) / 2 -
      deriv riemannZeta 0 / riemannZeta 0 +
      (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ))
      F (nhds ((1 : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (1 : ℂ) ^ (-1 : ℂ))) :=
    hRcont.tendsto.mono_left nhdsWithin_le_nhds
  have hevent : Filter.EventuallyEq F
      (fun x : ℝ =>
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) +
        (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k))
      (fun x : ℝ => (x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hformula x hx
  haveI : F.NeBot := by
    dsimp only [F]
    exact left_nhdsWithin_Ioo_neBot (by norm_num : (1 : ℝ) < 2)
  have hEq := tendsto_nhds_unique hsumlim (Filter.Tendsto.congr' hevent.symm hRlim)
  simpa [Z0, K0, Complex.one_cpow] using hEq

private lemma zall_A_sub_B_ge_neg_one_m4w7z (hRH : RiemannHypothesis) :
    (-1 : ℝ) ≤
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) -
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
          (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) := by
  let A : ℝ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (2 * (1 / 4 + (ρ : ℂ).im ^ 2))
  let B : ℝ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) / (2 * (9 / 4 + (ρ : ℂ).im ^ 2))
  change (-1 : ℝ) ≤ A - B
  have hZeq := zall_tsum_inv_eq_A_sub_B_m4w7z hRH
  change (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) = ((A - B : ℝ) : ℂ) at hZeq
  have hcomb := zall_tsum_inv_add_triv_eq_m4w7z hRH
  have hre := congrArg Complex.re hcomb
  rw [Complex.add_re, hZeq, Complex.ofReal_re] at hre
  rw [deriv_zeta_zero_eq_log2pi_m4w7z, deriv_zeta_neg_one_eq_m4w7z] at hre
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
  rw [show Complex.re (1 / 2 : ℂ) = (1 / 2 : ℝ) by norm_num] at hre
  have hKle := triv_tsum_re_le_one_m4w7z
  have hD2nonpos := re_logDeriv_two_nonpos_m4w7z
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  linarith

private lemma zall_neg_threeA_add_twoB_le_three_m4w7z (hRH : RiemannHypothesis) :
    - (3 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) -
        2 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
            (2 * (9 / 4 + (ρ : ℂ).im ^ 2)))) ≤ 3 := by
  let A : ℝ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (2 * (1 / 4 + (ρ : ℂ).im ^ 2))
  let B : ℝ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) / (2 * (9 / 4 + (ρ : ℂ).im ^ 2))
  change - (3 * A - 2 * B) ≤ 3
  have hAminusB := zall_A_sub_B_ge_neg_one_m4w7z hRH
  change (-1 : ℝ) ≤ A - B at hAminusB
  have hB0 : 0 ≤ B := by
    apply tsum_nonneg
    intro ρ
    have hm := Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta (ρ : ℂ))
    positivity
  linarith

private lemma T_avg_upper_bound_m4w7z (hRH : RiemannHypothesis) (t : ℝ) (ht : 10000 ≤ t) :
    Complex.re (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
          1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) ≤
      (1 / 2 : ℝ) * Real.log t + 8 := by
  let s : ℂ := (2 : ℂ) + t * Complex.I
  let T : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (s - (ρ : ℂ)) + 1 / (s - (1 - (ρ : ℂ))))
  let A : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / (ρ : ℂ) + 1 / (1 - (ρ : ℂ)))
  let B : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
      (1 / ((ρ : ℂ) + 1) + 1 / ((1 - (ρ : ℂ)) + 1))
  let TrivC : ℂ := ∑' k : ℕ,
    (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
      (1 / (s + 2 * ((k : ℂ) + 1)))
  let Wzero : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1) * (s - (ρ : ℂ)))
  let Rcomp : ℂ := 1 / (2 * (s - 1)) -
    (Real.log (2 * Real.pi) : ℂ) / s +
      (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1)
  change Complex.re T ≤ (1 / 2 : ℝ) * Real.log t + 8
  have hsre : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; norm_num
  have hsne : s ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [s] at hre
  have hs1ne : s + 1 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [s] at hre; norm_num at hre
  have hsminus1ne : s - 1 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [s] at hre; norm_num at hre
  have hTs : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
        (1 / (s - (ρ : ℂ)) + 1 / (s - (1 - (ρ : ℂ))))) := by
    simpa [s] using zall_gT_summable_m4w7z hRH t
  have hdecomp : Wzero = A / s - B / (s + 1) + T / (s * (s + 1)) := by
    simpa [Wzero, A, B, T, s] using wZero_decomp_m4w7z hRH t
  have hint := integrated_identity_m4w7z (s := s) hs
  have hZeq : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ)))) = Wzero := by
    apply tsum_congr
    intro ρ
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      linarith [ρ.2.2]
    have hsdiff : s - (ρ : ℂ) ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re, hreρ] at h
      simp [s] at h
      norm_num at h
    field_simp [hρ0, hρ1, hsdiff] <;> ring
  have hTrivEq : (∑' k : ℕ,
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (1 / (s - (-(2 * ((k : ℂ) + 1)))))) = TrivC := by
    apply tsum_congr
    intro k
    rw [show s - (-(2 * ((k : ℂ) + 1))) = s + 2 * ((k : ℂ) + 1) by ring]
  have hint' : -deriv riemannZeta s / riemannZeta s / (s * (s + 1)) =
      Rcomp - Wzero - TrivC := by
    rw [hint]
    dsimp only [Rcomp]
    rw [hZeq, hTrivEq]
  have hDdiv : (deriv riemannZeta s / riemannZeta s) / (s * (s + 1)) =
      -(Rcomp - Wzero - TrivC) := by
    calc (deriv riemannZeta s / riemannZeta s) / (s * (s + 1))
        = -(-deriv riemannZeta s / riemannZeta s / (s * (s + 1))) := by ring
      _ = -(Rcomp - Wzero - TrivC) := by rw [hint']
  have hW : Wzero = Rcomp - TrivC + (deriv riemannZeta s / riemannZeta s) / (s * (s + 1)) := by
    rw [hDdiv]
    ring
  have hwalk : A / s - B / (s + 1) + T / (s * (s + 1)) =
      Rcomp - TrivC + (deriv riemannZeta s / riemannZeta s) / (s * (s + 1)) :=
    hdecomp.symm.trans hW
  have h2 : (s + 1) * A - s * B + T =
      s * (s + 1) * Rcomp - s * (s + 1) * TrivC +
        deriv riemannZeta s / riemannZeta s := by
    calc (s + 1) * A - s * B + T
        = (s * (s + 1)) * (A / s - B / (s + 1) + T / (s * (s + 1))) := by
          field_simp [hsne, hs1ne] <;> ring
      _ = (s * (s + 1)) * (Rcomp - TrivC +
            (deriv riemannZeta s / riemannZeta s) / (s * (s + 1))) := by rw [hwalk]
      _ = s * (s + 1) * Rcomp - s * (s + 1) * TrivC +
            deriv riemannZeta s / riemannZeta s := by
          field_simp [hsne, hs1ne] <;> ring
  have hTeq : T = deriv riemannZeta s / riemannZeta s + s * (s + 1) * Rcomp -
      s * (s + 1) * TrivC - (s + 1) * A + s * B := by
    linear_combination h2
  have hTre : Complex.re T =
      Complex.re (deriv riemannZeta s / riemannZeta s) +
        Complex.re (s * (s + 1) * Rcomp) -
        Complex.re (s * (s + 1) * TrivC) -
        Complex.re ((s + 1) * A) + Complex.re (s * B) := by
    rw [hTeq]
    simp only [Complex.add_re, Complex.sub_re]
  have hAcast : A = (((∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) : ℝ) : ℂ) := by
    simpa [A] using zall_gA_tsum_eq_real_m4w7z hRH
  have hBcast : B = (((∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
          (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) : ℝ) : ℂ) := by
    simpa [B] using zall_gB_tsum_eq_real_m4w7z hRH
  have hAB : (-3 : ℝ) ≤ Complex.re ((s + 1) * A) - Complex.re (s * B) := by
    have hAre : Complex.re ((s + 1) * A) =
        3 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (2 * (1 / 4 + (ρ : ℂ).im ^ 2))) := by
      rw [hAcast]
      have hse : s + 1 = (3 : ℂ) + t * Complex.I := by simp [s]; ring
      rw [hse, Complex.re_mul_ofReal]
      simp
    have hBre : Complex.re (s * B) =
        2 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (3 * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) /
            (2 * (9 / 4 + (ρ : ℂ).im ^ 2))) := by
      rw [hBcast]
      have hse : s = (2 : ℂ) + t * Complex.I := rfl
      rw [hse, Complex.re_mul_ofReal]
      simp
    rw [hAre, hBre]
    have hbnd := zall_neg_threeA_add_twoB_le_three_m4w7z hRH
    linarith
  have h1 : Complex.re (deriv riemannZeta s / riemannZeta s) ≤ 0.97 := by
    have hnorm := norm_logDeriv_two_add_it_le_m4w7z t
    have hle : (deriv riemannZeta s / riemannZeta s).re ≤
        ‖deriv riemannZeta s / riemannZeta s‖ :=
      (abs_le.mp (Complex.abs_re_le_norm _)).2
    simpa [s] using hle.trans (by simpa [s] using hnorm)
  have hRbound : Complex.re (s * (s + 1) * Rcomp) ≤ (2 : ℝ) := by
    have hReq : s * (s + 1) * Rcomp =
        s * (s + 1) / (2 * (s - 1)) -
          (s + 1) * (Real.log (2 * Real.pi) : ℂ) +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * s := by
      dsimp [Rcomp]
      field_simp [hsne, hs1ne, hsminus1ne] <;> ring
    rw [hReq]
    have hre_sum : Complex.re (s * (s + 1) / (2 * (s - 1)) -
          (s + 1) * (Real.log (2 * Real.pi) : ℂ) +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * s) =
        Complex.re (s * (s + 1) / (2 * (s - 1))) +
          Complex.re (-((s + 1) * (Real.log (2 * Real.pi) : ℂ))) +
          Complex.re ((deriv riemannZeta (-1) / riemannZeta (-1)) * s) := by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
      ring
    -- rewrite the middle term using helper with explicit (2+tI)
    have hmiddle : Complex.re (-((s + 1) * (Real.log (2 * Real.pi) : ℂ))) =
        Complex.re (-(((2 : ℂ) + t * Complex.I) + 1) *
          (Real.log (2 * Real.pi) : ℂ)) := by simp [s] <;> ring
    rw [hre_sum]
    have htabs : (100 : ℝ) ≤ |t| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hA := re_s_rat_term_le_three_m4w7z t htabs
    have hB := re_neg_one_mul_log_two_pi_le_m4w7z t
    have hC := re_deriv_neg_one_mul_s_le_m4w7z t
    have hA' : Complex.re (s * (s + 1) / (2 * (s - 1))) ≤ (21 / 10 : ℝ) := by
      simpa [s] using hA
    have hB' : Complex.re (-((s + 1) * (Real.log (2 * Real.pi) : ℂ))) ≤ -(27 / 5 : ℝ) := by
      rw [hmiddle]; exact hB
    have hC' : Complex.re ((deriv riemannZeta (-1) / riemannZeta (-1)) * s) ≤ (26 / 5 : ℝ) := by
      simpa [s] using hC
    linarith
  have hTbound : - Complex.re (s * (s + 1) * TrivC) ≤ (1 / 2 : ℝ) * Real.log t + 2 := by
    have h := trivsum_neg_re_le_m4w7z t (by linarith)
    simpa [s, TrivC] using h
  rw [hTre]
  have hABle : (-3 : ℝ) ≤ Complex.re ((s + 1) * A) - Complex.re (s * B) := hAB
  linarith [h1, hRbound, hTbound, hABle]

private lemma log_t_ge_eight_m4w7z (t : ℝ) (ht : 10000 ≤ t) :
    (8 : ℝ) ≤ Real.log t := by
  have ht0 : 0 < t := by linarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 8
  have hnum : (2.7182818286 : ℝ) ^ 8 ≤ 10000 := by norm_num
  have hexp8 : Real.exp 8 ≤ 10000 := by rw [h8]; exact hpow.trans hnum
  rw [Real.le_log_iff_exp_le ht0]
  linarith

private lemma zero_kernel_bound_m4w7z (hRH : RiemannHypothesis) (t : ℝ) (ht : 10000 ≤ t) :
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) ∧
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) ≤ 9 * Real.log t := by
  have h4 := zeroKernel_summable_m4w7z hRH (1 / 4 : ℝ) t (by norm_num)
  have h94 := zeroKernel_summable_m4w7z hRH (9 / 4 : ℝ) t (by norm_num)
  have hTbound := T_avg_upper_bound_m4w7z hRH t ht
  have h94eq := zall_kernel94_eq_re_T_m4w7z hRH t
  refine ⟨h4, ?_⟩
  have hle9_term : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 / 4 + (t - (ρ : ℂ).im) ^ 2) ≤
      9 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    set m : ℝ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) with hm
    have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    set x : ℝ := t - (ρ : ℂ).im with hx
    have hd1 : 0 < 1 / 4 + x ^ 2 := by positivity
    have hd2 : 0 < 9 / 4 + x ^ 2 := by positivity
    have hRHS : 9 * (m / (9 / 4 + x ^ 2)) = (9 * m) / (9 / 4 + x ^ 2) := by ring
    rw [hRHS, div_le_div_iff₀ hd1 hd2]
    nlinarith [sq_nonneg x]
  have hle9 : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) ≤
      9 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
    calc (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2))
        ≤ ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            9 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
              (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) :=
          h4.tsum_le_tsum hle9_term (h94.mul_left 9)
      _ = 9 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
              (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := tsum_mul_left
  calc (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (1 / 4 + (t - (ρ : ℂ).im) ^ 2))
      ≤ 9 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (9 / 4 + (t - (ρ : ℂ).im) ^ 2)) := hle9
    _ = 9 * ((2 / 3 : ℝ) * Complex.re (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ)))))) := by
        rw [h94eq]
    _ = 6 * Complex.re (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * (1 / 2 : ℂ) *
          (1 / (((2 : ℂ) + t * Complex.I) - (ρ : ℂ)) +
            1 / (((2 : ℂ) + t * Complex.I) - (1 - (ρ : ℂ))))) := by ring
    _ ≤ 6 * ((1 / 2 : ℝ) * Real.log t + 8) := by
        exact mul_le_mul_of_nonneg_left hTbound (by norm_num)
    _ = 3 * Real.log t + 48 := by ring
    _ ≤ 9 * Real.log t := by
        have hlog8 := log_t_ge_eight_m4w7z t ht
        linarith

private lemma integral_cpow_pos_m4w7z {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {β : ℂ} (hβ : β + 1 ≠ 0) :
    (∫ u in a..b, (u : ℂ) ^ β) =
      (((b : ℂ) ^ (β + 1) - (a : ℂ) ^ (β + 1)) / (β + 1)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro hmem
    linarith [hmem.1]
  have hβ' : β ≠ -1 := by
    intro h; apply hβ; rw [h]; ring
  rw [integral_cpow (Or.inr ⟨hβ', h0⟩)]

private lemma hasDerivAt_antideriv_log_cpow_m4w7z {β : ℂ} (hβ : β + 1 ≠ 0)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (β + 1) / (β + 1) *
        ((Real.log x : ℂ) - 1 / (β + 1)))
      ((Real.log u : ℂ) * (u : ℂ) ^ β) u := by
  have hβ' : β ≠ -1 := by
    intro h; apply hβ; rw [h]; ring
  have hG : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (β + 1) / (β + 1))
      ((u : ℂ) ^ β) u := by
    simpa using hasDerivAt_ofReal_cpow_const' hu.ne' hβ'
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (((u⁻¹ : ℝ) : ℂ)) u := by
    simpa using (Real.hasDerivAt_log hu.ne').ofReal_comp
  have hsub : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) - 1 / (β + 1))
      (((u⁻¹ : ℝ) : ℂ)) u := hlog.sub_const _
  have hF := hG.mul hsub
  convert hF using 1
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hpow : (u : ℂ) ^ (β + 1) = (u : ℂ) ^ β * (u : ℂ) := by
    have h := Complex.cpow_add (x := (u : ℂ)) (y := β) (z := 1) huc
    simpa [Complex.cpow_one] using h
  have hinv : ((u⁻¹ : ℝ) : ℂ) = (u : ℂ)⁻¹ := Complex.ofReal_inv u
  rw [hpow, hinv]
  field_simp [huc] <;> ring

private lemma integral_log_mul_cpow_m4w7z {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {β : ℂ} (hβ : β + 1 ≠ 0) :
    (∫ u in a..b, (Real.log u : ℂ) * (u : ℂ) ^ β) =
      (b : ℂ) ^ (β + 1) / (β + 1) *
          ((Real.log b : ℂ) - 1 / (β + 1)) -
        (a : ℂ) ^ (β + 1) / (β + 1) *
          ((Real.log a : ℂ) - 1 / (β + 1)) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (β + 1) / (β + 1) *
        ((Real.log x : ℂ) - 1 / (β + 1)))
      ((Real.log u : ℂ) * (u : ℂ) ^ β) u := by
    intro u hu
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le hab] at hu
      linarith [hu.1]
    exact hasDerivAt_antideriv_log_cpow_m4w7z hβ hu0
  have hcont : ContinuousOn (fun u : ℝ => (Real.log u : ℂ) * (u : ℂ) ^ β)
      (Set.uIcc a b) := by
    have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
      rw [Set.uIcc_of_le hab]
      intro x hx
      exact lt_of_lt_of_le ha hx.1
    have hlog : ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Ioi (0 : ℝ)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
    exact (hlog.mul (cont_cpow_pos_m4w7z β)).mono hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

private lemma hasDerivAt_q1_m4w7z {s : ℂ} (hs : s ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s))
      ((-s) * (u : ℂ) ^ (-s - 1)) u := by
  simpa using hasDerivAt_ofReal_cpow_const hu.ne' (show (-s) ≠ 0 from neg_ne_zero.mpr hs)

private lemma hasDerivAt_q1p_m4w7z {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1))
      (s * (s + 1) * (u : ℂ) ^ (-s - 2)) u := by
  have he : -s - 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  have hpow := hasDerivAt_ofReal_cpow_const hu.ne' (r := -s - 1) he
  have h := hpow.const_mul (-s)
  have hexp : (-s - 1) - 1 = -s - 2 := by ring
  have hder : (-s) * ((-s - 1) * (u : ℂ) ^ (-s - 2)) =
      s * (s + 1) * (u : ℂ) ^ (-s - 2) := by ring
  rw [hexp] at h
  rwa [hder] at h

private lemma hasDerivAt_log_div_m4w7z {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => Real.log (T / v) / L) (-(1 / (u * L))) u := by
  have hev : (fun v : ℝ => Real.log (T / v) / L) =ᶠ[nhds u]
      fun v : ℝ => (Real.log T - Real.log v) / L := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    rw [Real.log_div hT.ne' hv.ne']
  have hlog : HasDerivAt (fun v : ℝ => Real.log T - Real.log v) (-(1 / u)) u := by
    have h := (Real.hasDerivAt_log hu.ne').neg.const_add (Real.log T)
    have hc : HasDerivAt (fun v : ℝ => Real.log T - Real.log v) (-u⁻¹) u := by
      simpa [sub_eq_add_neg] using h
    have heq : -(1 / u) = -u⁻¹ := by ring
    rwa [heq]
  have hbase : HasDerivAt (fun v : ℝ => (Real.log T - Real.log v) / L)
      ((-(1 / u)) / L) u := hlog.div_const L
  have hder : (-(1 / u)) / L = -(1 / (u * L)) := by
    field_simp [hu.ne', hL.ne']
  rw [hder] at hbase
  exact hbase.congr_of_eventuallyEq hev

private lemma hasDerivAt_q2_m4w7z {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {s : ℂ} (hs : s ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s))
      ((-1 / (L : ℂ)) * (u : ℂ) ^ (-s - 1) -
        (s : ℂ) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) u := by
  have hlr := hasDerivAt_log_div_m4w7z hT hL hu
  have hlrC : HasDerivAt (fun v : ℝ => ((Real.log (T / v) / L : ℝ) : ℂ))
      (((-(1 / (u * L)) : ℝ) : ℂ)) u := hlr.ofReal_comp
  have hpow : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (-s))
      ((-s) * (u : ℂ) ^ (-s - 1)) u :=
    hasDerivAt_q1_m4w7z hs hu
  have h := hlrC.mul hpow
  have h' : HasDerivAt (fun v : ℝ => ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s))
      ((((-(1 / (u * L)) : ℝ) : ℂ)) * (u : ℂ) ^ (-s) +
        ((Real.log (T / u) / L : ℝ) : ℂ) * ((-s) * (u : ℂ) ^ (-s - 1))) u :=
    h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun v : ℝ => by simp [Pi.mul_apply]))
  have hder : ((((-(1 / (u * L)) : ℝ) : ℂ)) * (u : ℂ) ^ (-s) +
        ((Real.log (T / u) / L : ℝ) : ℂ) * ((-s) * (u : ℂ) ^ (-s - 1))) =
      ((-1 / (L : ℂ)) * (u : ℂ) ^ (-s - 1) -
        (s : ℂ) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hpowu : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 1) * (u : ℂ) := by
      have hc := Complex.cpow_add (x := (u : ℂ)) (y := -s - 1) (z := 1) huc
      rw [show (-s - 1) + (1 : ℂ) = -s by ring, Complex.cpow_one] at hc
      exact hc
    have hc1 : ((-(1 / (u * L)) : ℝ) : ℂ) = -(1 / ((u : ℂ) * (L : ℂ))) := by
      push_cast
      ring
    rw [hc1, hpowu]
    field_simp [huc, hLc] <;> ring
  rwa [hder] at h'

private lemma hasDerivAt_q2p_m4w7z {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (-1 / (L : ℂ)) * (v : ℂ) ^ (-s - 1) -
        (s : ℂ) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1))
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) u := by
  have hlr := hasDerivAt_log_div_m4w7z hT hL hu
  have hlrC : HasDerivAt (fun v : ℝ => ((Real.log (T / v) / L : ℝ) : ℂ))
      (((-(1 / (u * L)) : ℝ) : ℂ)) u := hlr.ofReal_comp
  have he : -s - 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hpow' : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (-s - 1))
      ((-s - 1) * (u : ℂ) ^ (-s - 2)) u := by
    have h := hasDerivAt_ofReal_cpow_const hu.ne' (r := -s - 1) he
    have hexp : (-s - 1) - 1 = -s - 2 := by ring
    rw [hexp] at h
    exact h
  have hterm1 : HasDerivAt (fun v : ℝ => (-1 / (L : ℂ)) * (v : ℂ) ^ (-s - 1))
      ((-1 / (L : ℂ)) * ((-s - 1) * (u : ℂ) ^ (-s - 2))) u :=
    hpow'.const_mul (-1 / (L : ℂ))
  have hterm2 : HasDerivAt (fun v : ℝ =>
        (s : ℂ) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1))
      ((s : ℂ) * ((((-(1 / (u * L)) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
        ((Real.log (T / u) / L : ℝ) : ℂ) * ((-s - 1) * (u : ℂ) ^ (-s - 2)))) u := by
    have h := (hlrC.mul hpow').const_mul (s : ℂ)
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun v : ℝ => by simp [Pi.mul_apply, mul_assoc]))
  have h := hterm1.sub hterm2
  have h' : HasDerivAt (fun v : ℝ => (-1 / (L : ℂ)) * (v : ℂ) ^ (-s - 1) -
        (s : ℂ) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1))
      (((-1 / (L : ℂ)) * ((-s - 1) * (u : ℂ) ^ (-s - 2))) -
        ((s : ℂ) * ((((-(1 / (u * L)) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
          ((Real.log (T / u) / L : ℝ) : ℂ) * ((-s - 1) * (u : ℂ) ^ (-s - 2))))) u :=
    h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun v : ℝ => by simp [Pi.sub_apply]))
  have hder : (((-1 / (L : ℂ)) * ((-s - 1) * (u : ℂ) ^ (-s - 2))) -
        ((s : ℂ) * ((((-(1 / (u * L)) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
          ((Real.log (T / u) / L : ℝ) : ℂ) * ((-s - 1) * (u : ℂ) ^ (-s - 2))))) =
      ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hpowu : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      have hc := Complex.cpow_add (x := (u : ℂ)) (y := -s - 2) (z := 1) huc
      rw [show (-s - 2) + (1 : ℂ) = -s - 1 by ring, Complex.cpow_one] at hc
      exact hc
    have hc1 : ((-(1 / (u * L)) : ℝ) : ℂ) = -(1 / ((u : ℂ) * (L : ℂ))) := by
      push_cast
      ring
    rw [hc1, hpowu]
    field_simp [huc, hLc] <;> ring
  rwa [hder] at h'

private lemma integral_linear_q1pp_m4w7z {n x : ℝ} (hn : 0 < n) (hnx : n ≤ x)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (∫ u in n..x, ((u - n : ℝ) : ℂ) *
      (s * (s + 1) * (u : ℂ) ^ (-s - 2))) =
      ((x - n : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) - (x : ℂ) ^ (-s) +
        (n : ℂ) ^ (-s) := by
  have hderiv : ∀ u ∈ Set.uIcc n x,
      HasDerivAt (fun v : ℝ => ((v - n : ℝ) : ℂ) * ((-s) * (v : ℂ) ^ (-s - 1)) -
          (v : ℂ) ^ (-s))
        (((u - n : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le hnx] at hu
      linarith [hu.1]
    have hlin : HasDerivAt (fun v : ℝ => ((v - n : ℝ) : ℂ)) (1 : ℂ) u := by
      have h := ((hasDerivAt_id u).sub_const n).ofReal_comp
      simpa using h
    have hq1p := hasDerivAt_q1p_m4w7z hs hs1 hu0
    have hq1 := hasDerivAt_q1_m4w7z hs hu0
    have hprod := hlin.mul hq1p
    have hsub := hprod.sub hq1
    have h' : HasDerivAt (fun v : ℝ => ((v - n : ℝ) : ℂ) * ((-s) * (v : ℂ) ^ (-s - 1)) -
          (v : ℂ) ^ (-s))
        ((1 : ℂ) * ((-s) * (u : ℂ) ^ (-s - 1)) +
          ((u - n : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2)) -
          ((-s) * (u : ℂ) ^ (-s - 1))) u :=
      hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun v : ℝ => by simp [Pi.sub_apply, Pi.mul_apply]))
    have hder : ((1 : ℂ) * ((-s) * (u : ℂ) ^ (-s - 1)) +
          ((u - n : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2)) -
          ((-s) * (u : ℂ) ^ (-s - 1))) =
        ((u - n : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2)) := by ring
    rwa [hder] at h'
  have hsub : Set.uIcc n x ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hnx]
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hn (Set.mem_Icc.mp hu).1)
  have hcont : ContinuousOn (fun u : ℝ =>
      ((u - n : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2))) (Set.uIcc n x) := by
    have hlin : ContinuousOn (fun u : ℝ => ((u - n : ℝ) : ℂ)) (Set.uIcc n x) :=
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.uIcc n x) :=
      (cont_cpow_pos_m4w7z (-s - 2)).mono hsub
    exact hlin.mul (continuousOn_const.mul hcp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_sub, sub_neg_eq_add]

private lemma integral_linear_q2pp_m4w7z {T L a b n : ℝ}
    (hT : 0 < T) (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (∫ u in a..b, ((u - n : ℝ) : ℂ) *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))) =
      (((b - n : ℝ) : ℂ) * ((-1 / (L : ℂ)) * (b : ℂ) ^ (-s - 1) -
          (s : ℂ) * ((Real.log (T / b) / L : ℝ) : ℂ) * (b : ℂ) ^ (-s - 1)) -
        ((Real.log (T / b) / L : ℝ) : ℂ) * (b : ℂ) ^ (-s)) -
      (((a - n : ℝ) : ℂ) * ((-1 / (L : ℂ)) * (a : ℂ) ^ (-s - 1) -
          (s : ℂ) * ((Real.log (T / a) / L : ℝ) : ℂ) * (a : ℂ) ^ (-s - 1)) -
        ((Real.log (T / a) / L : ℝ) : ℂ) * (a : ℂ) ^ (-s)) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun v : ℝ =>
          ((v - n : ℝ) : ℂ) * ((-1 / (L : ℂ)) * (v : ℂ) ^ (-s - 1) -
            (s : ℂ) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) -
          ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s))
        (((u - n : ℝ) : ℂ) *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le hab] at hu
      linarith [hu.1]
    have hlin : HasDerivAt (fun v : ℝ => ((v - n : ℝ) : ℂ)) (1 : ℂ) u := by
      have h := ((hasDerivAt_id u).sub_const n).ofReal_comp
      simpa using h
    have hq2p := hasDerivAt_q2_m4w7z hT hL hs hu0
    have hq2pp := hasDerivAt_q2p_m4w7z hT hL hs hs1 hu0
    have hprod := hlin.mul hq2pp
    have hsub := hprod.sub hq2p
    let Q : ℂ := (-1 / (L : ℂ)) * (u : ℂ) ^ (-s - 1) -
      (s : ℂ) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
    let R : ℂ := ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
    have h' : HasDerivAt (fun v : ℝ =>
          ((v - n : ℝ) : ℂ) * ((-1 / (L : ℂ)) * (v : ℂ) ^ (-s - 1) -
            (s : ℂ) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) -
          ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s))
        ((1 : ℂ) * Q + ((u - n : ℝ) : ℂ) * R - Q) u :=
      hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun v : ℝ => by
          simp [Q, R, Pi.sub_apply, Pi.mul_apply]))
    have hder : ((1 : ℂ) * Q + ((u - n : ℝ) : ℂ) * R - Q) =
        ((u - n : ℝ) : ℂ) * R := by ring
    rw [hder] at h'
    simpa only [R] using h'
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha (Set.mem_Icc.mp hu).1)
  have hcont : ContinuousOn (fun u : ℝ =>
      ((u - n : ℝ) : ℂ) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)))
      (Set.uIcc a b) := by
    have hlin : ContinuousOn (fun u : ℝ => ((u - n : ℝ) : ℂ)) (Set.uIcc a b) :=
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.uIcc a b) :=
      (cont_cpow_pos_m4w7z (-s - 2)).mono hsub
    have hlrC : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
        (Set.uIcc a b) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hab] at hu
        linarith [hu.1]
      exact (hasDerivAt_log_div_m4w7z hT hL hu0).ofReal_comp.continuousAt.continuousWithinAt
    have hinner : ContinuousOn (fun u : ℝ =>
        ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)) (Set.uIcc a b) :=
      (continuousOn_const.mul hcp).add
        ((continuousOn_const.mul hlrC).mul hcp)
    exact hlin.mul hinner
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

private lemma monomial_net_m4w7z {α s : ℂ} {T L x : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1 : 1 ≤ x) (hxT : x ≤ T) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hb : α - s - 1 ≠ 0) :
    (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
      (∫ u in x..T, (u : ℂ) ^ α *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)))
      - (x : ℂ) ^ (α - s - 1) / (L : ℂ) +
        (T : ℂ) ^ (α - s - 1) / (L : ℂ) =
      (α * (α - 1) / ((L : ℂ) * (α - s - 1) ^ 2) *
        ((T : ℂ) ^ (α - s - 1) - (x : ℂ) ^ (α - s - 1))) -
        s * (s + 1) / (α - s - 1) := by
  set b : ℂ := α - s - 1 with hbdef
  have hb0 : b ≠ 0 := by simpa [b] using hb
  have hxpos : 0 < x := by linarith
  have hxlog : Real.log (T / x) = L := by
    have hTx : T / x = Real.exp L := by
      rw [hxdef]
      field_simp [hT.ne', (Real.exp_pos L).ne']
    rw [hTx, Real.log_exp]
  have hexpadd : ∀ u : ℝ, 0 < u → (u : ℂ) ^ α * (u : ℂ) ^ (-s - 2) = (u : ℂ) ^ (b - 1) := by
    intro u hu
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    rw [← Complex.cpow_add _ _ huc]
    congr 1
    dsimp [b]; ring
  have hbint : (b - 1) + 1 ≠ 0 := by
    have h1 : (b - 1) + 1 = b := by ring
    rw [h1]; exact hb0
  have hI0 : (∫ u in x..T, (u : ℂ) ^ (b - 1)) =
      ((T : ℂ) ^ b - (x : ℂ) ^ b) / b := by
    rw [integral_cpow_pos_m4w7z (a := x) (b := T) hxpos hxT hbint]
    have h1 : (b - 1) + 1 = b := by ring
    rw [h1]
  have hIlog : (∫ u in x..T, (Real.log u : ℂ) * (u : ℂ) ^ (b - 1)) =
      (T : ℂ) ^ b / b * ((Real.log T : ℂ) - 1 / b) -
        (x : ℂ) ^ b / b * ((Real.log x : ℂ) - 1 / b) := by
    simpa only [show b - 1 + 1 = b by ring] using
      integral_log_mul_cpow_m4w7z hxpos hxT hbint
  have hIlr : (∫ u in x..T, ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (b - 1)) =
      ((T : ℂ) ^ b - (x : ℂ) ^ b) / ((L : ℂ) * b ^ 2) - (x : ℂ) ^ b / b := by
    have hcongr : Set.EqOn
        (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (b - 1))
        (fun u : ℝ => (1 / (L : ℂ)) * (((Real.log T : ℂ) - (Real.log u : ℂ)) * (u : ℂ) ^ (b - 1)))
        (Set.uIcc x T) := by
      intro u hu; rw [Set.uIcc_of_le hxT] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1
      dsimp only
      rw [Real.log_div hT.ne' hu0.ne']
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsplit : (∫ u in x..T,
        ((Real.log T : ℂ) - (Real.log u : ℂ)) * (u : ℂ) ^ (b - 1)) =
        (Real.log T : ℂ) * (∫ u in x..T, (u : ℂ) ^ (b - 1)) -
          ∫ u in x..T, (Real.log u : ℂ) * (u : ℂ) ^ (b - 1) := by
      have h1 : (∫ u in x..T,
          ((Real.log T : ℂ) - (Real.log u : ℂ)) * (u : ℂ) ^ (b - 1)) =
          ∫ u in x..T, ((Real.log T : ℂ) * (u : ℂ) ^ (b - 1) -
            (Real.log u : ℂ) * (u : ℂ) ^ (b - 1)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        ring
      rw [h1]
      have hline : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (b - 1)) volume x T := by
        apply ContinuousOn.intervalIntegrable
        have hsub : Set.uIcc x T ⊆ Set.Ioi (0 : ℝ) := by
          rw [Set.uIcc_of_le hxT]; intro u hu
          exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1)
        exact (cont_cpow_pos_m4w7z (b - 1)).mono hsub
      have hlogint : IntervalIntegrable (fun u : ℝ =>
          (Real.log u : ℂ) * (u : ℂ) ^ (b - 1)) volume x T := by
        apply ContinuousOn.intervalIntegrable
        have hsub : Set.uIcc x T ⊆ Set.Ioi (0 : ℝ) := by
          rw [Set.uIcc_of_le hxT]; intro u hu
          exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1)
        have hlogIoi : ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Ioi (0 : ℝ)) :=
          Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono (fun u hu => ne_of_gt hu))
        have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (b - 1)) (Set.uIcc x T) :=
          (cont_cpow_pos_m4w7z (b - 1)).mono hsub
        exact (hlogIoi.mono hsub).mul hcp
      rw [intervalIntegral.integral_sub (hline.const_mul _) hlogint,
        intervalIntegral.integral_const_mul]
    rw [hsplit, hI0, hIlog]
    -- compare logs: log T = log x + L
    have hlogT : (Real.log T : ℂ) = (Real.log x : ℂ) + (L : ℂ) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hxlog
      -- hxlog : log(T/x)=L; log T - log x = L
      have hsub : Real.log (T / x) = Real.log T - Real.log x :=
        Real.log_div hT.ne' hxpos.ne'
      rw [hsub] at hxlog
      have hr : Real.log T = Real.log x + L := by linarith
      rw [hr]; push_cast; ring
    rw [hlogT]
    field_simp [hb0, hL.ne'] <;> ring
  have hterm1 : (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * (s * (s + 1) * (u : ℂ) ^ (-s - 2))) =
      s * (s + 1) * (((x : ℂ) ^ b - 1) / b) := by
    have hcongr : Set.EqOn
        (fun u : ℝ => (u : ℂ) ^ α * (s * (s + 1) * (u : ℂ) ^ (-s - 2)))
        (fun u : ℝ => s * (s + 1) * (u : ℂ) ^ (b - 1)) (Set.uIcc (1 : ℝ) x) := by
      intro u hu
      rw [Set.uIcc_of_le hx1] at hu
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp hu).1
      have hp := hexpadd u hu0
      dsimp only
      rw [show (u : ℂ) ^ α * (s * (s + 1) * (u : ℂ) ^ (-s - 2)) =
          s * (s + 1) * ((u : ℂ) ^ α * (u : ℂ) ^ (-s - 2)) by ring, hp]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rw [integral_cpow_pos_m4w7z (a := (1 : ℝ)) (b := x) zero_lt_one hx1 hbint]
    have h1 : (b - 1) + 1 = b := by ring
    rw [h1, Complex.ofReal_one, Complex.one_cpow]
  have hterm2 : (∫ u in x..T, (u : ℂ) ^ α *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))) =
      ((2 * s + 1) / (L : ℂ)) * (((T : ℂ) ^ b - (x : ℂ) ^ b) / b) +
        (s : ℂ) * (s + 1) *
          (((T : ℂ) ^ b - (x : ℂ) ^ b) / ((L : ℂ) * b ^ 2) - (x : ℂ) ^ b / b) := by
    have hcongr : Set.EqOn
        (fun u : ℝ => (u : ℂ) ^ α *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)))
        (fun u : ℝ => ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (b - 1) +
          (s : ℂ) * (s + 1) * (((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (b - 1)))
        (Set.uIcc x T) := by
      intro u hu
      rw [Set.uIcc_of_le hxT] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1
      have hp := hexpadd u hu0
      dsimp only
      calc (u : ℂ) ^ α *
            (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
              (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
          = ((2 * s + 1) / (L : ℂ)) * ((u : ℂ) ^ α * (u : ℂ) ^ (-s - 2)) +
              (s : ℂ) * (s + 1) * (((Real.log (T / u) / L : ℝ) : ℂ) *
                ((u : ℂ) ^ α * (u : ℂ) ^ (-s - 2))) := by ring
        _ = _ := by rw [hp]
    rw [intervalIntegral.integral_congr hcongr]
    have hI0': IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (b - 1)) volume x T := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc x T ⊆ Set.Ioi (0 : ℝ) := by
        rw [Set.uIcc_of_le hxT]; intro u hu
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1)
      exact (cont_cpow_pos_m4w7z (b - 1)).mono hsub
    have hIlr': IntervalIntegrable (fun u : ℝ =>
        ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (b - 1)) volume x T := by
      apply ContinuousOn.intervalIntegrable
      have hsub : Set.uIcc x T ⊆ Set.Ioi (0 : ℝ) := by
        rw [Set.uIcc_of_le hxT]; intro u hu
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos (Set.mem_Icc.mp hu).1)
      have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (b - 1)) (Set.uIcc x T) :=
        (cont_cpow_pos_m4w7z (b - 1)).mono hsub
      have hlrC : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
          (Set.uIcc x T) := by
        intro u hu
        rw [Set.uIcc_of_le hxT] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        exact (hasDerivAt_log_div_m4w7z hT hL hu0).ofReal_comp.continuousAt.continuousWithinAt
      exact hlrC.mul hcp
    rw [intervalIntegral.integral_add (hI0'.const_mul _) (hIlr'.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI0, hIlr]
  rw [hterm1, hterm2]
  have ha6 : α = b + s + 1 := by dsimp [b]; ring
  rw [ha6]
  field_simp [hb0, hL.ne'] <;> ring

private lemma continuousOn_w1_q1pp_m4w7z (n : ℕ) {s : ℂ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (s * (s + 1) * (u : ℂ) ^ (-s - 2))) (Set.Icc a b) := by
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
  have h1 : ContinuousAt (fun v : ℝ => (v : ℂ)) u := Complex.continuous_ofReal.continuousAt
  have hdiv : ContinuousAt (fun v : ℝ => ((n : ℝ) / v)) u :=
    continuousAt_const.div continuousAt_id hu0.ne'
  have hw1 : ContinuousAt (fun v : ℝ =>
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / v) : ℂ)) u :=
    (Complex.continuous_ofReal.comp LeanLab.PNTPort.ZetaZeros.w1_continuous).continuousAt.comp hdiv
  have hcp : ContinuousAt (fun v : ℝ => (v : ℂ) ^ (-s - 2)) u :=
    (cont_cpow_pos_m4w7z (-s - 2)).continuousAt (isOpen_Ioi.mem_nhds hu0)
  have hfac : ContinuousAt (fun v : ℝ => s * (s + 1) * (v : ℂ) ^ (-s - 2)) u :=
    continuousAt_const.mul hcp
  exact ((h1.mul (continuousAt_const.mul hw1)).mul hfac).continuousWithinAt

private lemma continuousOn_w1_q2pp_m4w7z (n : ℕ) {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {s : ℂ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)))
      (Set.Icc a b) := by
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
  have h1 : ContinuousAt (fun v : ℝ => (v : ℂ)) u := Complex.continuous_ofReal.continuousAt
  have hdiv : ContinuousAt (fun v : ℝ => ((n : ℝ) / v)) u :=
    continuousAt_const.div continuousAt_id hu0.ne'
  have hw1 : ContinuousAt (fun v : ℝ =>
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / v) : ℂ)) u :=
    (Complex.continuous_ofReal.comp LeanLab.PNTPort.ZetaZeros.w1_continuous).continuousAt.comp hdiv
  have hcp : ContinuousAt (fun v : ℝ => (v : ℂ) ^ (-s - 2)) u :=
    (cont_cpow_pos_m4w7z (-s - 2)).continuousAt (isOpen_Ioi.mem_nhds hu0)
  have hlr : ContinuousAt (fun v : ℝ => ((Real.log (T / v) / L : ℝ) : ℂ)) u :=
    (hasDerivAt_log_div_m4w7z hT hL hu0).ofReal_comp.continuousAt
  have hfac : ContinuousAt (fun v : ℝ =>
      ((2 * s + 1) / (L : ℂ)) * (v : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / v) / L : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)) u :=
    (continuousAt_const.mul hcp).add ((continuousAt_const.mul hlr).mul hcp)
  exact ((h1.mul (continuousAt_const.mul hw1)).mul hfac).continuousWithinAt

private lemma integral_w1_q1pp_le_m4w7z {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) {x : ℝ} (hnx : (n : ℝ) ≤ x) :
    (∫ u in (1 : ℝ)..x, (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (s * (s + 1) * (u : ℂ) ^ (-s - 2))) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((x - (n : ℝ) : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) -
          (x : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let f : ℝ → ℂ := fun u => (u : ℂ) *
    ((ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
    (s * (s + 1) * (u : ℂ) ^ (-s - 2))
  have hint1n : IntervalIntegrable f volume (1 : ℝ) (n : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hn1]
    exact continuousOn_w1_q1pp_m4w7z n (s := s) zero_lt_one
  have hintnx : IntervalIntegrable f volume (n : ℝ) x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hnx]
    exact continuousOn_w1_q1pp_m4w7z n (s := s) hnpos
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1n hintnx
  have hzero : (∫ u in (1 : ℝ)..(n : ℝ), f u) = 0 := by
    have hcongr : Set.EqOn f (fun _ : ℝ => (0 : ℂ)) (Set.uIcc (1 : ℝ) (n : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hn1] at hu
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      have hle : (1 : ℝ) ≤ (n : ℝ) / u := by
        rw [le_div_iff₀ hu0]; linarith [hu.2]
      have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
      dsimp only [f]; rw [hw]; simp
    rw [intervalIntegral.integral_congr hcongr]; simp
  have hcongr : Set.EqOn f (fun u : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((u - (n : ℝ) : ℝ) : ℂ) * (s * (s + 1) * (u : ℂ) ^ (-s - 2))))
      (Set.uIcc (n : ℝ) x) := by
    intro u hu
    rw [Set.uIcc_of_le hnx] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hnpos hu.1
    have hle : (n : ℝ) / u ≤ 1 := by rw [div_le_one hu0]; exact hu.1
    have hw := LeanLab.PNTPort.ZetaZeros.w1_eq hle
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    dsimp only [f]
    rw [hw]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [huc] <;> ring
  rw [← hsplit, hzero, zero_add, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul]
  rw [integral_linear_q1pp_m4w7z hnpos hnx hs hs1]
  simp only [Complex.ofReal_natCast]

private lemma integral_w1_q1pp_gt_m4w7z {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    {x : ℝ} (hx1 : 1 ≤ x) (hxn : x < (n : ℝ)) :
    (∫ u in (1 : ℝ)..x, (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (s * (s + 1) * (u : ℂ) ^ (-s - 2))) = 0 := by
  let f : ℝ → ℂ := fun u => (u : ℂ) *
    ((ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
    (s * (s + 1) * (u : ℂ) ^ (-s - 2))
  have hcongr : Set.EqOn f (fun _ : ℝ => (0 : ℂ)) (Set.uIcc (1 : ℝ) x) := by
    intro u hu
    rw [Set.uIcc_of_le hx1] at hu
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hle : (1 : ℝ) ≤ (n : ℝ) / u := by
      rw [le_div_iff₀ hu0]; linarith [hu.2, hxn]
    have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
    dsimp only [f]; rw [hw]; simp
  rw [intervalIntegral.integral_congr hcongr]; simp

private lemma integral_w1_q2pp_le_m4w7z {n : ℕ} (hn : 1 ≤ n) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    {x : ℝ} (hnx : (n : ℝ) ≤ x) (hxT : x ≤ T) :
    (∫ u in x..T, (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) -
          (((x - (n : ℝ) : ℝ) : ℂ) *
              ((-1 / (L : ℂ)) * (x : ℂ) ^ (-s - 1) -
                (s : ℂ) * ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) -
            ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s))) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hxpos : 0 < x := lt_of_lt_of_le hnpos hnx
  let f : ℝ → ℂ := fun u => (u : ℂ) *
    ((ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
    (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
  have hint : IntervalIntegrable f volume x T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxT]
    exact continuousOn_w1_q2pp_m4w7z n hT hL (s := s) hxpos
  have hcongr : Set.EqOn f (fun u : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((u - (n : ℝ) : ℝ) : ℂ) *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))))
      (Set.uIcc x T) := by
    intro u hu
    rw [Set.uIcc_of_le hxT] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hxpos hu.1
    have hle : (n : ℝ) / u ≤ 1 := by rw [div_le_one hu0]; linarith [hnx, hu.1]
    have hw := LeanLab.PNTPort.ZetaZeros.w1_eq hle
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    dsimp only [f]
    rw [hw]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [huc]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rw [integral_linear_q2pp_m4w7z hT hL hxpos hxT le_rfl hs hs1]
  have hlogTT : Real.log (T / T) / L = 0 := by
    rw [div_self hT.ne', Real.log_one, zero_div]
  simp only [hlogTT, Complex.ofReal_zero, zero_mul, zero_sub, sub_zero]
  ring

private lemma integral_w1_q2pp_gt_m4w7z {n : ℕ} (hn : 1 ≤ n) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    {x : ℝ} (hx1 : 1 ≤ x) (hxn : x < (n : ℝ)) (hnT : (n : ℝ) ≤ T) :
    (∫ u in x..T, (u : ℂ) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
          ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hxpos : 0 < x := by linarith
  let f : ℝ → ℂ := fun u => (u : ℂ) *
    ((ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
    (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
  have hintxn : IntervalIntegrable f volume x (n : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxn.le]
    exact continuousOn_w1_q2pp_m4w7z n hT hL (s := s) hxpos
  have hintnT : IntervalIntegrable f volume (n : ℝ) T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hnT]
    exact continuousOn_w1_q2pp_m4w7z n hT hL (s := s) hnpos
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hintxn hintnT
  have hzero : (∫ u in x..(n : ℝ), f u) = 0 := by
    have hcongr : Set.EqOn f (fun _ : ℝ => (0 : ℂ)) (Set.uIcc x (n : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hxn.le] at hu
      have hu0 : 0 < u := by linarith [hu.1, hxpos]
      have hle : (1 : ℝ) ≤ (n : ℝ) / u := by
        rw [le_div_iff₀ hu0]; linarith [hu.2]
      have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
      dsimp only [f]; rw [hw]; simp
    rw [intervalIntegral.integral_congr hcongr]; simp
  have hcongr : Set.EqOn f (fun u : ℝ =>
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (((u - (n : ℝ) : ℝ) : ℂ) *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))))
      (Set.uIcc (n : ℝ) T) := by
    intro u hu
    rw [Set.uIcc_of_le hnT] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hnpos hu.1
    have hle : (n : ℝ) / u ≤ 1 := by rw [div_le_one hu0]; exact hu.1
    have hw := LeanLab.PNTPort.ZetaZeros.w1_eq hle
    have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    dsimp only [f]
    rw [hw]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [huc]
  rw [← hsplit, hzero, zero_add, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul]
  rw [integral_linear_q2pp_m4w7z hT hL hnpos hnT le_rfl hs hs1]
  have hlogTT : Real.log (T / T) / L = 0 := by
    rw [div_self hT.ne', Real.log_one, zero_div]
  simp only [hlogTT, Complex.ofReal_zero, zero_mul, zero_sub, sub_zero,
    sub_self, Complex.ofReal_natCast]
  ring

private lemma X_mul_psi1_eq_m4w7z {X : ℝ} (hX : 0 < X) :
    (X : ℂ) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / X) : ℂ)) =
      ∑ n ∈ Finset.Iic ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((X - (n : ℝ) : ℝ) : ℂ) := by
  rw [← tsum_mul_left]
  have hzero : ∀ n ∉ Finset.Iic ⌊X⌋₊,
      (X : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / X) : ℂ)) = 0 := by
    intro n hn
    have hlt : ⌊X⌋₊ < n := by
      have := Finset.mem_Iic.not.mp hn
      omega
    have hXn : X < n := Nat.lt_of_floor_lt hlt
    have hle : (1 : ℝ) ≤ (n : ℝ) / X := by
      rw [le_div_iff₀ hX]
      simpa using hXn.le
    have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
    rw [hw]; simp
  rw [tsum_eq_sum (s := Finset.Iic ⌊X⌋₊) hzero]
  apply Finset.sum_congr rfl
  intro n hn
  have hny : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp (Finset.mem_Iic.mp hn)
  have hw : LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / X) = 1 - (n : ℝ) / X := by
    apply LeanLab.PNTPort.ZetaZeros.w1_eq
    rw [div_le_one hX]
    exact hny
  rw [hw]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_natCast]
  field_simp [hXc]

private lemma selberg_bridge_m4w7z (T t L x : ℝ) (s : ℂ)
    (hLval : L = 2 * 1.278) (hxdef : x = T / Real.exp L)
    (hsdef : s = 1 + t * Complex.I)
    (hT0 : 0 < T) (hx1 : 1 ≤ x) (hxT : x ≤ T) (ht : 1 ≤ t) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (if (n : ℝ) ≤ x then (n : ℂ) ^ (-s)
        else if (n : ℝ) ≤ T then
          ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)
        else 0))
    = (∫ u in (1 : ℝ)..x, (u : ℂ) *
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2)))
      + (∫ u in x..T, (u : ℂ) *
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)))
      - (x : ℂ) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      + (T : ℂ) * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / T) : ℂ)) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) := by
  have hLpos : 0 < L := by rw [hLval]; norm_num
  have hxpos : 0 < x := by linarith
  have hs : s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hsdef] at hre
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hsdef] at hre
  have hxlog : Real.log (T / x) = L := by
    have hTx : T / x = Real.exp L := by
      rw [hxdef]
      field_simp [hT0.ne', (Real.exp_pos L).ne']
    rw [hTx, Real.log_exp]
  let F : ℝ → ℂ := fun u => ∑' n : ℕ,
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)
  let q : ℝ → ℂ := fun u =>
    if u ≤ x then (u : ℂ) ^ (-s)
    else if u ≤ T then ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s)
    else 0
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  change (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ)) =
    (∫ u in (1 : ℝ)..x, (u : ℂ) * F u * f1 u) +
      (∫ u in x..T, (u : ℂ) * F u * f2 u) -
      (x : ℂ) * F x * (x : ℂ) ^ (-s - 1) / (L : ℂ) +
      (T : ℂ) * F T * (T : ℂ) ^ (-s - 1) / (L : ℂ)
  have hF_sum : ∀ u ∈ Set.Ioc (0 : ℝ) T,
      F u = ∑ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have huT : u ≤ T := hu.2
    have hzero : ∀ n ∉ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ) = 0 := by
      intro n hn
      have hlt : ⌊T⌋₊ < n := by
        have := Finset.mem_Iic.not.mp hn
        omega
      have hTn : T < n := Nat.lt_of_floor_lt hlt
      have hun : u < (n : ℝ) := lt_of_le_of_lt huT hTn
      have hle : (1 : ℝ) ≤ (n : ℝ) / u := by
        rw [le_div_iff₀ hu0]
        simpa using hun.le
      have hw := LeanLab.PNTPort.ZetaZeros.w1_eq_zero hle
      rw [hw]; simp
    dsimp only [F]
    rw [tsum_eq_sum (s := Finset.Iic ⌊T⌋₊) hzero]
  have hint1 : (∫ u in (1 : ℝ)..x, (u : ℂ) * F u * f1 u) =
      ∑ n ∈ Finset.Iic ⌊T⌋₊,
        ∫ u in (1 : ℝ)..x, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f1 u := by
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) * F u * f1 u)
        (fun u : ℝ => ∑ n ∈ Finset.Iic ⌊T⌋₊, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f1 u)
        (Set.uIcc (1 : ℝ) x) := by
      intro u hu
      rw [Set.uIcc_of_le hx1] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have huT : u ≤ T := hu.2.trans hxT
      have hsum := hF_sum u ⟨hu0, huT⟩
      dsimp only
      rw [hsum]
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
    intro n hn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx1]
    exact continuousOn_w1_q1pp_m4w7z n (s := s) zero_lt_one
  have hint2 : (∫ u in x..T, (u : ℂ) * F u * f2 u) =
      ∑ n ∈ Finset.Iic ⌊T⌋₊,
        ∫ u in x..T, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f2 u := by
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) * F u * f2 u)
        (fun u : ℝ => ∑ n ∈ Finset.Iic ⌊T⌋₊, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f2 u)
        (Set.uIcc x T) := by
      intro u hu
      rw [Set.uIcc_of_le hxT] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hxpos hu.1
      have hsum := hF_sum u ⟨hu0, hu.2⟩
      dsimp only
      rw [hsum]
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
    intro n hn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxT]
    exact continuousOn_w1_q2pp_m4w7z n hT0 hLpos (s := s) hxpos
  have hpern : ∀ n ∈ Finset.Iic ⌊T⌋₊,
      (∫ u in (1 : ℝ)..x, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f1 u) +
        (∫ u in x..T, (u : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f2 u) =
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (q (n : ℝ) +
            ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
            (if (n : ℝ) ≤ x then
              ((x - (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) else 0)) := by
    intro n hn
    have hnT : (n : ℝ) ≤ T := by
      have h1 : n ≤ ⌊T⌋₊ := Finset.mem_Iic.mp hn
      have h1r : (n : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast h1
      have h2 : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0.le
      exact h1r.trans h2
    by_cases h0 : n = 0
    · subst h0
      have hv : ArithmeticFunction.vonMangoldt 0 = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
      simp [f1, f2, q, hv]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
    by_cases hle : (n : ℝ) ≤ x
    · have hle' : (n : ℝ) ≤ x := hle
      have hI1 := integral_w1_q1pp_le_m4w7z hn1 hs hs1 hle'
      have hI2 := integral_w1_q2pp_le_m4w7z hn1 hT0 hLpos hs hs1 hle' hxT
      have hq_n : q (n : ℝ) = (n : ℂ) ^ (-s) := by
        dsimp only [q]
        rw [if_pos hle']
        simp only [Complex.ofReal_natCast]
      rw [if_pos hle']
      dsimp only [f1, f2] at hI1 hI2 ⊢
      rw [hI1, hI2]
      have hlr_x : ((Real.log (T / x) / L : ℝ) : ℂ) = 1 := by
        rw [hxlog]
        push_cast
        field_simp [hLpos.ne']
      have hsum : (((x - (n : ℝ) : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) -
            (x : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) +
          (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) -
            (((x - (n : ℝ) : ℝ) : ℂ) *
                ((-1 / (L : ℂ)) * (x : ℂ) ^ (-s - 1) -
                  (s : ℂ) * ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) -
              ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s))) =
          (n : ℂ) ^ (-s) +
            ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
            ((x - (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) := by
        rw [hlr_x]
        field_simp [hLpos.ne'] <;> ring
      calc (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((x - (n : ℝ) : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) -
              (x : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) +
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) -
              (((x - (n : ℝ) : ℝ) : ℂ) *
                  ((-1 / (L : ℂ)) * (x : ℂ) ^ (-s - 1) -
                    (s : ℂ) * ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) -
                ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s)))
          = (ArithmeticFunction.vonMangoldt n : ℂ) *
            ((((x - (n : ℝ) : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) -
              (x : ℂ) ^ (-s) + (n : ℂ) ^ (-s)) +
              (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) -
                (((x - (n : ℝ) : ℝ) : ℂ) *
                    ((-1 / (L : ℂ)) * (x : ℂ) ^ (-s - 1) -
                      (s : ℂ) * ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) -
                  ((Real.log (T / x) / L : ℝ) : ℂ) * (x : ℂ) ^ (-s)))) := by ring
        _ = _ := by
          rw [hsum, hq_n]
    · have hgt : x < (n : ℝ) := lt_of_not_ge hle
      have hI1 := integral_w1_q1pp_gt_m4w7z hn1 (s := s) hx1 hgt
      have hI2 := integral_w1_q2pp_gt_m4w7z hn1 hT0 hLpos hs hs1 hx1 hgt hnT
      have hnotle : ¬ (n : ℝ) ≤ x := hle
      have hq_n : q (n : ℝ) =
          ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
        dsimp only [q]
        rw [if_neg hnotle, if_pos hnT]
        simp only [Complex.ofReal_natCast]
      rw [if_neg hnotle]
      dsimp only [f1, f2] at hI1 hI2 ⊢
      rw [hI1, hI2]
      rw [zero_add]
      calc (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
              ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s))
          = (ArithmeticFunction.vonMangoldt n : ℂ) *
            ((((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
              ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) + 0) := by ring
        _ = _ := by
          rw [hq_n]
  have hsum_integrals : (∫ u in (1 : ℝ)..x, (u : ℂ) * F u * f1 u) +
      (∫ u in x..T, (u : ℂ) * F u * f2 u) =
      ∑ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (q (n : ℝ) +
            ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
            (if (n : ℝ) ≤ x then
              ((x - (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) else 0)) := by
    rw [hint1, hint2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpern
  -- split the finite sum
  have hsplit_sum : (∑ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (q (n : ℝ) +
            ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
            (if (n : ℝ) ≤ x then
              ((x - (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) else 0))) =
      (∑ n ∈ Finset.Iic ⌊T⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ)) +
        (∑ n ∈ Finset.Iic ⌊T⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((T - (n : ℝ) : ℝ) : ℂ)) *
            (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
        (∑ n ∈ Finset.Iic ⌊T⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (if (n : ℝ) ≤ x then ((x - (n : ℝ) : ℝ) : ℂ) else 0)) *
            ((x : ℂ) ^ (-s - 1) / (L : ℂ)) := by
    have heta : ∀ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (q (n : ℝ) +
            ((T - (n : ℝ) : ℝ) : ℂ) * (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
            (if (n : ℝ) ≤ x then
              ((x - (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) else 0)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ) +
          ((ArithmeticFunction.vonMangoldt n : ℂ) * ((T - (n : ℝ) : ℝ) : ℂ)) *
            (-(T : ℂ) ^ (-s - 1) / (L : ℂ)) +
          ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (if (n : ℝ) ≤ x then ((x - (n : ℝ) : ℝ) : ℂ) else 0)) *
            ((x : ℂ) ^ (-s - 1) / (L : ℂ)) := by
      intro n hn; split_ifs <;> ring
    rw [Finset.sum_congr rfl heta, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.sum_mul]
  have hsum_q : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ)) =
      ∑ n ∈ Finset.Iic ⌊T⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ) := by
    have hzero : ∀ n ∉ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * q (n : ℝ) = 0 := by
      intro n hn
      have hlt : ⌊T⌋₊ < n := by
        have := Finset.mem_Iic.not.mp hn
        omega
      have hTn : T < n := Nat.lt_of_floor_lt hlt
      have hq0 : q (n : ℝ) = 0 := by
        dsimp only [q]
        by_cases hnx : (n : ℝ) ≤ x
        · exfalso; linarith [hxT, hnx, hTn]
        · rw [if_neg hnx]
          by_cases hnT : (n : ℝ) ≤ T
          · exfalso; linarith
          · rw [if_neg hnT]
      rw [hq0, mul_zero]
    rw [tsum_eq_sum (s := Finset.Iic ⌊T⌋₊) hzero]
  have hXT : (∑ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ((T - (n : ℝ) : ℝ) : ℂ)) =
      (T : ℂ) * F T :=
    (X_mul_psi1_eq_m4w7z hT0).symm
  have hXx : (∑ n ∈ Finset.Iic ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (if (n : ℝ) ≤ x then ((x - (n : ℝ) : ℝ) : ℂ) else 0)) =
      (x : ℂ) * F x := by
    rw [X_mul_psi1_eq_m4w7z hxpos]
    let g : ℕ → ℂ := fun n =>
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if (n : ℝ) ≤ x then ((x - (n : ℝ) : ℝ) : ℂ) else 0)
    change (∑ n ∈ Finset.Iic ⌊T⌋₊, g n) =
      ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((x - (n : ℝ) : ℝ) : ℂ)
    have hfl : ⌊x⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono hxT
    have h1 : (∑ n ∈ Finset.Iic ⌊x⌋₊, g n) =
        ∑ n ∈ Finset.Iic ⌊T⌋₊, g n := by
      refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr hfl) ?_
      intro n hn hnot
      have hlt : ⌊x⌋₊ < n := by
        have := Finset.mem_Iic.not.mp hnot
        omega
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hlt
      dsimp only [g]
      rw [if_neg (not_le.mpr hxn), mul_zero]
    rw [← h1]
    apply Finset.sum_congr rfl
    intro n hn
    have hnx : (n : ℝ) ≤ x := by
      have h1 : n ≤ ⌊x⌋₊ := Finset.mem_Iic.mp hn
      have h1r : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
      exact h1r.trans h2
    dsimp only [g]
    rw [if_pos hnx]
  rw [hsplit_sum] at hsum_integrals
  rw [← hsum_q, hXT, hXx] at hsum_integrals
  linear_combination (-1 : ℂ) * hsum_integrals

private lemma norm_u_zterm_le_m4w7z {T u : ℝ} (hu1 : 1 ≤ u) (huT : u ≤ T)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)‖ ≤
      T ^ 2 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
  have hu0 : 0 < u := by linarith
  have hT1 : 1 ≤ T := le_trans hu1 huT
  have hρlo : (-1 / 2 : ℝ) ≤ (ρ : ℂ).re := ρ.2.2
  have hρhi : (ρ : ℂ).re < 1 := LeanLab.PNTPort.ExplicitPsi1.Zall_re_lt ρ.2
  have hρ0 : (ρ : ℂ) ≠ 0 := by
    intro h0
    have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
    rw [h0, riemannZeta_zero] at hz
    norm_num at hz
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h0; have h := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
    linarith [ρ.2.2]
  have hNpos : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
    rw [norm_pos_iff]; exact mul_ne_zero hρ0 hρ1
  have hz : ‖LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)‖ =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (u ^ (ρ : ℂ).re / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
    unfold LeanLab.PNTPort.ExplicitPsi1.zterm
    rw [norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, hz,
    LeanLab.PNTPort.ExplicitPsi1.hw]
  have hpow : u * u ^ (ρ : ℂ).re = u ^ ((1 : ℝ) + (ρ : ℂ).re) := by
    rw [Real.rpow_add hu0 (1 : ℝ) (ρ : ℂ).re, Real.rpow_one]
  have hpow_le : u ^ ((1 : ℝ) + (ρ : ℂ).re) ≤ T ^ 2 := by
    have h1 : u ^ ((1 : ℝ) + (ρ : ℂ).re) ≤ u ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_two] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) huT 2)
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  calc u * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (u ^ (ρ : ℂ).re / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))
      = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) * (u * u ^ (ρ : ℂ).re) := by ring
    _ = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) * u ^ ((1 : ℝ) + (ρ : ℂ).re) := by rw [hpow]
    _ ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) * T ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = T ^ 2 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by ring

private lemma norm_u_tterm_le_m4w7z {u : ℝ} (hu1 : 1 ≤ u) (k : ℕ) :
    ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k‖ ≤
      1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖ := by
  have hu0 : 0 < u := by linarith
  set ρk : ℂ := -2 * ((k : ℂ) + 1) with hρk
  have hdenEq : (-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1) =
      ρk * (ρk + 1) := by
    rw [hρk]; ring
  rw [hdenEq]
  unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
  rw [show (-2 * ((k : ℂ) + 1)) = ρk by rw [hρk]]
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hρkre : ρk.re = -2 * ((k : ℝ) + 1) := by
    rw [hρk]; push_cast; norm_num
  rw [hρkre]
  change u * (u ^ (-2 * ((k : ℝ) + 1)) / ‖ρk * (ρk + 1)‖) ≤
    1 / ‖ρk * (ρk + 1)‖
  have hpow : u * u ^ (-2 * ((k : ℝ) + 1)) =
      u ^ ((1 : ℝ) + (-2 * ((k : ℝ) + 1))) := by
    rw [Real.rpow_add hu0, Real.rpow_one]
  have hexp_nonpos : (1 : ℝ) + (-2 * ((k : ℝ) + 1)) ≤ 0 := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hpow_le : u ^ ((1 : ℝ) + (-2 * ((k : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu1 hexp_nonpos
  calc u * (u ^ (-2 * ((k : ℝ) + 1)) / ‖ρk * (ρk + 1)‖)
      = (1 / ‖ρk * (ρk + 1)‖) * (u * u ^ (-2 * ((k : ℝ) + 1))) := by ring
    _ = (1 / ‖ρk * (ρk + 1)‖) * u ^ ((1 : ℝ) + (-2 * ((k : ℝ) + 1))) := by rw [hpow]
    _ ≤ (1 / ‖ρk * (ρk + 1)‖) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 1 / ‖ρk * (ρk + 1)‖ := by rw [mul_one]

private lemma norm_f1_le_m4w7z {s : ℂ} (hsre : s.re = 1) {u : ℝ} (hu1 : 1 ≤ u) :
    ‖s * (s + 1) * (u : ℂ) ^ (-s - 2)‖ ≤ ‖s * (s + 1)‖ := by
  have hu0 : 0 < u := by linarith
  rw [norm_mul]
  have hcp : ‖(u : ℂ) ^ (-s - 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (-s - 2).re = -3 := by simp [hsre]; ring
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have hnn := norm_nonneg (s * (s + 1))
  have hcpnn := norm_nonneg ((u : ℂ) ^ (-s - 2))
  nlinarith [mul_le_mul_of_nonneg_left hcp hnn]

private lemma norm_f2_le_m4w7z {T L : ℝ} (hL : 0 < L) (hT1 : 1 ≤ T)
    {s : ℂ} (hsre : s.re = 1) {u : ℝ} (hu1 : 1 ≤ u) (huT : u ≤ T) :
    ‖((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
      ‖(2 * s + 1) / (L : ℂ)‖ + ‖s * (s + 1)‖ * (Real.log T / L) := by
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  have hcp : ‖(u : ℂ) ^ (-s - 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (-s - 2).re = -3 := by simp [hsre]; ring
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (T / u) := by
    apply Real.log_nonneg
    rw [one_le_div hu0]
    exact huT
  have hlog_le : Real.log (T / u) ≤ Real.log T := by
    apply Real.log_le_log (div_pos hT0 hu0)
    rw [div_le_iff₀ hu0]
    nlinarith [hu1]
  have hlog_cast : ‖((Real.log (T / u) / L : ℝ) : ℂ)‖ =
      Real.log (T / u) / L := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hterm1 : ‖((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2)‖ ≤
      ‖(2 * s + 1) / (L : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hcp
  have hterm2 : ‖(s : ℂ) * (s + 1) *
      ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
      ‖s * (s + 1)‖ * (Real.log T / L) := by
    rw [norm_mul, norm_mul, hlog_cast]
    have h1 : ‖s * (s + 1)‖ * (Real.log (T / u) / L) *
        ‖(u : ℂ) ^ (-s - 2)‖ ≤
        ‖s * (s + 1)‖ * (Real.log (T / u) / L) * 1 := by
      gcongr
    calc ‖s * (s + 1)‖ * (Real.log (T / u) / L) * ‖(u : ℂ) ^ (-s - 2)‖
        ≤ ‖s * (s + 1)‖ * (Real.log (T / u) / L) * 1 := h1
      _ ≤ ‖s * (s + 1)‖ * (Real.log T / L) := by
          have hnn : 0 ≤ ‖s * (s + 1)‖ := norm_nonneg _
          have hdiv : Real.log (T / u) / L ≤ Real.log T / L := by
            exact div_le_div_of_nonneg_right hlog_le hL.le
          nlinarith
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma zterm_mul_u_cpow_m4w7z {u : ℝ} (hu : 0 < u)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) :
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (u : ℂ) ^ ((ρ : ℂ) + 1) := by
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hp : (u : ℂ) * (u : ℂ) ^ (ρ : ℂ) = (u : ℂ) ^ ((ρ : ℂ) + 1) := by
    rw [mul_comm]
    calc (u : ℂ) ^ (ρ : ℂ) * (u : ℂ)
        = (u : ℂ) ^ (ρ : ℂ) * (u : ℂ) ^ (1 : ℂ) := by
            rw [Complex.cpow_one]
      _ = (u : ℂ) ^ ((ρ : ℂ) + 1) := by
            rw [← Complex.cpow_add _ _ huc]
  unfold LeanLab.PNTPort.ExplicitPsi1.zterm
  calc (u : ℂ) * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        ((u : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
      = ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) * ((u : ℂ) * (u : ℂ) ^ (ρ : ℂ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ = _ := by rw [hp]

private lemma tterm_mul_u_cpow_m4w7z {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k =
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        (u : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) + 1) := by
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hp : (u : ℂ) * (u : ℂ) ^ (-(2 * ((k : ℂ) + 1))) =
      (u : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) + 1) := by
    rw [mul_comm]
    calc (u : ℂ) ^ (-(2 * ((k : ℂ) + 1))) * (u : ℂ)
        = (u : ℂ) ^ (-(2 * ((k : ℂ) + 1))) * (u : ℂ) ^ (1 : ℂ) := by
            rw [Complex.cpow_one]
      _ = (u : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) + 1) := by
            rw [← Complex.cpow_add _ _ huc]
  unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
  have hk2 : (-2 * ((k : ℂ) + 1)) = -(2 * ((k : ℂ) + 1)) := by ring
  rw [hk2]
  calc (u : ℂ) * ((u : ℂ) ^ (-(2 * ((k : ℂ) + 1))) /
        ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)))
      = (1 / ((-(2 * ((k : ℂ) + 1))) *
          (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((u : ℂ) * (u : ℂ) ^ (-(2 * ((k : ℂ) + 1)))) := by
        rw [div_eq_mul_inv, one_div]
        ring
    _ = _ := by rw [hp]

private lemma zterm_bracket_net_m4w7z {T L x : ℝ} {s : ℂ}
    (hT : 0 < T) (hL : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1 : 1 ≤ x) (hxT : x ≤ T) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ρ : LeanLab.PNTPort.ExplicitPsi1.Zall) (hb : (ρ : ℂ) - s ≠ 0) :
    (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)))
      - (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      + (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
        (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
          ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
          s * (s + 1) / ((ρ : ℂ) - s)) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  let C : ℂ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
    ((ρ : ℂ) * ((ρ : ℂ) + 1))
  let α : ℂ := (ρ : ℂ) + 1
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  have hI1eq : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f1 u) =
      C * (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) := by
    rw [← intervalIntegral.integral_of_le hx1]
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f1 u)
        (fun u : ℝ => C * ((u : ℂ) ^ α * f1 u)) (Set.uIcc (1 : ℝ) x) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hx1] at hu
        linarith [hu.1]
      dsimp only [C, α]
      rw [zterm_mul_u_cpow_m4w7z hu0 ρ]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hI2eq : (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f2 u) =
      C * (∫ u in x..T, (u : ℂ) ^ α * f2 u) := by
    rw [← intervalIntegral.integral_of_le hxT]
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f2 u)
        (fun u : ℝ => C * ((u : ℂ) ^ α * f2 u)) (Set.uIcc x T) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hxT] at hu
        linarith [hu.1, hxpos]
      dsimp only [C, α]
      rw [zterm_mul_u_cpow_m4w7z hu0 ρ]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hxb : (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) =
      C * ((x : ℂ) ^ ((ρ : ℂ) - s) / (L : ℂ)) := by
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hpowadd : (x : ℂ) ^ α * (x : ℂ) ^ (-s - 1) =
        (x : ℂ) ^ ((ρ : ℂ) - s) := by
      rw [← Complex.cpow_add _ _ hxne]
      congr 1
      dsimp only [α]
      ring
    rw [zterm_mul_u_cpow_m4w7z hxpos ρ]
    rw [show (C * (x : ℂ) ^ α) * (x : ℂ) ^ (-s - 1) / (L : ℂ) =
        C * ((x : ℂ) ^ α * (x : ℂ) ^ (-s - 1)) / (L : ℂ) by ring]
    rw [hpowadd]
    ring
  have hTb : (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      C * ((T : ℂ) ^ ((ρ : ℂ) - s) / (L : ℂ)) := by
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    have hpowadd : (T : ℂ) ^ α * (T : ℂ) ^ (-s - 1) =
        (T : ℂ) ^ ((ρ : ℂ) - s) := by
      rw [← Complex.cpow_add _ _ hTne]
      congr 1
      dsimp only [α]
      ring
    rw [zterm_mul_u_cpow_m4w7z hTpos ρ]
    rw [show (C * (T : ℂ) ^ α) * (T : ℂ) ^ (-s - 1) / (L : ℂ) =
        C * ((T : ℂ) ^ α * (T : ℂ) ^ (-s - 1)) / (L : ℂ) by ring]
    rw [hpowadd]
    ring
  change (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f1 u) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f2 u) -
      (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) +
      (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) = _
  rw [hI1eq, hI2eq, hxb, hTb]
  have hfactor : C * (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) +
      C * (∫ u in x..T, (u : ℂ) ^ α * f2 u) -
      C * ((x : ℂ) ^ ((ρ : ℂ) - s) / (L : ℂ)) +
      C * ((T : ℂ) ^ ((ρ : ℂ) - s) / (L : ℂ)) =
      C * ((∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) +
        (∫ u in x..T, (u : ℂ) ^ α * f2 u) -
        (x : ℂ) ^ (α - s - 1) / (L : ℂ) +
        (T : ℂ) ^ (α - s - 1) / (L : ℂ)) := by
    have hαb : α - s - 1 = (ρ : ℂ) - s := by dsimp only [α]; ring
    rw [hαb]
    ring
  rw [hfactor]
  have hnet := monomial_net_m4w7z (α := α) (s := s) (T := T) (L := L) (x := x)
    hT hL hxdef hx1 hxT hs hs1 (by
      have hαb_net : α - s - 1 = (ρ : ℂ) - s := by dsimp only [α]; ring
      rw [hαb_net]
      exact hb)
  rw [hnet]
  have hαb' : α - s - 1 = (ρ : ℂ) - s := by dsimp only [α]; ring
  have hαex : α = (ρ : ℂ) + 1 := by dsimp only [α]
  rw [hαb', hαex]
  dsimp only [C]
  ring

private lemma tterm_bracket_net_m4w7z {T L x : ℝ} {s : ℂ}
    (hT : 0 < T) (hL : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1 : 1 ≤ x) (hxT : x ≤ T) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (k : ℕ) (hb : (-(2 * ((k : ℂ) + 1))) - s ≠ 0) :
    (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)))
      - (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      + (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
            ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
          ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
            (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
          s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s)) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  let ρk : ℂ := -(2 * ((k : ℂ) + 1))
  let C : ℂ := 1 / (ρk * (ρk + 1))
  let α : ℂ := ρk + 1
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  have hI1eq : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f1 u) =
      C * (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) := by
    rw [← intervalIntegral.integral_of_le hx1]
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f1 u)
        (fun u : ℝ => C * ((u : ℂ) ^ α * f1 u)) (Set.uIcc (1 : ℝ) x) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hx1] at hu
        linarith [hu.1]
      dsimp only [C, α, ρk]
      rw [tterm_mul_u_cpow_m4w7z hu0 k]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hI2eq : (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f2 u) =
      C * (∫ u in x..T, (u : ℂ) ^ α * f2 u) := by
    rw [← intervalIntegral.integral_of_le hxT]
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f2 u)
        (fun u : ℝ => C * ((u : ℂ) ^ α * f2 u)) (Set.uIcc x T) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hxT] at hu
        linarith [hu.1, hxpos]
      dsimp only [C, α, ρk]
      rw [tterm_mul_u_cpow_m4w7z hu0 k]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hxb : (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) =
      C * ((x : ℂ) ^ (ρk - s) / (L : ℂ)) := by
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    dsimp only [C, α, ρk]
    rw [tterm_mul_u_cpow_m4w7z hxpos k]
    have hpowadd : (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1) *
        (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) := by
      rw [← Complex.cpow_add _ _ hxne]
      congr 1
      ring
    calc (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)) *
          (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1)) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
        = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            ((x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1) *
              (x : ℂ) ^ (-s - 1)) / (L : ℂ) := by ring
      _ = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (L : ℂ) := by rw [hpowadd]
      _ = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            ((x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (L : ℂ)) := by ring
  have hTb : (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      C * ((T : ℂ) ^ (ρk - s) / (L : ℂ)) := by
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    dsimp only [C, α, ρk]
    rw [tterm_mul_u_cpow_m4w7z hTpos k]
    have hpowadd : (T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1) *
        (T : ℂ) ^ (-s - 1) = (T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) := by
      rw [← Complex.cpow_add _ _ hTne]
      congr 1
      ring
    calc (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)) *
          (T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1)) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ)
        = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            ((T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) + 1) *
              (T : ℂ) ^ (-s - 1)) / (L : ℂ) := by ring
      _ = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (L : ℂ) := by rw [hpowadd]
      _ = (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            ((T : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (L : ℂ)) := by ring
  change (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f1 u) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f2 u) -
      (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) +
      (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) = _
  rw [hI1eq, hI2eq, hxb, hTb]
  have hαb : α - s - 1 = ρk - s := by dsimp only [α]; ring
  have hfactor : C * (∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) +
      C * (∫ u in x..T, (u : ℂ) ^ α * f2 u) -
      C * ((x : ℂ) ^ (ρk - s) / (L : ℂ)) +
      C * ((T : ℂ) ^ (ρk - s) / (L : ℂ)) =
      C * ((∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u) +
        (∫ u in x..T, (u : ℂ) ^ α * f2 u) -
        (x : ℂ) ^ (α - s - 1) / (L : ℂ) +
        (T : ℂ) ^ (α - s - 1) / (L : ℂ)) := by
    rw [hαb]
    ring
  rw [hfactor]
  have hnet := monomial_net_m4w7z (α := α) (s := s) (T := T) (L := L) (x := x)
    hT hL hxdef hx1 hxT hs hs1 (by rw [hαb]; exact hb)
  rw [hnet]
  have hCex : C = 1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)) := by
    dsimp only [C, ρk]
  have hαb' : α - s - 1 = (-(2 * ((k : ℂ) + 1))) - s := by
    dsimp only [α, ρk]
    ring
  have hαex : α = (-(2 * ((k : ℂ) + 1))) + 1 := by dsimp [α, ρk]
  rw [hCex, hαb', hαex]
  ring

private lemma intervalIntegrable_cpow_f1_m4w7z {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    {s α : ℂ} :
    IntervalIntegrable (fun u : ℝ =>
      (u : ℂ) ^ α * (s * (s + 1) * (u : ℂ) ^ (-s - 2))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hu.1)
  exact ((cont_cpow_pos_m4w7z α).mono hsub).mul
    (continuousOn_const.mul ((cont_cpow_pos_m4w7z (-s - 2)).mono hsub))

private lemma intervalIntegrable_cpow_f2_m4w7z {a b T L : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hT : 0 < T) (hL : 0 < L) {s α : ℂ} :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ α *
      (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
        (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
          (u : ℂ) ^ (-s - 2))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hu.1)
  have hcpα : ContinuousOn (fun u : ℝ => (u : ℂ) ^ α) (Set.uIcc a b) :=
    (cont_cpow_pos_m4w7z α).mono hsub
  have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.uIcc a b) :=
    (cont_cpow_pos_m4w7z (-s - 2)).mono hsub
  have hlr : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
      (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    exact (hasDerivAt_log_div_m4w7z hT hL hu0).ofReal_comp.continuousAt.continuousWithinAt
  exact hcpα.mul ((continuousOn_const.mul hcp).add
    ((continuousOn_const.mul hlr).mul hcp))

private lemma selberg_E_contrib_m4w7z {T L x : ℝ} {s : ℂ}
    (hT : 0 < T) (hL : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1 : 1 ≤ x) (hxT : x ≤ T) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hs_sub_one : s - 1 ≠ 0) :
    (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)))
      - (x : ℂ) * ((x : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * (x : ℂ) ^ (-1 : ℂ)) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      + (T : ℂ) * ((T : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * (T : ℂ) ^ (-1 : ℂ)) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      ((T : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) /
          ((L : ℂ) * (1 - s) ^ 2) -
        s * (s + 1) * (1 / (2 * (1 - s)) +
          (deriv riemannZeta 0 / riemannZeta 0) / s -
          (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1)) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  let c0 : ℂ := deriv riemannZeta 0 / riemannZeta 0
  let c1 : ℂ := deriv riemannZeta (-1) / riemannZeta (-1)
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  let J1 : ℂ → ℂ := fun α => ∫ u in (1 : ℝ)..x, (u : ℂ) ^ α * f1 u
  let J2 : ℂ → ℂ := fun α => ∫ u in x..T, (u : ℂ) ^ α * f2 u
  have hInt1 : ∀ α : ℂ,
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ α * f1 u) volume (1 : ℝ) x :=
    fun α => intervalIntegrable_cpow_f1_m4w7z hx1 zero_lt_one (s := s) (α := α)
  have hInt2 : ∀ α : ℂ,
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ α * f2 u) volume x T :=
    fun α => intervalIntegrable_cpow_f2_m4w7z hxT hxpos hTpos hL (s := s) (α := α)
  have hlin1 : (∫ u in (1 : ℝ)..x, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f1 u) =
      (1 / 2 : ℂ) * J1 2 - c0 * J1 1 + c1 * J1 0 := by
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f1 u)
        (fun u : ℝ => (1 / 2 : ℂ) * ((u : ℂ) ^ (2 : ℂ) * f1 u) -
          c0 * ((u : ℂ) ^ (1 : ℂ) * f1 u) +
          c1 * ((u : ℂ) ^ (0 : ℂ) * f1 u)) (Set.uIcc (1 : ℝ) x) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hx1] at hu
        linarith [hu.1]
      have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      dsimp only
      rw [Complex.cpow_two, Complex.cpow_one, Complex.cpow_zero]
      dsimp only [f1]
      have hinv : (u : ℂ) ^ (-1 : ℂ) = (u : ℂ)⁻¹ := Complex.cpow_neg_one _
      rw [hinv]
      field_simp [huc] <;> ring
    rw [intervalIntegral.integral_congr hcongr]
    let A : ℝ → ℂ := fun u => (1 / 2 : ℂ) * ((u : ℂ) ^ (2 : ℂ) * f1 u)
    let B : ℝ → ℂ := fun u => c0 * ((u : ℂ) ^ (1 : ℂ) * f1 u)
    let C : ℝ → ℂ := fun u => c1 * ((u : ℂ) ^ (0 : ℂ) * f1 u)
    change (∫ u in (1 : ℝ)..x, (A u - B u) + C u) =
      (1 / 2 : ℂ) * J1 2 - c0 * J1 1 + c1 * J1 0
    have hA : IntervalIntegrable A volume (1 : ℝ) x := (hInt1 2).const_mul _
    have hB : IntervalIntegrable B volume (1 : ℝ) x := (hInt1 1).const_mul c0
    have hC : IntervalIntegrable C volume (1 : ℝ) x := (hInt1 0).const_mul c1
    rw [intervalIntegral.integral_add (hA.sub hB) hC,
      intervalIntegral.integral_sub hA hB,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hlin2 : (∫ u in x..T, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f2 u) =
      (1 / 2 : ℂ) * J2 2 - c0 * J2 1 + c1 * J2 0 := by
    have hcongr : Set.EqOn (fun u : ℝ => (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f2 u)
        (fun u : ℝ => (1 / 2 : ℂ) * ((u : ℂ) ^ (2 : ℂ) * f2 u) -
          c0 * ((u : ℂ) ^ (1 : ℂ) * f2 u) +
          c1 * ((u : ℂ) ^ (0 : ℂ) * f2 u)) (Set.uIcc x T) := by
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le hxT] at hu
        linarith [hu.1, hxpos]
      have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      dsimp only
      rw [Complex.cpow_two, Complex.cpow_one, Complex.cpow_zero]
      dsimp only [f2]
      have hinv : (u : ℂ) ^ (-1 : ℂ) = (u : ℂ)⁻¹ := Complex.cpow_neg_one _
      rw [hinv]
      field_simp [huc] <;> ring
    rw [intervalIntegral.integral_congr hcongr]
    let A : ℝ → ℂ := fun u => (1 / 2 : ℂ) * ((u : ℂ) ^ (2 : ℂ) * f2 u)
    let B : ℝ → ℂ := fun u => c0 * ((u : ℂ) ^ (1 : ℂ) * f2 u)
    let C : ℝ → ℂ := fun u => c1 * ((u : ℂ) ^ (0 : ℂ) * f2 u)
    change (∫ u in x..T, (A u - B u) + C u) =
      (1 / 2 : ℂ) * J2 2 - c0 * J2 1 + c1 * J2 0
    have hA : IntervalIntegrable A volume x T := (hInt2 2).const_mul _
    have hB : IntervalIntegrable B volume x T := (hInt2 1).const_mul c0
    have hC : IntervalIntegrable C volume x T := (hInt2 0).const_mul c1
    rw [intervalIntegral.integral_add (hA.sub hB) hC,
      intervalIntegral.integral_sub hA hB,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hset1 : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f1 u) =
      (1 / 2 : ℂ) * J1 2 - c0 * J1 1 + c1 * J1 0 := by
    rw [← intervalIntegral.integral_of_le hx1]
    exact hlin1
  have hset2 : (∫ u in Set.Ioc x T, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f2 u) =
      (1 / 2 : ℂ) * J2 2 - c0 * J2 1 + c1 * J2 0 := by
    rw [← intervalIntegral.integral_of_le hxT]
    exact hlin2
  have hB : ∀ α : ℂ, α - s - 1 ≠ 0 →
      J1 α + J2 α - (x : ℂ) ^ (α - s - 1) / (L : ℂ) +
          (T : ℂ) ^ (α - s - 1) / (L : ℂ) =
        α * (α - 1) / ((L : ℂ) * (α - s - 1) ^ 2) *
          ((T : ℂ) ^ (α - s - 1) - (x : ℂ) ^ (α - s - 1)) -
          s * (s + 1) / (α - s - 1) := by
    intro α hα
    exact monomial_net_m4w7z hT hL hxdef hx1 hxT hs hs1 hα
  have hb2 : (2 : ℂ) - s - 1 ≠ 0 := by
    have : (2 : ℂ) - s - 1 = 1 - s := by ring
    rw [this]
    intro h0
    apply hs_sub_one
    linear_combination -h0
  have hb1 : (1 : ℂ) - s - 1 ≠ 0 := by
    have : (1 : ℂ) - s - 1 = -s := by ring
    rw [this]; exact neg_ne_zero.mpr hs
  have hb0 : (0 : ℂ) - s - 1 ≠ 0 := by
    have : (0 : ℂ) - s - 1 = -(s + 1) := by ring
    rw [this]; exact neg_ne_zero.mpr hs1
  have hxbc : (x : ℂ) * ((x : ℂ) / 2 - c0 + c1 * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) =
      (1 / 2 : ℂ) * ((x : ℂ) ^ (1 - s) / (L : ℂ)) -
        c0 * ((x : ℂ) ^ (-s) / (L : ℂ)) +
        c1 * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) := by
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hinv : (x : ℂ) ^ (-1 : ℂ) = (x : ℂ)⁻¹ := Complex.cpow_neg_one _
    have hpow1 : (x : ℂ) * (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (1 - s) := by
      have hxx : (x : ℂ) * (x : ℂ) = (x : ℂ) ^ (2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, pow_two]
      rw [hxx, ← Complex.cpow_add _ _ hxne]
      congr 1; ring
    have hpow2 : (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
      calc (x : ℂ) * (x : ℂ) ^ (-s - 1)
          = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) := by rw [Complex.cpow_one]
        _ = (x : ℂ) ^ ((1 : ℂ) + (-s - 1)) := by rw [← Complex.cpow_add _ _ hxne]
        _ = (x : ℂ) ^ (-s) := by congr 1; ring
    rw [hinv]
    calc (x : ℂ) * ((x : ℂ) / 2 - c0 + c1 * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s - 1) / (L : ℂ)
        = (1 / 2 : ℂ) * ((x : ℂ) * (x : ℂ) * (x : ℂ) ^ (-s - 1)) / (L : ℂ) -
            c0 * ((x : ℂ) * (x : ℂ) ^ (-s - 1)) / (L : ℂ) +
            c1 * ((x : ℂ) * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s - 1) / (L : ℂ) := by ring
      _ = (1 / 2 : ℂ) * ((x : ℂ) * (x : ℂ) * (x : ℂ) ^ (-s - 1)) / (L : ℂ) -
            c0 * ((x : ℂ) * (x : ℂ) ^ (-s - 1)) / (L : ℂ) +
            c1 * (x : ℂ) ^ (-s - 1) / (L : ℂ) := by
          rw [mul_inv_cancel₀ hxne]
          ring
      _ = (1 / 2 : ℂ) * ((x : ℂ) ^ (1 - s) / (L : ℂ)) -
            c0 * ((x : ℂ) ^ (-s) / (L : ℂ)) +
            c1 * ((x : ℂ) ^ (-s - 1) / (L : ℂ)) := by
          rw [hpow1, hpow2]
          ring
  have hTbc : (T : ℂ) * ((T : ℂ) / 2 - c0 + c1 * (T : ℂ) ^ (-1 : ℂ)) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      (1 / 2 : ℂ) * ((T : ℂ) ^ (1 - s) / (L : ℂ)) -
        c0 * ((T : ℂ) ^ (-s) / (L : ℂ)) +
        c1 * ((T : ℂ) ^ (-s - 1) / (L : ℂ)) := by
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    have hinv : (T : ℂ) ^ (-1 : ℂ) = (T : ℂ)⁻¹ := Complex.cpow_neg_one _
    have hpow1 : (T : ℂ) * (T : ℂ) * (T : ℂ) ^ (-s - 1) = (T : ℂ) ^ (1 - s) := by
      have hTT : (T : ℂ) * (T : ℂ) = (T : ℂ) ^ (2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, pow_two]
      rw [hTT, ← Complex.cpow_add _ _ hTne]
      congr 1; ring
    have hpow2 : (T : ℂ) * (T : ℂ) ^ (-s - 1) = (T : ℂ) ^ (-s) := by
      calc (T : ℂ) * (T : ℂ) ^ (-s - 1)
          = (T : ℂ) ^ (1 : ℂ) * (T : ℂ) ^ (-s - 1) := by rw [Complex.cpow_one]
        _ = (T : ℂ) ^ ((1 : ℂ) + (-s - 1)) := by rw [← Complex.cpow_add _ _ hTne]
        _ = (T : ℂ) ^ (-s) := by congr 1; ring
    rw [hinv]
    calc (T : ℂ) * ((T : ℂ) / 2 - c0 + c1 * (T : ℂ)⁻¹) * (T : ℂ) ^ (-s - 1) / (L : ℂ)
        = (1 / 2 : ℂ) * ((T : ℂ) * (T : ℂ) * (T : ℂ) ^ (-s - 1)) / (L : ℂ) -
            c0 * ((T : ℂ) * (T : ℂ) ^ (-s - 1)) / (L : ℂ) +
            c1 * ((T : ℂ) * (T : ℂ)⁻¹) * (T : ℂ) ^ (-s - 1) / (L : ℂ) := by ring
      _ = (1 / 2 : ℂ) * ((T : ℂ) * (T : ℂ) * (T : ℂ) ^ (-s - 1)) / (L : ℂ) -
            c0 * ((T : ℂ) * (T : ℂ) ^ (-s - 1)) / (L : ℂ) +
            c1 * (T : ℂ) ^ (-s - 1) / (L : ℂ) := by
          rw [mul_inv_cancel₀ hTne]
          ring
      _ = (1 / 2 : ℂ) * ((T : ℂ) ^ (1 - s) / (L : ℂ)) -
            c0 * ((T : ℂ) ^ (-s) / (L : ℂ)) +
            c1 * ((T : ℂ) ^ (-s - 1) / (L : ℂ)) := by
          rw [hpow1, hpow2]
          ring
  change (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f1 u) +
      (∫ u in Set.Ioc x T, (u : ℂ) *
        ((u : ℂ) / 2 - c0 + c1 * (u : ℂ) ^ (-1 : ℂ)) * f2 u) -
      (x : ℂ) * ((x : ℂ) / 2 - c0 + c1 * (x : ℂ) ^ (-1 : ℂ)) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) +
      (T : ℂ) * ((T : ℂ) / 2 - c0 + c1 * (T : ℂ) ^ (-1 : ℂ)) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) = _
  rw [hset1, hset2, hxbc, hTbc]
  have hB2 := hB 2 hb2
  have hB1 := hB 1 hb1
  have hB0 := hB 0 hb0
  have hxden : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hα2 : (2 : ℂ) - s - 1 = 1 - s := by ring
  have hα1 : (1 : ℂ) - s - 1 = -s := by ring
  have hα0 : (0 : ℂ) - s - 1 = -s - 1 := by ring
  have h1s : (1 : ℂ) - s ≠ 0 := by
    intro h0
    apply hs_sub_one
    linear_combination -h0
  have hxB : (x : ℂ) ^ (1 - s) / (L : ℂ) =
      (x : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ) := by rw [hα2]
  have hTB : (T : ℂ) ^ (1 - s) / (L : ℂ) =
      (T : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ) := by rw [hα2]
  have hxB1 : (x : ℂ) ^ (-s) / (L : ℂ) =
      (x : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ) := by rw [hα1]
  have hTB1 : (T : ℂ) ^ (-s) / (L : ℂ) =
      (T : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ) := by rw [hα1]
  have hxB0 : (x : ℂ) ^ (-s - 1) / (L : ℂ) =
      (x : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ) := by rw [hα0]
  have hTB0 : (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      (T : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ) := by rw [hα0]
  rw [hxB, hTB, hxB1, hTB1, hxB0, hTB0]
  have hcombine :
      (1 / 2 : ℂ) * J1 2 - c0 * J1 1 + c1 * J1 0 +
      ((1 / 2 : ℂ) * J2 2 - c0 * J2 1 + c1 * J2 0) -
      ((1 / 2 : ℂ) * ((x : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ)) -
        c0 * ((x : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ)) +
        c1 * ((x : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ))) +
      ((1 / 2 : ℂ) * ((T : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ)) -
        c0 * ((T : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ)) +
        c1 * ((T : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ))) =
      (1 / 2 : ℂ) * (J1 2 + J2 2 - (x : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ) +
          (T : ℂ) ^ ((2 : ℂ) - s - 1) / (L : ℂ)) -
        c0 * (J1 1 + J2 1 - (x : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ) +
          (T : ℂ) ^ ((1 : ℂ) - s - 1) / (L : ℂ)) +
        c1 * (J1 0 + J2 0 - (x : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ) +
          (T : ℂ) ^ ((0 : ℂ) - s - 1) / (L : ℂ)) := by ring
  rw [hcombine, hB2, hB1, hB0]
  dsimp only [c0, c1]
  field_simp [hs, hs1, hs_sub_one, h1s, hxden, hb2, hb1, hb0] <;> ring

private lemma integrableOn_u_E_mul_m4w7z {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b)) {s : ℂ} :
    IntegrableOn (fun u : ℝ => (u : ℂ) *
      ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
      f u) (Set.Ioc a b) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hu.1)
  have hlin : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.continuousOn
  have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-1 : ℂ)) (Set.Icc a b) :=
    (cont_cpow_pos_m4w7z (-1)).mono hsub
  have hE : ContinuousOn (fun u : ℝ => (u : ℂ) *
      ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)))
      (Set.Icc a b) :=
    hlin.mul (((hlin.div_const 2).sub continuousOn_const).add
      (continuousOn_const.mul hcp))
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) *
      ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
      f u) (Set.Icc a b) := hE.mul hfcont
  have hcont_uIcc : ContinuousOn (fun u : ℝ => (u : ℂ) *
      ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
      f u) (Set.uIcc a b) := by
    rwa [Set.uIcc_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hcont_uIcc.intervalIntegrable

private lemma integrableOn_u_zsum_mul_m4w7z
    {a b T : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ C) :
    IntegrableOn (fun u : ℝ =>
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) (Set.Ioc a b) := by
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1, ha])
  let F : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ → ℂ := fun ρ u =>
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u
  have hFcont : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ContinuousOn (F ρ) (Set.Icc a b) := by
    intro ρ
    have hz : ContinuousOn (fun u : ℝ =>
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) (Set.Icc a b) := by
      unfold LeanLab.PNTPort.ExplicitPsi1.zterm
      refine ContinuousOn.mul continuousOn_const ?_
      exact ((cont_cpow_pos_m4w7z (ρ : ℂ)).mono hsubIoi).div_const _
    have hlin : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.continuousOn
    exact (hlin.mul hz).mul hfcont
  have hbound : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ∀ u ∈ Set.Icc a b, ‖F ρ u‖ ≤ (T ^ 2 * C) *
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
    intro ρ u hu
    have hu1 : 1 ≤ u := by linarith [hu.1, ha]
    have huT : u ≤ T := le_trans hu.2 hbT
    have h1 := norm_u_zterm_le_m4w7z hu1 huT ρ
    have h2 := hfb u hu
    dsimp only [F]
    rw [norm_mul]
    calc ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)‖ * ‖f u‖
        ≤ (T ^ 2 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) * C :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg (sq_nonneg T) (LeanLab.PNTPort.ExplicitPsi1.hw_nonneg _))
      _ = T ^ 2 * C * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by ring
  have hcont_tsum : ContinuousOn (fun u : ℝ => ∑' ρ, F ρ u) (Set.Icc a b) := by
    refine continuousOn_tsum (u := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        (T ^ 2 * C) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
      hFcont (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left (T ^ 2 * C))
      (fun ρ u hu => hbound ρ u hu)
  have hcont_target : ContinuousOn (fun u : ℝ =>
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) (Set.Icc a b) := by
    refine hcont_tsum.congr (fun u hu => ?_)
    dsimp only [F]
    calc (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u
        = (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * ((u : ℂ) * f u) := by ring
      _ = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * ((u : ℂ) * f u) := by
          rw [← tsum_mul_right]
      _ = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u := by
          apply tsum_congr; intro ρ; ring
  have hcont_uIcc : ContinuousOn (fun u : ℝ =>
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) (Set.uIcc a b) := by
    rwa [Set.uIcc_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hcont_uIcc.intervalIntegrable

private lemma integrableOn_u_ttermsum_mul_m4w7z
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ C) :
    IntegrableOn (fun u : ℝ =>
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) (Set.Ioc a b) := by
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1, ha])
  let F : ℕ → ℝ → ℂ := fun k u =>
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u
  have hFcont : ∀ k : ℕ, ContinuousOn (F k) (Set.Icc a b) := by
    intro k
    have ht : ContinuousOn (fun u : ℝ =>
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) (Set.Icc a b) := by
      unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
      exact ((cont_cpow_pos_m4w7z (-2 * ((k : ℂ) + 1))).mono hsubIoi).div_const _
    have hlin : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.continuousOn
    exact (hlin.mul ht).mul hfcont
  have hbound : ∀ k : ℕ, ∀ u ∈ Set.Icc a b, ‖F k u‖ ≤ C *
      (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by
    intro k u hu
    have hu1 : 1 ≤ u := by linarith [hu.1, ha]
    have h1 := norm_u_tterm_le_m4w7z hu1 k
    have h2 := hfb u hu
    dsimp only [F]
    rw [norm_mul]
    calc ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k‖ * ‖f u‖
        ≤ (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) * C :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by ring
  have hcont_tsum : ContinuousOn (fun u : ℝ => ∑' k : ℕ, F k u) (Set.Icc a b) := by
    refine continuousOn_tsum (u := fun k : ℕ => C *
        (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖))
      hFcont (summable_inv_triv_m4w7z.mul_left C) (fun k u hu => hbound k u hu)
  have hcont_target : ContinuousOn (fun u : ℝ =>
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) (Set.Icc a b) := by
    refine hcont_tsum.congr (fun u hu => ?_)
    dsimp only [F]
    calc (u : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u
        = (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) *
            ((u : ℂ) * f u) := by ring
      _ = ∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
            ((u : ℂ) * f u) := by rw [← tsum_mul_right]
      _ = ∑' k : ℕ, (u : ℂ) *
            LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u := by
          apply tsum_congr; intro k; ring
  have hcont_uIcc : ContinuousOn (fun u : ℝ =>
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) (Set.uIcc a b) := by
    rwa [Set.uIcc_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hcont_uIcc.intervalIntegrable

private lemma setIntegral_u_zsum_mul_m4w7z
    {a b T : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ C) :
    IntegrableOn (fun u : ℝ =>
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) (Set.Ioc a b) ∧
    Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ∫ u in Set.Ioc a b,
        (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u) ∧
    (∫ u in Set.Ioc a b,
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ∫ u in Set.Ioc a b,
          (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u := by
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1, ha])
  let F : LeanLab.PNTPort.ExplicitPsi1.Zall → ℝ → ℂ := fun ρ u =>
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u
  have hFcont : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ContinuousOn (F ρ) (Set.Icc a b) := by
    intro ρ
    have hz : ContinuousOn (fun u : ℝ =>
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) (Set.Icc a b) := by
      unfold LeanLab.PNTPort.ExplicitPsi1.zterm
      refine ContinuousOn.mul continuousOn_const ?_
      exact ((cont_cpow_pos_m4w7z (ρ : ℂ)).mono hsubIoi).div_const _
    have hlin : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.continuousOn
    exact (hlin.mul hz).mul hfcont
  have hFint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      IntegrableOn (F ρ) (Set.Ioc a b) := by
    intro ρ
    have hcu : ContinuousOn (F ρ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hFcont ρ
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hcu.intervalIntegrable
  have hFbound : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ∀ u ∈ Set.Ioc a b, ‖F ρ u‖ ≤ (T ^ 2 * C) *
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
    intro ρ u hu
    have huIcc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
    have hu1 : 1 ≤ u := by linarith [huIcc.1, ha]
    have huT : u ≤ T := le_trans huIcc.2 hbT
    have h1 := norm_u_zterm_le_m4w7z hu1 huT ρ
    have h2 := hfb u huIcc
    dsimp only [F]
    rw [norm_mul]
    calc ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)‖ * ‖f u‖
        ≤ (T ^ 2 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) * C :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg (sq_nonneg T) (LeanLab.PNTPort.ExplicitPsi1.hw_nonneg _))
      _ = T ^ 2 * C * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by ring
  let Kc : ℝ := (b - a) * T ^ 2 * C
  have hKc0 : 0 ≤ Kc := by
    dsimp only [Kc]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have hint_bound : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (∫ u in Set.Ioc a b, ‖F ρ u‖) ≤ Kc *
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
    intro ρ
    have hnormint : IntegrableOn (fun u : ℝ => ‖F ρ u‖) (Set.Ioc a b) := (hFint ρ).norm
    have hconst : IntegrableOn (fun _ : ℝ => (T ^ 2 * C) *
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) (Set.Ioc a b) :=
      integrableOn_const (μ := volume) (s := Set.Ioc a b)
        (C := (T ^ 2 * C) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
        measure_Ioc_lt_top.ne
    have hmono := setIntegral_mono_on hnormint hconst measurableSet_Ioc
      (fun u hu => hFbound ρ u hu)
    have hvol : volume.real (Set.Ioc a b) = b - a := Real.volume_real_Ioc_of_le hab
    have hval : (∫ _ in Set.Ioc a b, (T ^ 2 * C) *
        LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) =
        (b - a) * ((T ^ 2 * C) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) := by
      rw [setIntegral_const, smul_eq_mul, hvol]
    calc (∫ u in Set.Ioc a b, ‖F ρ u‖)
        ≤ ∫ _ in Set.Ioc a b, (T ^ 2 * C) *
            LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := hmono
      _ = (b - a) * ((T ^ 2 * C) * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ)) := hval
      _ = Kc * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
          dsimp only [Kc]; ring
  have hsum_int : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ∫ u in Set.Ioc a b, ‖F ρ u‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hint_bound (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left Kc)
  haveI : Countable (LeanLab.PNTPort.ExplicitPsi1.Zall) := zall_countable_m4w7z
  have hlin := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc a b)) (F := F) hFint hsum_int
  have hEqFun : Set.EqOn (fun u : ℝ =>
      (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u)
      (fun u : ℝ => ∑' ρ, F ρ u) (Set.Ioc a b) := by
    intro u hu
    dsimp only [F]
    calc (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u
        = (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * ((u : ℂ) * f u) := by ring
      _ = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * ((u : ℂ) * f u) := by
          rw [← tsum_mul_right]
      _ = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f u := by
          apply tsum_congr; intro ρ; ring
  have hsum_complex : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ∫ u in Set.Ioc a b, F ρ u) :=
    Summable.of_norm_bounded (g := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        ∫ u in Set.Ioc a b, ‖F ρ u‖) hsum_int
      (fun ρ => norm_integral_le_integral_norm (F ρ))
  refine ⟨integrableOn_u_zsum_mul_m4w7z ha hab hbT hfcont C hC hfb,
    by simpa only [F] using hsum_complex, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hEqFun, ← hlin]

private lemma setIntegral_u_ttermsum_mul_m4w7z
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ C) :
    IntegrableOn (fun u : ℝ =>
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) (Set.Ioc a b) ∧
    Summable (fun k : ℕ =>
      ∫ u in Set.Ioc a b,
        (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u) ∧
    (∫ u in Set.Ioc a b,
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) =
      ∑' k : ℕ,
        ∫ u in Set.Ioc a b,
          (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u := by
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1, ha])
  let F : ℕ → ℝ → ℂ := fun k u =>
    (u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u
  have hFcont : ∀ k : ℕ, ContinuousOn (F k) (Set.Icc a b) := by
    intro k
    have ht : ContinuousOn (fun u : ℝ =>
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) (Set.Icc a b) := by
      unfold LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm
      exact ((cont_cpow_pos_m4w7z (-2 * ((k : ℂ) + 1))).mono hsubIoi).div_const _
    have hlin : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.continuousOn
    exact (hlin.mul ht).mul hfcont
  have hFint : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioc a b) := by
    intro k
    have hcu : ContinuousOn (F k) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hFcont k
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hcu.intervalIntegrable
  have hFbound : ∀ k : ℕ, ∀ u ∈ Set.Ioc a b, ‖F k u‖ ≤ C *
      (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by
    intro k u hu
    have huIcc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
    have hu1 : 1 ≤ u := by linarith [huIcc.1, ha]
    have h1 := norm_u_tterm_le_m4w7z hu1 k
    have h2 := hfb u huIcc
    dsimp only [F]
    rw [norm_mul]
    calc ‖(u : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k‖ * ‖f u‖
        ≤ (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) * C :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by ring
  have hint_bound : ∀ k : ℕ, (∫ u in Set.Ioc a b, ‖F k u‖) ≤
      ((b - a) * C) *
        (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by
    intro k
    have hnormint : IntegrableOn (fun u : ℝ => ‖F k u‖) (Set.Ioc a b) := (hFint k).norm
    have hconst : IntegrableOn (fun _ : ℝ => C *
        (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)) (Set.Ioc a b) :=
      integrableOn_const (μ := volume) (s := Set.Ioc a b)
        (C := C * (1 / ‖(-(2 * ((k : ℂ) + 1))) *
          (-(2 * ((k : ℂ) + 1)) + 1)‖)) measure_Ioc_lt_top.ne
    have hmono := setIntegral_mono_on hnormint hconst measurableSet_Ioc
      (fun u hu => hFbound k u hu)
    have hvol : volume.real (Set.Ioc a b) = b - a := Real.volume_real_Ioc_of_le hab
    have hval : (∫ _ in Set.Ioc a b, C *
        (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖)) =
        (b - a) * (C * (1 / ‖(-(2 * ((k : ℂ) + 1))) *
          (-(2 * ((k : ℂ) + 1)) + 1)‖)) := by
      rw [setIntegral_const, smul_eq_mul, hvol]
    calc (∫ u in Set.Ioc a b, ‖F k u‖)
        ≤ ∫ _ in Set.Ioc a b, C *
            (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := hmono
      _ = (b - a) * (C * (1 / ‖(-(2 * ((k : ℂ) + 1))) *
            (-(2 * ((k : ℂ) + 1)) + 1)‖)) := hval
      _ = ((b - a) * C) *
            (1 / ‖(-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1)‖) := by ring
  have hsum_int : Summable (fun k : ℕ => ∫ u in Set.Ioc a b, ‖F k u‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hint_bound (summable_inv_triv_m4w7z.mul_left ((b - a) * C))
  have hlin := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc a b)) (F := F) hFint hsum_int
  have hEqFun : Set.EqOn (fun u : ℝ =>
      (u : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u)
      (fun u : ℝ => ∑' k, F k u) (Set.Ioc a b) := by
    intro u hu
    dsimp only [F]
    calc (u : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u
        = (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) *
            ((u : ℂ) * f u) := by ring
      _ = ∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
            ((u : ℂ) * f u) := by rw [← tsum_mul_right]
      _ = ∑' k : ℕ, (u : ℂ) *
            LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f u := by
          apply tsum_congr; intro k; ring
  have hsum_complex : Summable (fun k : ℕ =>
      ∫ u in Set.Ioc a b, F k u) :=
    Summable.of_norm_bounded (g := fun k : ℕ =>
        ∫ u in Set.Ioc a b, ‖F k u‖) hsum_int
      (fun k => norm_integral_le_integral_norm (F k))
  refine ⟨integrableOn_u_ttermsum_mul_m4w7z ha hab hfcont C hC hfb,
    by simpa only [F] using hsum_complex, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hEqFun, ← hlin]

private lemma setIntegral_u_F_eq_split_m4w7z
    {a b T : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {f : ℝ → ℂ} (hfcont : ContinuousOn f (Set.Icc a b))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ C) :
    (∫ u in Set.Ioc a b, (u : ℂ) *
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f u) =
    (∫ u in Set.Ioc a b, (u : ℂ) *
      ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) *
      f u)
    - (∫ u in Set.Ioc a b, (u : ℂ) *
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u)
    - (∫ u in Set.Ioc a b, (u : ℂ) *
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) := by
  have hsubIoi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1, ha])
  have hEint := integrableOn_u_E_mul_m4w7z hab (by linarith) hfcont (s := 0)
  have hZint := (setIntegral_u_zsum_mul_m4w7z (a := a) (b := b) (T := T)
    ha hab hbT hfcont C hC hfb).1
  have hKint := (setIntegral_u_ttermsum_mul_m4w7z (a := a) (b := b)
    ha hab hfcont C hC hfb).1
  have hEqFun : Set.EqOn (fun u : ℝ => (u : ℂ) *
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) * f u)
      (fun u : ℝ =>
        (u : ℂ) * ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
          (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) * f u
        - (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u
        - (u : ℂ) * (∑' k : ℕ,
            LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f u) (Set.Ioc a b) := by
    intro u hu
    have hu1 : (1 : ℝ) < u := lt_of_le_of_lt ha hu.1
    have hform := LeanLab.PNTPort.ExplicitPsi1.Trivial.explicit_formula_psi1_trivial hu1
    dsimp only
    rw [hform]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hEqFun]
  have hsub1 : IntegrableOn (fun u : ℝ =>
      (u : ℂ) * ((u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
        (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)) * f u
      - (u : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f u) (Set.Ioc a b) :=
    hEint.sub hZint
  rw [integral_sub hsub1 hKint, integral_sub hEint hZint]

private lemma selberg_Z_contrib_m4w7z (hRH : RiemannHypothesis) {T L x : ℝ} {s : ℂ}
    (hT0 : 0 < T) (hL0 : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1p : 1 < x) (hxT : x ≤ T) (hsre : s.re = 1)
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (-(∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2))) -
      (∫ u in Set.Ioc x T, (u : ℂ) *
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)))
      + (x : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      - (T : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ)) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ)) =
    - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
          (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
            ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
            s * (s + 1) / ((ρ : ℂ) - s))) := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hT1 : 1 ≤ T := le_trans hx1 hxT
  have hxT1 : 1 ≤ T := hT1
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  have hsub1 : Set.Icc (1 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1])
  have hf1cont : ContinuousOn f1 (Set.Icc (1 : ℝ) x) :=
    continuousOn_const.mul ((cont_cpow_pos_m4w7z (-s - 2)).mono hsub1)
  have hsub2 : Set.Icc x T ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos hu.1)
  have hlrcont : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
      (Set.Icc x T) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hxpos hu.1
    exact (hasDerivAt_log_div_m4w7z hT0 hL0 hu0).ofReal_comp.continuousAt.continuousWithinAt
  have hf2cont : ContinuousOn f2 (Set.Icc x T) := by
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.Icc x T) :=
      (cont_cpow_pos_m4w7z (-s - 2)).mono hsub2
    exact (continuousOn_const.mul hcp).add ((continuousOn_const.mul hlrcont).mul hcp)
  let C1 : ℝ := ‖s * (s + 1)‖
  have hC10 : 0 ≤ C1 := norm_nonneg _
  have hfb1 : ∀ u ∈ Set.Icc (1 : ℝ) x, ‖f1 u‖ ≤ C1 := by
    intro u hu
    exact norm_f1_le_m4w7z hsre hu.1
  let C2 : ℝ := ‖(2 * s + 1) / (L : ℂ)‖ + ‖s * (s + 1)‖ * (Real.log T / L)
  have hC20 : 0 ≤ C2 := by
    dsimp only [C2]
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (div_nonneg (Real.log_nonneg hT1) hL0.le))
  have hfb2 : ∀ u ∈ Set.Icc x T, ‖f2 u‖ ≤ C2 := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hx1 hu.1
    exact norm_f2_le_m4w7z hL0 hT1 hsre hu1 hu.2
  have hZ1 := setIntegral_u_zsum_mul_m4w7z (a := (1 : ℝ)) (b := x) (T := T)
    le_rfl hx1 hxT (f := f1) hf1cont C1 hC10 hfb1
  have hZ2 := setIntegral_u_zsum_mul_m4w7z (a := x) (b := T) (T := T)
    hx1 hxT le_rfl (f := f2) hf2cont C2 hC20 hfb2
  let A1 : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    ∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f1 u
  let A2 : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    ∫ u in Set.Ioc x T, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) * f2 u
  let Bx : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) *
      (x : ℂ) ^ (-s - 1) / (L : ℂ)
  let BT : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ) *
      (T : ℂ) ^ (-s - 1) / (L : ℂ)
  have hA1s : Summable A1 := by simpa only [A1, f1] using hZ1.2.1
  have hA2s : Summable A2 := by simpa only [A2, f2] using hZ2.2.1
  have hBxs : Summable Bx := by
    have h := (LeanLab.PNTPort.ExplicitPsi1.summable_zterm hxpos).mul_left
      ((x : ℂ) * (x : ℂ) ^ (-s - 1) / (L : ℂ))
    refine h.congr (fun ρ => ?_)
    dsimp only [Bx]
    ring
  have hBTs : Summable BT := by
    have h := (LeanLab.PNTPort.ExplicitPsi1.summable_zterm hT0).mul_left
      ((T : ℂ) * (T : ℂ) ^ (-s - 1) / (L : ℂ))
    refine h.congr (fun ρ => ?_)
    dsimp only [BT]
    ring
  have hInt1 : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f1 u) = ∑' ρ, A1 ρ := by
    simpa only [A1, f1] using hZ1.2.2
  have hInt2 : (∫ u in Set.Ioc x T, (u : ℂ) *
      (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)) * f2 u) = ∑' ρ, A2 ρ := by
    simpa only [A2, f2] using hZ2.2.2
  have hBxeq : (x : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) = ∑' ρ, Bx ρ := by
    rw [show (x : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ) =
        ((x : ℂ) * (x : ℂ) ^ (-s - 1) / (L : ℂ)) *
          (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ)) by ring]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ρ
    dsimp only [Bx]
    ring
  have hBTeq : (T : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ)) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) = ∑' ρ, BT ρ := by
    rw [show (T : ℂ) * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ)) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
        ((T : ℂ) * (T : ℂ) ^ (-s - 1) / (L : ℂ)) *
          (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ)) by ring]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ρ
    dsimp only [BT]
    ring
  have hcombine : -(∑' ρ, A1 ρ) - (∑' ρ, A2 ρ) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ) =
      ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (-(A1 ρ + A2 ρ) + Bx ρ - BT ρ) := by
    have hA12s : Summable (fun ρ => A1 ρ + A2 ρ) := hA1s.add hA2s
    have hnegA12s : Summable (fun ρ => -(A1 ρ + A2 ρ)) := hA12s.neg
    have hNABx_s : Summable (fun ρ => -(A1 ρ + A2 ρ) + Bx ρ) :=
      hnegA12s.add hBxs
    calc -(∑' ρ, A1 ρ) - (∑' ρ, A2 ρ) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ)
        = -(∑' ρ, A1 ρ + ∑' ρ, A2 ρ) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ) := by ring
      _ = -(∑' ρ, (A1 ρ + A2 ρ)) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ) := by
          rw [hA1s.tsum_add hA2s]
      _ = (∑' ρ, -(A1 ρ + A2 ρ)) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ) := by
          rw [tsum_neg]
      _ = (∑' ρ, (-(A1 ρ + A2 ρ) + Bx ρ)) - (∑' ρ, BT ρ) := by
          rw [← hnegA12s.tsum_add hBxs]
      _ = ∑' ρ, (-(A1 ρ + A2 ρ) + Bx ρ - BT ρ) := by
          rw [← hNABx_s.tsum_sub hBTs]
  rw [hInt1, hInt2, hBxeq, hBTeq]
  change -(∑' ρ, A1 ρ) - (∑' ρ, A2 ρ) + (∑' ρ, Bx ρ) - (∑' ρ, BT ρ) = _
  rw [hcombine]
  have hpoint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      -(A1 ρ + A2 ρ) + Bx ρ - BT ρ =
        - (((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
          (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
            ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
            s * (s + 1) / ((ρ : ℂ) - s))) := by
    intro ρ
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hb : (ρ : ℂ) - s ≠ 0 := by
      intro h0
      have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re] at h
      linarith [hreρ, hsre]
    have hbr := zterm_bracket_net_m4w7z (T := T) (L := L) (x := x) (s := s)
      hT0 hL0 hxdef hx1 hxT hs hs1 ρ hb
    dsimp only [A1, A2, Bx, BT, f1, f2]
    have hbr' : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) *
          (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
        (∫ u in Set.Ioc x T, (u : ℂ) *
          LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ) *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
              (u : ℂ) ^ (-s - 2))) -
        (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm x (ρ : ℂ) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ) +
        (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.zterm T (ρ : ℂ) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
          (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
            ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
            s * (s + 1) / ((ρ : ℂ) - s)) := hbr
    linear_combination -hbr'
  calc ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        (-(A1 ρ + A2 ρ) + Bx ρ - BT ρ)
      = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          - (((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
            (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
              ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
              s * (s + 1) / ((ρ : ℂ) - s))) := tsum_congr hpoint
    _ = - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
          (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
            ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
            s * (s + 1) / ((ρ : ℂ) - s))) := tsum_neg

private lemma selberg_K_contrib_m4w7z {T L x : ℝ} {s : ℂ}
    (hT0 : 0 < T) (hL0 : 0 < L) (hxdef : x = T / Real.exp L)
    (hx1p : 1 < x) (hxT : x ≤ T) (hsre : s.re = 1)
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (-(∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
        (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) *
        (s * (s + 1) * (u : ℂ) ^ (-s - 2))) -
      (∫ u in Set.Ioc x T, (u : ℂ) *
        (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) *
        (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
          (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)))
      + (x : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ)
      - (T : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ)) =
    - (∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
              ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
            ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
              (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
            s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s))) := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hT1 : 1 ≤ T := le_trans hx1 hxT
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  have hsub1 : Set.Icc (1 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1])
  have hf1cont : ContinuousOn f1 (Set.Icc (1 : ℝ) x) :=
    continuousOn_const.mul ((cont_cpow_pos_m4w7z (-s - 2)).mono hsub1)
  have hsub2 : Set.Icc x T ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos hu.1)
  have hlrcont : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
      (Set.Icc x T) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hxpos hu.1
    exact (hasDerivAt_log_div_m4w7z hT0 hL0 hu0).ofReal_comp.continuousAt.continuousWithinAt
  have hf2cont : ContinuousOn f2 (Set.Icc x T) := by
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.Icc x T) :=
      (cont_cpow_pos_m4w7z (-s - 2)).mono hsub2
    exact (continuousOn_const.mul hcp).add ((continuousOn_const.mul hlrcont).mul hcp)
  let C1 : ℝ := ‖s * (s + 1)‖
  have hC10 : 0 ≤ C1 := norm_nonneg _
  have hfb1 : ∀ u ∈ Set.Icc (1 : ℝ) x, ‖f1 u‖ ≤ C1 := by
    intro u hu
    exact norm_f1_le_m4w7z hsre hu.1
  let C2 : ℝ := ‖(2 * s + 1) / (L : ℂ)‖ + ‖s * (s + 1)‖ * (Real.log T / L)
  have hC20 : 0 ≤ C2 := by
    dsimp only [C2]
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (div_nonneg (Real.log_nonneg hT1) hL0.le))
  have hfb2 : ∀ u ∈ Set.Icc x T, ‖f2 u‖ ≤ C2 := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hx1 hu.1
    exact norm_f2_le_m4w7z hL0 hT1 hsre hu1 hu.2
  have hK1 := setIntegral_u_ttermsum_mul_m4w7z (a := (1 : ℝ)) (b := x)
    le_rfl hx1 (f := f1) hf1cont C1 hC10 hfb1
  have hK2 := setIntegral_u_ttermsum_mul_m4w7z (a := x) (b := T)
    hx1 hxT (f := f2) hf2cont C2 hC20 hfb2
  let A1 : ℕ → ℂ := fun k =>
    ∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f1 u
  let A2 : ℕ → ℂ := fun k =>
    ∫ u in Set.Ioc x T, (u : ℂ) *
      LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k * f2 u
  let Bx : ℕ → ℂ := fun k =>
    (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k *
      (x : ℂ) ^ (-s - 1) / (L : ℂ)
  let BT : ℕ → ℂ := fun k =>
    (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k *
      (T : ℂ) ^ (-s - 1) / (L : ℂ)
  have hA1s : Summable A1 := by simpa only [A1, f1] using hK1.2.1
  have hA2s : Summable A2 := by simpa only [A2, f2] using hK2.2.1
  have hBxs : Summable Bx := by
    have h := (LeanLab.PNTPort.ExplicitPsi1.Trivial.summable_tterm hx1).mul_left
      ((x : ℂ) * (x : ℂ) ^ (-s - 1) / (L : ℂ))
    refine h.congr (fun k => ?_)
    dsimp only [Bx]
    ring
  have hBTs : Summable BT := by
    have h := (LeanLab.PNTPort.ExplicitPsi1.Trivial.summable_tterm hT1).mul_left
      ((T : ℂ) * (T : ℂ) ^ (-s - 1) / (L : ℂ))
    refine h.congr (fun k => ?_)
    dsimp only [BT]
    ring
  have hInt1 : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f1 u) =
      ∑' k, A1 k := by
    simpa only [A1, f1] using hK1.2.2
  have hInt2 : (∫ u in Set.Ioc x T, (u : ℂ) *
      (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k) * f2 u) =
      ∑' k, A2 k := by
    simpa only [A2, f2] using hK2.2.2
  have hBxeq : (x : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) = ∑' k, Bx k := by
    rw [show (x : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) *
          (x : ℂ) ^ (-s - 1) / (L : ℂ) =
        ((x : ℂ) * (x : ℂ) ^ (-s - 1) / (L : ℂ)) *
          (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k) by ring]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [Bx]
    ring
  have hBTeq : (T : ℂ) * (∑' k : ℕ,
        LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) = ∑' k, BT k := by
    rw [show (T : ℂ) * (∑' k : ℕ,
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k) *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
        ((T : ℂ) * (T : ℂ) ^ (-s - 1) / (L : ℂ)) *
          (∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k) by ring]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [BT]
    ring
  have hcombine : -(∑' k, A1 k) - (∑' k, A2 k) + (∑' k, Bx k) - (∑' k, BT k) =
      ∑' k : ℕ, (-(A1 k + A2 k) + Bx k - BT k) := by
    have hA12s : Summable (fun k => A1 k + A2 k) := hA1s.add hA2s
    have hnegA12s : Summable (fun k => -(A1 k + A2 k)) := hA12s.neg
    have hNABx_s : Summable (fun k => -(A1 k + A2 k) + Bx k) :=
      hnegA12s.add hBxs
    calc -(∑' k, A1 k) - (∑' k, A2 k) + (∑' k, Bx k) - (∑' k, BT k)
        = -(∑' k, A1 k + ∑' k, A2 k) + (∑' k, Bx k) - (∑' k, BT k) := by ring
      _ = -(∑' k, (A1 k + A2 k)) + (∑' k, Bx k) - (∑' k, BT k) := by
          rw [hA1s.tsum_add hA2s]
      _ = (∑' k, -(A1 k + A2 k)) + (∑' k, Bx k) - (∑' k, BT k) := by
          rw [tsum_neg]
      _ = (∑' k, (-(A1 k + A2 k) + Bx k)) - (∑' k, BT k) := by
          rw [← hnegA12s.tsum_add hBxs]
      _ = ∑' k, (-(A1 k + A2 k) + Bx k - BT k) := by
          rw [← hNABx_s.tsum_sub hBTs]
  rw [hInt1, hInt2, hBxeq, hBTeq]
  change -(∑' k, A1 k) - (∑' k, A2 k) + (∑' k, Bx k) - (∑' k, BT k) = _
  rw [hcombine]
  have hpoint : ∀ k : ℕ,
      -(A1 k + A2 k) + Bx k - BT k =
        - ((1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
              ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
            ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
              (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
            s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s))) := by
    intro k
    have hb : (-(2 * ((k : ℂ) + 1))) - s ≠ 0 := by
      intro h0
      have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re, Complex.neg_re,
        Complex.mul_re, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_re, Complex.one_re,
        Complex.natCast_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero] at h
      have hk := Nat.cast_nonneg (α := ℝ) k
      linarith [hsre, hk]
    have hbr := tterm_bracket_net_m4w7z (T := T) (L := L) (x := x) (s := s)
      hT0 hL0 hxdef hx1 hxT hs hs1 k hb
    dsimp only [A1, A2, Bx, BT, f1, f2]
    have hbr' : (∫ u in Set.Ioc (1 : ℝ) x, (u : ℂ) *
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
          (s * (s + 1) * (u : ℂ) ^ (-s - 2))) +
        (∫ u in Set.Ioc x T, (u : ℂ) *
          LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k *
          (((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
            (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) *
              (u : ℂ) ^ (-s - 2))) -
        (x : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm x k *
          (x : ℂ) ^ (-s - 1) / (L : ℂ) +
        (T : ℂ) * LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm T k *
          (T : ℂ) ^ (-s - 1) / (L : ℂ) =
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
              ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
            ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
              (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
            s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s)) := hbr
    linear_combination -hbr'
  calc ∑' k : ℕ, (-(A1 k + A2 k) + Bx k - BT k)
      = ∑' k : ℕ, - ((1 / ((-(2 * ((k : ℂ) + 1))) *
            (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
              ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
            ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
              (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
            s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s))) := tsum_congr hpoint
    _ = - (∑' k : ℕ,
        (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
          ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
              ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
            ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
              (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
            s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s))) := tsum_neg

private lemma selberg_const_bracket_eq_m4w7z (hRH : RiemannHypothesis)
    (t : ℝ) (ht : 1 ≤ t) {s : ℂ} (hsdef : s = 1 + t * Complex.I) :
    s * (s + 1) *
      (1 / (2 * (1 - s)) + (deriv riemannZeta 0 / riemannZeta 0) / s -
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) +
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ)))) +
        (∑' k : ℕ,
          (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (1 / (s - (-(2 * ((k : ℂ) + 1))))))) =
    deriv riemannZeta s / riemannZeta s := by
  have hsre : s.re = 1 := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs0 : s ≠ 0 := by
    intro h0; have h := congrArg Complex.re h0; simp [hsre] at h
  have hs1 : s + 1 ≠ 0 := by
    intro h0; have h := congrArg Complex.re h0; simp [hsre] at h
  have hsminus1 : s - 1 ≠ 0 := by
    intro h0; have h := congrArg Complex.im h0; simp [hsim] at h; linarith
  let SC : ℂ := ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
    ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ)))
  let SD : ℂ := ∑' k : ℕ,
    (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
      (1 / (s - (-(2 * ((k : ℂ) + 1)))))
  have hint := integrated_identity_re_one_m4w7z hRH t ht
  rw [← hsdef] at hint
  have hint' : -deriv riemannZeta s / riemannZeta s / (s * (s + 1)) =
      1 / (2 * (s - 1)) - (Real.log (2 * Real.pi) : ℂ) / s +
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) - SC - SD := by
    simpa only [SC, SD] using hint
  have h1s : (1 : ℂ) - s ≠ 0 := by
    intro h0
    apply hsminus1
    linear_combination -h0
  have hBeq :
      (1 / (2 * (1 - s)) + (Real.log (2 * Real.pi) : ℂ) / s -
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) + SC + SD) =
      -(1 / (2 * (s - 1)) - (Real.log (2 * Real.pi) : ℂ) / s +
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) - SC - SD) := by
    field_simp [hs0, hs1, hsminus1, h1s] <;> ring
  have hsprod : s * (s + 1) ≠ 0 := mul_ne_zero hs0 hs1
  rw [deriv_zeta_zero_eq_log2pi_m4w7z]
  change s * (s + 1) *
      (1 / (2 * (1 - s)) + (Real.log (2 * Real.pi) : ℂ) / s -
        (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) + SC + SD) =
    deriv riemannZeta s / riemannZeta s
  rw [hBeq]
  calc s * (s + 1) *
        (-(1 / (2 * (s - 1)) - (Real.log (2 * Real.pi) : ℂ) / s +
          (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) - SC - SD))
      = -(s * (s + 1)) *
        (1 / (2 * (s - 1)) - (Real.log (2 * Real.pi) : ℂ) / s +
          (deriv riemannZeta (-1) / riemannZeta (-1)) / (s + 1) - SC - SD) := by ring
    _ = -(s * (s + 1)) * (-deriv riemannZeta s / riemannZeta s / (s * (s + 1))) := by
        rw [hint']
    _ = deriv riemannZeta s / riemannZeta s := by
        field_simp [hsprod] <;> ring

private lemma zall_net_decomp_m4w7z (hRH : RiemannHypothesis)
    (t L x T : ℝ) {s : ℂ} (hsdef : s = 1 + t * Complex.I)
    (hL : 0 < L) (hx1 : 1 ≤ x) (hT1 : 1 ≤ T) :
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
        ((ρ : ℂ) * ((ρ : ℂ) + 1))) *
        (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
          ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
          s * (s + 1) / ((ρ : ℂ) - s))) =
    (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        (((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) /
          ((L : ℂ) * ((ρ : ℂ) - s) ^ 2))) +
      s * (s + 1) *
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
            ((ρ : ℂ) * ((ρ : ℂ) + 1))) * (1 / (s - (ρ : ℂ)))) := by
  have hsre : s.re = 1 := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  let C : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) /
      ((ρ : ℂ) * ((ρ : ℂ) + 1))
  let KZ : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      (((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) /
        ((L : ℂ) * ((ρ : ℂ) - s) ^ 2))
  let CD : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    C ρ * (1 / (s - (ρ : ℂ)))
  let N : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    C ρ * (((((ρ : ℂ) + 1) * (ρ : ℂ)) / ((L : ℂ) * ((ρ : ℂ) - s) ^ 2)) *
      ((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) -
      s * (s + 1) / ((ρ : ℂ) - s))
  change (∑' ρ, N ρ) = (∑' ρ, KZ ρ) + s * (s + 1) * (∑' ρ, CD ρ)
  have hbase := zeroKernel_summable_m4w7z hRH (1 / 4 : ℝ) t (by norm_num)
  let B0 : ℝ := (T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ)) / L
  have hKZsum : Summable KZ := by
    refine Summable.of_norm_bounded (g := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        B0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (1 / 4 + (t - (ρ : ℂ).im) ^ 2)))
      (hbase.mul_left B0) (fun ρ => ?_)
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    set w : ℂ := (ρ : ℂ) - s with hwdef
    have hwre : w.re = -(1 / 2 : ℝ) := by
      rw [hwdef]
      simp [hsre, hreρ] <;> norm_num
    have hwim : w.im = (ρ : ℂ).im - t := by
      rw [hwdef]
      simp only [Complex.sub_im, hsim]
    have hw_sq : ‖w‖ ^ 2 = 1 / 4 + (t - (ρ : ℂ).im) ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w)]
      simp only [Complex.normSq_apply, hwre, hwim]
      ring
    have hDpos : 0 < 1 / 4 + (t - (ρ : ℂ).im) ^ 2 := by positivity
    have hnum : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ ≤
        T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ) := by
      have h1 := norm_sub_le ((T : ℂ) ^ w) ((x : ℂ) ^ w)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, hwre] at h1
      exact h1
    have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    dsimp only [KZ]
    rw [← hwdef]
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, hw_sq]
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * (1 / 4 + (t - (ρ : ℂ).im) ^ 2)))
        ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            ((T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ)) /
              (L * (1 / 4 + (t - (ρ : ℂ).im) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ hm0
          exact div_le_div_of_nonneg_right hnum (mul_nonneg hL.le (by positivity))
      _ = B0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
          dsimp only [B0]
          field_simp [hL.ne', hDpos.ne'] <;> ring
  have hCDsum : Summable CD := by
    refine Summable.of_norm_bounded (g := fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
        2 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ))
      (LeanLab.PNTPort.ExplicitPsi1.summable_hw.mul_left 2) (fun ρ => ?_)
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hnormge : (1 / 2 : ℝ) ≤ ‖s - (ρ : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (s - (ρ : ℂ))
      have hre : (s - (ρ : ℂ)).re = 1 / 2 := by
        simp only [Complex.sub_re, hsre, hreρ]
        norm_num
      simpa [hre] using h
    have hinvle : 1 / ‖s - (ρ : ℂ)‖ ≤ 2 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hnormge
      norm_num at this
      simpa [one_div] using this
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      linarith [ρ.2.2]
    have hDpos : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := by
      rw [norm_pos_iff]; exact mul_ne_zero hρ0 hρ1
    have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    dsimp only [CD, C]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_div, norm_one]
    calc ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) * (1 / ‖s - (ρ : ℂ)‖)
        ≤ ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) * 2 :=
          mul_le_mul_of_nonneg_left hinvle (by positivity)
      _ = 2 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by ring
      _ = 2 * LeanLab.PNTPort.ExplicitPsi1.hw (ρ : ℂ) := by
          rw [LeanLab.PNTPort.ExplicitPsi1.hw]
  have hpoint : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      N ρ = KZ ρ + s * (s + 1) * CD ρ := by
    intro ρ
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h0
      have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at h
      linarith [ρ.2.2]
    have hw0 : (ρ : ℂ) - s ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re, hreρ, hsre] at h
      norm_num at h
    have hsdiff : s - (ρ : ℂ) ≠ 0 := by
      intro h0; apply hw0; linear_combination -h0
    dsimp only [N, KZ, CD, C]
    field_simp [hρ0, hρ1, hw0, hsdiff, hL.ne'] <;> ring
  calc (∑' ρ, N ρ)
      = ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (KZ ρ + s * (s + 1) * CD ρ) := tsum_congr hpoint
    _ = (∑' ρ, KZ ρ) + ∑' ρ, s * (s + 1) * CD ρ :=
        hKZsum.tsum_add (hCDsum.mul_left (s * (s + 1)))
    _ = (∑' ρ, KZ ρ) + s * (s + 1) * (∑' ρ, CD ρ) := by
        rw [tsum_mul_left]

private lemma triv_net_decomp_m4w7z
    (t L x T : ℝ) {s : ℂ} (hsdef : s = 1 + t * Complex.I)
    (hL : 0 < L) (hx1 : 1 ≤ x) (hT1 : 1 ≤ T) :
    (∑' k : ℕ,
      (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
        ((((-(2 * ((k : ℂ) + 1))) + 1) * (-(2 * ((k : ℂ) + 1)))) /
            ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2) *
          ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
            (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) -
          s * (s + 1) / ((-(2 * ((k : ℂ) + 1))) - s))) =
    (∑' k : ℕ,
      ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
        (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) /
        ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2)) +
      s * (s + 1) *
        (∑' k : ℕ,
          (1 / ((-(2 * ((k : ℂ) + 1))) * (-(2 * ((k : ℂ) + 1)) + 1))) *
            (1 / (s - (-(2 * ((k : ℂ) + 1)))))) := by
  have hsre : s.re = 1 := by simp [hsdef]
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  let rk : ℕ → ℂ := fun k => -(2 * ((k : ℂ) + 1))
  let Δ : ℕ → ℂ := fun k => rk k * (rk k + 1)
  let Dk : ℕ → ℂ := fun k => 1 / Δ k
  let KT : ℕ → ℂ := fun k =>
    ((T : ℂ) ^ (rk k - s) - (x : ℂ) ^ (rk k - s)) /
      ((L : ℂ) * (rk k - s) ^ 2)
  let CD : ℕ → ℂ := fun k => Dk k * (1 / (s - rk k))
  let N : ℕ → ℂ := fun k =>
    Dk k * (((rk k + 1) * rk k) / ((L : ℂ) * (rk k - s) ^ 2) *
      ((T : ℂ) ^ (rk k - s) - (x : ℂ) ^ (rk k - s)) -
      s * (s + 1) / (rk k - s))
  change (∑' k, N k) = (∑' k, KT k) + s * (s + 1) * (∑' k, CD k)
  have hnormΔ : ∀ k : ℕ,
      ‖Δ k‖ = (2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) := by
    intro k
    have hΔcast : Δ k =
        (((2 * ((k : ℝ) + 1)) * (2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp only [Δ, rk]
      push_cast
      ring
    rw [hΔcast, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hKTsum : Summable KT := by
    refine Summable.of_norm_bounded (g := fun k : ℕ =>
        (2 / L) * (1 / ‖Δ k‖))
      (summable_inv_triv_m4w7z.mul_left (2 / L)) (fun k => ?_)
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    set w : ℂ := rk k - s with hwdef
    have hwre : w.re = -(2 * (k : ℝ) + 3) := by
      rw [hwdef]
      dsimp only [rk]
      simp [hsre] <;> ring
    have hw_sq_ge : (2 * (k : ℝ) + 3) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w)]
      simp only [Complex.normSq_apply]
      have hsqim : 0 ≤ w.im ^ 2 := sq_nonneg _
      rw [hwre]
      nlinarith [sq_nonneg w.im]
    have hnum : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ 2 := by
      have h1 := norm_sub_le ((T : ℂ) ^ w) ((x : ℂ) ^ w)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, hwre] at h1
      have hTle : T ^ (-(2 * (k : ℝ) + 3)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
      have hxle : x ^ (-(2 * (k : ℝ) + 3)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      linarith
    have hstep : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * ‖w‖ ^ 2) ≤
        2 / (L * (2 * (k : ℝ) + 3) ^ 2) := by
      have h1 : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * ‖w‖ ^ 2) ≤
          2 / (L * ‖w‖ ^ 2) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg hL.le (by positivity))
      have h2 : 2 / (L * ‖w‖ ^ 2) ≤ 2 / (L * (2 * (k : ℝ) + 3) ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num)
        · exact mul_pos hL (by positivity)
        · exact mul_le_mul_of_nonneg_left hw_sq_ge hL.le
      exact h1.trans h2
    have hinvle : 1 / (2 * (k : ℝ) + 3) ^ 2 ≤ 1 / ‖Δ k‖ := by
      have hΔpos : 0 < ‖Δ k‖ := by
        rw [hnormΔ k]
        positivity
      apply one_div_le_one_div_of_le hΔpos
      rw [hnormΔ k]
      nlinarith
    dsimp only [KT]
    rw [← hwdef]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    calc ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * ‖w‖ ^ 2)
        ≤ 2 / (L * (2 * (k : ℝ) + 3) ^ 2) := hstep
      _ = (2 / L) * (1 / (2 * (k : ℝ) + 3) ^ 2) := by
          field_simp [hL.ne'] <;> ring
      _ ≤ (2 / L) * (1 / ‖Δ k‖) := by gcongr
  have hCDsum : Summable CD := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 1 / ‖Δ k‖)
      (by simpa only [Δ, rk] using summable_inv_triv_m4w7z) (fun k => ?_)
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hnormge : 1 ≤ ‖s - rk k‖ := by
      have h := Complex.abs_re_le_norm (s - rk k)
      have hre : (s - rk k).re = 1 + 2 * ((k : ℝ) + 1) := by
        dsimp only [rk]
        simp [hsre] <;> ring
      have hpos : 0 ≤ (s - rk k).re := by rw [hre]; linarith
      rw [abs_of_nonneg hpos, hre] at h
      linarith
    have hinvle : 1 / ‖s - rk k‖ ≤ 1 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hnormge
      norm_num at this
      simpa [one_div] using this
    have hΔpos : 0 < ‖Δ k‖ := by
      rw [hnormΔ k]; positivity
    dsimp only [CD, Dk]
    simp only [norm_mul, norm_div, norm_one]
    calc (1 / ‖Δ k‖) * (1 / ‖s - rk k‖)
        ≤ (1 / ‖Δ k‖) * 1 :=
          mul_le_mul_of_nonneg_left hinvle (div_nonneg zero_le_one (norm_nonneg _))
      _ = 1 / ‖Δ k‖ := by rw [mul_one]
  have hpoint : ∀ k : ℕ, N k = KT k + s * (s + 1) * CD k := by
    intro k
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hrk0 : rk k ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      dsimp only [rk] at h
      simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.one_re, Complex.ofReal_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_im, Complex.one_im, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, Complex.zero_re] at h
      linarith
    have hrk1 : rk k + 1 ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      dsimp only [rk] at h
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.add_im,
        Complex.natCast_re, Complex.one_re, Complex.ofReal_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_im, Complex.one_im, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, Complex.zero_re] at h
      linarith
    have hΔ0 : Δ k ≠ 0 := by
      dsimp only [Δ]; exact mul_ne_zero hrk0 hrk1
    have hw0 : rk k - s ≠ 0 := by
      intro h0; have h := congrArg Complex.re h0
      dsimp only [rk] at h
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.natCast_re, Complex.one_re, Complex.ofReal_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, Complex.one_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, hsre] at h
      linarith
    have hsdiff : s - rk k ≠ 0 := by
      intro h0; apply hw0; linear_combination -h0
    dsimp only [N, KT, CD, Dk, Δ]
    field_simp [hΔ0, hw0, hsdiff, hL.ne'] <;> ring
  calc (∑' k, N k)
      = ∑' k : ℕ, (KT k + s * (s + 1) * CD k) := tsum_congr hpoint
    _ = (∑' k, KT k) + ∑' k, s * (s + 1) * CD k :=
        hKTsum.tsum_add (hCDsum.mul_left (s * (s + 1)))
    _ = (∑' k, KT k) + s * (s + 1) * (∑' k, CD k) := by
        rw [tsum_mul_left]

private lemma selberg_identity_re_one_m4w7z (hRH : RiemannHypothesis)
    (T t L x : ℝ) (s : ℂ)
    (hLval : L = 2 * 1.278) (hxdef : x = T / Real.exp L)
    (hsdef : s = 1 + t * Complex.I)
    (hT0 : 0 < T) (hx1p : 1 < x) (hxT : x ≤ T) (ht : 1 ≤ t) :
    deriv riemannZeta s / riemannZeta s +
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if (n : ℝ) ≤ x then (n : ℂ) ^ (-s)
          else if (n : ℝ) ≤ T then
            ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)
          else 0)) =
      ((T : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) /
          ((L : ℂ) * (1 - s) ^ 2) -
        (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
            (((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) /
              ((L : ℂ) * ((ρ : ℂ) - s) ^ 2))) -
        (∑' k : ℕ,
          ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
            (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) /
            ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2)) := by
  have hx1 : 1 ≤ x := hx1p.le
  have hxpos : 0 < x := by linarith
  have hT1 : 1 ≤ T := le_trans hx1 hxT
  have hT1p : 1 < T := lt_of_lt_of_le hx1p hxT
  have hsre : s.re = 1 := by simp [hsdef]
  have hs : s ≠ 0 := by
    intro h0; have h := congrArg Complex.re h0; simp [hsre] at h
  have hs1 : s + 1 ≠ 0 := by
    intro h0; have h := congrArg Complex.re h0; simp [hsre] at h
  have hLpos : 0 < L := by rw [hLval]; norm_num
  let f1 : ℝ → ℂ := fun u => s * (s + 1) * (u : ℂ) ^ (-s - 2)
  let f2 : ℝ → ℂ := fun u =>
    ((2 * s + 1) / (L : ℂ)) * (u : ℂ) ^ (-s - 2) +
      (s : ℂ) * (s + 1) * ((Real.log (T / u) / L : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  have hsub1 : Set.Icc (1 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (by linarith [hu.1])
  have hf1cont : ContinuousOn f1 (Set.Icc (1 : ℝ) x) :=
    continuousOn_const.mul ((cont_cpow_pos_m4w7z (-s - 2)).mono hsub1)
  have hsub2 : Set.Icc x T ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hxpos hu.1)
  have hlrcont : ContinuousOn (fun u : ℝ => ((Real.log (T / u) / L : ℝ) : ℂ))
      (Set.Icc x T) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hxpos hu.1
    exact (hasDerivAt_log_div_m4w7z hT0 hLpos hu0).ofReal_comp.continuousAt.continuousWithinAt
  have hf2cont : ContinuousOn f2 (Set.Icc x T) := by
    have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Set.Icc x T) :=
      (cont_cpow_pos_m4w7z (-s - 2)).mono hsub2
    exact (continuousOn_const.mul hcp).add ((continuousOn_const.mul hlrcont).mul hcp)
  let C1 : ℝ := ‖s * (s + 1)‖
  have hC10 : 0 ≤ C1 := norm_nonneg _
  have hfb1 : ∀ u ∈ Set.Icc (1 : ℝ) x, ‖f1 u‖ ≤ C1 := by
    intro u hu
    exact norm_f1_le_m4w7z hsre hu.1
  let C2 : ℝ := ‖(2 * s + 1) / (L : ℂ)‖ + ‖s * (s + 1)‖ * (Real.log T / L)
  have hC20 : 0 ≤ C2 := by
    dsimp only [C2]
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (div_nonneg (Real.log_nonneg hT1) hLpos.le))
  have hfb2 : ∀ u ∈ Set.Icc x T, ‖f2 u‖ ≤ C2 := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hx1 hu.1
    exact norm_f2_le_m4w7z hLpos hT1 hsre hu1 hu.2
  have hbridge := selberg_bridge_m4w7z T t L x s hLval hxdef hsdef
    hT0 hx1 hxT ht
  rw [intervalIntegral.integral_of_le hx1,
    intervalIntegral.integral_of_le hxT] at hbridge
  have hsplit1 := setIntegral_u_F_eq_split_m4w7z (a := (1 : ℝ)) (b := x) (T := T)
    le_rfl hx1 hxT (f := f1) hf1cont C1 hC10 hfb1
  have hsplit2 := setIntegral_u_F_eq_split_m4w7z (a := x) (b := T) (T := T)
    hx1 hxT le_rfl (f := f2) hf2cont C2 hC20 hfb2
  let Zfun : ℝ → ℂ := fun u =>
    ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      LeanLab.PNTPort.ExplicitPsi1.zterm u (ρ : ℂ)
  let Kfun : ℝ → ℂ := fun u =>
    ∑' k : ℕ, LeanLab.PNTPort.ExplicitPsi1.Trivial.tterm u k
  let Efun : ℝ → ℂ := fun u =>
    (u : ℂ) / 2 - deriv riemannZeta 0 / riemannZeta 0 +
      (deriv riemannZeta (-1) / riemannZeta (-1)) * (u : ℂ) ^ (-1 : ℂ)
  have hformula : ∀ u : ℝ, 1 < u →
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / u) : ℂ)) =
      Efun u - Zfun u - Kfun u := by
    intro u hu
    have h := LeanLab.PNTPort.ExplicitPsi1.Trivial.explicit_formula_psi1_trivial hu
    dsimp only [Efun, Zfun, Kfun]
    rw [h]
    ring
  have hbndx : (x : ℂ) *
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / x) : ℂ)) *
        (x : ℂ) ^ (-s - 1) / (L : ℂ) =
      (x : ℂ) * Efun x * (x : ℂ) ^ (-s - 1) / (L : ℂ) -
        (x : ℂ) * Zfun x * (x : ℂ) ^ (-s - 1) / (L : ℂ) -
        (x : ℂ) * Kfun x * (x : ℂ) ^ (-s - 1) / (L : ℂ) := by
    rw [hformula x hx1p]
    ring
  have hbndT : (T : ℂ) *
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (LeanLab.PNTPort.ZetaZeros.w1 ((n : ℝ) / T) : ℂ)) *
        (T : ℂ) ^ (-s - 1) / (L : ℂ) =
      (T : ℂ) * Efun T * (T : ℂ) ^ (-s - 1) / (L : ℂ) -
        (T : ℂ) * Zfun T * (T : ℂ) ^ (-s - 1) / (L : ℂ) -
        (T : ℂ) * Kfun T * (T : ℂ) ^ (-s - 1) / (L : ℂ) := by
    rw [hformula T hT1p]
    ring
  have hs_sub_one : s - 1 ≠ 0 := by
    intro h0
    have h := congrArg Complex.im h0
    simp [hsdef] at h
    linarith
  have hEpart := selberg_E_contrib_m4w7z (T := T) (L := L) (x := x) (s := s)
    hT0 hLpos hxdef hx1 hxT hs hs1 hs_sub_one
  have hZpart := selberg_Z_contrib_m4w7z hRH (T := T) (L := L) (x := x) (s := s)
    hT0 hLpos hxdef hx1p hxT hsre hs hs1
  have hKpart := selberg_K_contrib_m4w7z (T := T) (L := L) (x := x) (s := s)
    hT0 hLpos hxdef hx1p hxT hsre hs hs1
  have hZdec := zall_net_decomp_m4w7z hRH t L x T (s := s) hsdef hLpos hx1 hT1
  have hKdec := triv_net_decomp_m4w7z t L x T (s := s) hsdef hLpos hx1 hT1
  have hB := selberg_const_bracket_eq_m4w7z hRH t ht (s := s) hsdef
  rw [hbridge, hsplit1, hsplit2, hbndx, hbndT]
  linear_combination hEpart + hZpart + hKpart - hZdec - hKdec - hB

theorem inverse_fourth_integral (T : ℝ) (hT : 10000 ≤ T) :
    (∫ t in (10000 : ℝ)..T, (t ^ 4)⁻¹) ≤ 1 / (3 * 10 ^ 12) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc 10000 T := by
    rw [Set.uIcc_of_le hT]
    simp
  have h := integral_zpow (a := (10000 : ℝ)) (b := T) (n := (-4 : ℤ))
    (Or.inr ⟨by norm_num, hzero⟩)
  norm_num [zpow_neg, zpow_ofNat] at h
  rw [h]
  have ht0 : 0 < T := by linarith
  have : 0 ≤ (T ^ 3)⁻¹ := by
    exact inv_nonneg.mpr (pow_nonneg ht0.le 3)
  linarith

/-- P0075 page 5 display 2.10, elementary integration of the square envelope.
No arithmetic function or zeta function occurs in this component. -/
theorem square_envelope_integral (T : ℝ) (hT : 10000 ≤ T) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 10000 T)
    (hb : ∀ t ∈ Set.Icc (10000 : ℝ) T,
      f t ≤ (522.295 / T) * Real.log t ^ 2 + 20.48 / t ^ 4) :
    (∫ t in (10000 : ℝ)..T, f t) ≤ 522.295 * Real.log T ^ 2 + 7 / 10 ^ 12 := by
  have hT0 : 0 < T := by linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc 10000 T := by
    rw [Set.uIcc_of_le hT]
    simp
  have hi : IntervalIntegrable (fun t : ℝ => (t ^ 4)⁻¹) volume 10000 T := by
    simpa only [zpow_neg, zpow_ofNat] using
      (intervalIntegral.intervalIntegrable_zpow (μ := volume) (a := (10000 : ℝ)) (b := T)
        (n := (-4 : ℤ)) (Or.inr hzero))
  have hg := (intervalIntegrable_const (c := (522.295 / T) * Real.log T ^ 2)
    (a := (10000 : ℝ)) (b := T) (μ := volume)).add (hi.const_mul 20.48)
  calc
    _ ≤ ∫ t in (10000 : ℝ)..T,
        ((522.295 / T) * Real.log T ^ 2 + 20.48 * (t ^ 4)⁻¹) := by
      apply intervalIntegral.integral_mono_on hT hf hg
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      have hlog := Real.log_le_log ht0 ht.2
      have hsq := pow_le_pow_left₀ hl0 hlog 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 522.295 / T by positivity)
      exact (hb t ht).trans (add_le_add hmul (by rw [div_eq_mul_inv]))
    _ = (T - 10000) * ((522.295 / T) * Real.log T ^ 2) +
        20.48 * (∫ t in (10000 : ℝ)..T, (t ^ 4)⁻¹) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const) (hi.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
    _ ≤ 522.295 * Real.log T ^ 2 + 7 / 10 ^ 12 := by
      have hfirst : (T - 10000) * ((522.295 / T) * Real.log T ^ 2) ≤
          522.295 * Real.log T ^ 2 := by
        calc
          _ ≤ T * ((522.295 / T) * Real.log T ^ 2) := by
            gcongr
            linarith
          _ = _ := by field_simp
      have hlast := mul_le_mul_of_nonneg_left (inverse_fourth_integral T hT)
        (show (0 : ℝ) ≤ 20.48 by norm_num)
      linarith

/-- P0075 pages 4 and 5, continuity supplies actual error-square integrability. -/
theorem remainder_square_integrable (T : ℝ) (hT : 10000 ≤ T) :
    IntervalIntegrable (fun t : ℝ =>
      ‖deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) +
        polynomial T t‖ ^ 2) volume 10000 T := by
  apply ContinuousOn.intervalIntegrable_of_Icc hT
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hs : (1 : ℂ) + t * Complex.I ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    exact ht0 hi
  have harg : ContinuousAt (fun x : ℝ => (1 : ℂ) + x * Complex.I) t := by fun_prop
  have hz : ContinuousAt (fun x : ℝ => riemannZeta (1 + x * Complex.I)) t :=
    ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (1 : ℂ) + x * Complex.I)
      (differentiableAt_riemannZeta hs).continuousAt harg
  have hd : ContinuousAt (fun x : ℝ => deriv riemannZeta (1 + x * Complex.I)) t :=
    ContinuousAt.comp (g := deriv riemannZeta) (f := fun x : ℝ => (1 : ℂ) + x * Complex.I)
      (analyticOn_riemannZeta.deriv.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hs)) harg
  have hn : riemannZeta ((1 : ℂ) + t * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp)
  exact (((hd.div hz hn).add (polynomial_continuous T).continuousAt).norm.pow 2).continuousWithinAt

/-- P0075 page 5, numerical coefficient with lambda equal to 1.278. -/
theorem selberg_coefficient_bound :
    40.5 * ((1 + Real.exp 1.278) / 1.278) ^ 2 ≤ 522.295 := by
  have he : Real.exp (0.278 : ℝ) ≤ (∑ m ∈ Finset.range 10,
      (0.278 : ℝ) ^ m / m.factorial) +
      (0.278 : ℝ) ^ 10 * (10 + 1) / ((10 : ℕ).factorial * 10) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < (10 : ℕ))
  norm_num [Finset.sum_range_succ] at he
  have hexp : Real.exp (1.278 : ℝ) ≤ 3.589454 := by
    rw [show (1.278 : ℝ) = 1 + 0.278 by norm_num, Real.exp_add]
    have hmul := mul_le_mul Real.exp_one_lt_d9.le he (Real.exp_pos _).le
      (by norm_num : (0 : ℝ) ≤ 2.7182818286)
    norm_num at hmul
    linarith
  calc
    _ ≤ 40.5 * ((1 + (3.589454 : ℝ)) / 1.278) ^ 2 := by
      gcongr
    _ ≤ 522.295 := by norm_num

private lemma summable_rpow_neg_odd_m4w7z {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun k : ℕ => T ^ (-(2 * ((k : ℝ) + 1) + 1))) := by
  have hTpos : 0 < T := by linarith
  have hgeom : Summable (fun k : ℕ => (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8 : ℝ)
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg hTpos.le _) (fun k => ?_) hgeom
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hexpneg : -(2 * ((k : ℝ) + 1) + 1) < 0 := by linarith
  have hbase : T ^ (-(2 * ((k : ℝ) + 1) + 1)) ≤
      (2 : ℝ) ^ (-(2 * ((k : ℝ) + 1) + 1)) :=
    (Real.rpow_le_rpow_iff_of_neg hTpos (by norm_num : (0 : ℝ) < 2) hexpneg).mpr hT
  refine hbase.trans (le_of_eq ?_)
  have hcast : -(2 * ((k : ℝ) + 1) + 1) = -(((2 * k + 3 : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hcast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h2k : (2 : ℝ) ^ (2 * k) = 4 ^ k := by
    rw [show 2 * k = 2 * k by rfl, pow_mul]
    norm_num
  have hnatpow : (2 : ℝ) ^ (2 * k + 3) = 8 * (4 : ℝ) ^ k := by
    rw [pow_add, h2k]
    norm_num
    ring
  rw [hnatpow]
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, mul_inv]
  norm_num

private lemma tsum_rpow_neg_odd_le_half_m4w7z {T : ℝ} (hT : 2 ≤ T) :
    (∑' k : ℕ, T ^ (-(2 * ((k : ℝ) + 1) + 1))) ≤ 1 / 2 := by
  have hsum := summable_rpow_neg_odd_m4w7z hT
  have hgeom : Summable (fun k : ℕ => (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8 : ℝ)
  have hterm_le : ∀ k : ℕ, T ^ (-(2 * ((k : ℝ) + 1) + 1)) ≤
      (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hexpneg : -(2 * ((k : ℝ) + 1) + 1) < 0 := by linarith
    have hbase : T ^ (-(2 * ((k : ℝ) + 1) + 1)) ≤
        (2 : ℝ) ^ (-(2 * ((k : ℝ) + 1) + 1)) :=
      (Real.rpow_le_rpow_iff_of_neg (by linarith : (0 : ℝ) < T) (by norm_num : (0 : ℝ) < 2)
        hexpneg).mpr hT
    refine hbase.trans (le_of_eq ?_)
    have hcast : -(2 * ((k : ℝ) + 1) + 1) = -(((2 * k + 3 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hcast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have h2k : (2 : ℝ) ^ (2 * k) = 4 ^ k := by
      rw [show 2 * k = 2 * k by rfl, pow_mul]
      norm_num
    have hnatpow : (2 : ℝ) ^ (2 * k + 3) = 8 * (4 : ℝ) ^ k := by
      rw [pow_add, h2k]
      norm_num
      ring
    rw [hnatpow]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, mul_inv]
    norm_num
  have hle := hsum.tsum_le_tsum hterm_le hgeom
  have hgeom_val : (∑' k : ℕ, (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) = 1 / 6 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hgeom_val] at hle
  linarith

/-- LEAF. P0075 page 4 display 2.7 and the bound immediately below it.
The Selberg formula with lambda equal to 1.278 and xy equal to T gives
this pointwise norm envelope. Its zero kernel uses Lemma 2.2 part 2.
The elementary terms are 0.3 and 2.9 over t squared. No mean-square
integration or decimal coefficient rounding is asserted by this leaf. -/
theorem selberg_pointwise_remainder (hRH : RiemannHypothesis) (T : ℝ)
    (hT : 4 * 10 ^ 13 ≤ T) (t : ℝ) (ht : t ∈ Set.Icc (10000 : ℝ) T) :
    ‖deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) +
        polynomial T t‖ ≤
      (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t +
        3.2 / t ^ 2 := by
  have ht10000 : 10000 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have ht1 : 1 ≤ t := by linarith
  have hT0 : 0 < T := by linarith
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have htpos : 0 < t := by linarith
  have ht2pos : 0 < t ^ 2 := pow_pos htpos 2
  set L : ℝ := 2 * 1.278 with hLdef
  have hLpos : 0 < L := by rw [hLdef]; norm_num
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; norm_num
  have hL2 : (2 : ℝ) ≤ L := by rw [hLdef]; norm_num
  set x : ℝ := T / Real.exp L with hxdef
  have hexpL_lt21 : Real.exp L < 21 := by
    have hLlt3 : L < 3 := by rw [hLdef]; norm_num
    have hlt := Real.exp_lt_exp.mpr hLlt3
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hp : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    have hnum : (2.7182818286 : ℝ) ^ 3 ≤ 21 := by norm_num
    rw [h3] at hlt
    linarith
  have hx_ge2 : 2 ≤ x := by
    rw [hxdef]
    rw [le_div_iff₀ (Real.exp_pos L)]
    nlinarith [hexpL_lt21, hT]
  have hxpos : 0 < x := by linarith
  have hx1p : 1 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxT : x ≤ T := by
    rw [hxdef]
    rw [div_le_iff₀ (Real.exp_pos L)]
    have hexp1 : 1 ≤ Real.exp L := Real.one_le_exp hLpos.le
    nlinarith [hT0, hexp1]
  have hT1 : 1 ≤ T := le_trans hx1 hxT
  set s : ℂ := 1 + t * Complex.I with hsdef
  have hsre : s.re = 1 := by simp [hsdef]
  have hTsqrt : T ^ (-(1 / 2) : ℝ) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg hT0.le (1 / 2 : ℝ), Real.sqrt_eq_rpow]
  have hxpow_half : x ^ (-(1 / 2) : ℝ) =
      Real.exp 1.278 * T ^ (-(1 / 2) : ℝ) := by
    rw [hxdef]
    rw [Real.div_rpow hT0.le (Real.exp_pos L).le (-(1 / 2))]
    have hExpPow : (Real.exp L) ^ (-(1 / 2) : ℝ) =
        (Real.exp (1.278 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (Real.exp_pos L).le (1 / 2 : ℝ)]
      congr 1
      rw [← Real.exp_mul L (1 / 2 : ℝ)]
      congr 1
      rw [hLdef]
      norm_num
    rw [hExpPow, div_inv_eq_mul]
    ring
  let K0 : ℂ :=
    ((T : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / ((L : ℂ) * (1 - s) ^ 2)
  let KZfun : LeanLab.PNTPort.ExplicitPsi1.Zall → ℂ := fun ρ =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      (((T : ℂ) ^ ((ρ : ℂ) - s) - (x : ℂ) ^ ((ρ : ℂ) - s)) /
        ((L : ℂ) * ((ρ : ℂ) - s) ^ 2))
  let KTfun : ℕ → ℂ := fun k =>
    ((T : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s) -
      (x : ℂ) ^ ((-(2 * ((k : ℂ) + 1))) - s)) /
      ((L : ℂ) * ((-(2 * ((k : ℂ) + 1))) - s) ^ 2)
  have hqpoly : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (if (n : ℝ) ≤ x then (n : ℂ) ^ (-s)
        else if (n : ℝ) ≤ T then
          ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)
        else 0)) = polynomial T t := by
    have hx_eq : T / Real.exp (2 * 1.278) = x := by
      rw [hxdef, hLdef]
    have hzero : ∀ n ∉ Finset.Icc 1 ⌊T⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (if (n : ℝ) ≤ x then (n : ℂ) ^ (-s)
            else if (n : ℝ) ≤ T then
              ((Real.log (T / (n : ℝ)) / L : ℝ) : ℂ) * (n : ℂ) ^ (-s)
            else 0) = 0 := by
      intro n hn
      by_cases h0 : n = 0
      · subst h0
        have hv : ArithmeticFunction.vonMangoldt 0 = 0 := by
          rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
        simp [hv]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
        have hnot : ¬ (1 ≤ n ∧ n ≤ ⌊T⌋₊) := fun h => hn (Finset.mem_Icc.mpr h)
        have hnf : ¬ n ≤ ⌊T⌋₊ := fun h => hnot ⟨hn1, h⟩
        have hfl : ⌊T⌋₊ < n := Nat.lt_of_not_ge hnf
        have hTn : T < (n : ℝ) := Nat.lt_of_floor_lt hfl
        have hnx : ¬ (n : ℝ) ≤ x := by linarith [hxT, hTn]
        have hnT : ¬ (n : ℝ) ≤ T := by linarith
        rw [if_neg hnx, if_neg hnT]
        simp
    rw [tsum_eq_sum hzero]
    unfold polynomial
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnfl : n ≤ ⌊T⌋₊ := (Finset.mem_Icc.mp hn).2
    have hnT : (n : ℝ) ≤ T := (Nat.le_floor_iff hT0.le).mp hnfl
    have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcpne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnne)
    have hpowneg : (n : ℂ) ^ (-s) = ((n : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
    have hw_eq : selbergWeight T n =
        if (n : ℝ) ≤ x then (1 : ℝ) else Real.log (T / (n : ℝ)) / L := by
      unfold selbergWeight
      rw [show (2 * 1.278 : ℝ) = L by rw [hLdef], ← hxdef]
    rw [hw_eq]
    by_cases hnx : (n : ℝ) ≤ x
    · simp only [if_pos hnx]
      rw [show (1 : ℂ) + t * Complex.I = s from hsdef.symm]
      rw [hpowneg]
      rw [div_eq_mul_inv]
      push_cast
      ring
    · have hnT' : (n : ℝ) ≤ T := hnT
      simp only [if_neg hnx, if_pos hnT']
      rw [show (1 : ℂ) + t * Complex.I = s from hsdef.symm]
      rw [hpowneg]
      rw [div_eq_mul_inv]
      push_cast
      ring
  have hidentity := selberg_identity_re_one_m4w7z hRH T t L x s
    hLdef hxdef hsdef hT0 hx1p hxT ht1
  have hKrepr : deriv riemannZeta s / riemannZeta s + polynomial T t =
      K0 - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ) -
        (∑' k : ℕ, KTfun k) := by
    rw [← hqpoly]
    simpa only [K0, KZfun, KTfun] using hidentity
  have hK0norm : ‖K0‖ ≤ 1 / t ^ 2 := by
    dsimp only [K0]
    set w0 : ℂ := 1 - s with hw0def
    have hw0 : w0 = -(t : ℂ) * Complex.I := by
      rw [hw0def, hsdef]; ring
    have hw0norm : ‖w0‖ = t := by
      rw [hw0, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), Complex.norm_I, mul_one]
    have hre0 : w0.re = 0 := by rw [hw0]; simp
    have hTw0 : ‖(T : ℂ) ^ w0‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0, hre0, Real.rpow_zero]
    have hxw0 : ‖(x : ℂ) ^ w0‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hre0, Real.rpow_zero]
    have hnum : ‖(T : ℂ) ^ w0 - (x : ℂ) ^ w0‖ ≤ 2 := by
      have h := norm_sub_le ((T : ℂ) ^ w0) ((x : ℂ) ^ w0)
      linarith
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLpos, hw0norm]
    have hstep : ‖(T : ℂ) ^ w0 - (x : ℂ) ^ w0‖ / (L * t ^ 2) ≤ 2 / (L * t ^ 2) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hLpos.le ht2pos.le)
    have hstep2 : 2 / (L * t ^ 2) ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hLpos ht2pos) ht2pos]
      nlinarith [mul_le_mul_of_nonneg_right hL2 ht2pos.le]
    exact hstep.trans hstep2
  let C0 : ℝ := (T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ)) / L
  have hKZterm_bound : ∀ ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
      ‖KZfun ρ‖ ≤ C0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
        (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    have hreρ : (ρ : ℂ).re = 1 / 2 := zall_re_half_m4w7z hRH ρ
    set w : ℂ := (ρ : ℂ) - s with hwdef
    have hwre : w.re = -(1 / 2) := by
      rw [hwdef]
      simp [hreρ, hsre] <;> norm_num
    have hwim : w.im = (ρ : ℂ).im - t := by
      rw [hwdef]
      simp [hsdef]
    have hw_sq : ‖w‖ ^ 2 = 1 / 4 + (t - (ρ : ℂ).im) ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w)]
      simp only [Complex.normSq_apply, hwre, hwim]
      ring
    have hDpos : 0 < 1 / 4 + (t - (ρ : ℂ).im) ^ 2 := by positivity
    have hnum : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ ≤
        T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ) := by
      have h1 := norm_sub_le ((T : ℂ) ^ w) ((x : ℂ) ^ w)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hwre] at h1
      exact h1
    have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    dsimp only [KZfun]
    rw [← hwdef]
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos, hw_sq]
    calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * (1 / 4 + (t - (ρ : ℂ).im) ^ 2)))
        ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            ((T ^ (-(1 / 2) : ℝ) + x ^ (-(1 / 2) : ℝ)) /
              (L * (1 / 4 + (t - (ρ : ℂ).im) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ hm0
          exact div_le_div_of_nonneg_right hnum (mul_nonneg hLpos.le (by positivity))
      _ = C0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := by
          dsimp only [C0]
          field_simp [hLpos.ne', hDpos.ne'] <;> ring
  have hbaseKZ := zeroKernel_summable_m4w7z hRH (1 / 4 : ℝ) t (by norm_num)
  have hKZnormSum : Summable (fun ρ : LeanLab.PNTPort.ExplicitPsi1.Zall =>
      ‖KZfun ρ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hKZterm_bound
      (hbaseKZ.mul_left C0)
  have hKZbound : ‖∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ‖ ≤
      (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t := by
    have h1 := norm_tsum_le_tsum_norm hKZnormSum
    have h2 := hKZnormSum.tsum_le_tsum hKZterm_bound
      (hbaseKZ.mul_left C0)
    have h3 : (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
        C0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
          (1 / 4 + (t - (ρ : ℂ).im) ^ 2))) =
        C0 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := tsum_mul_left
    have h4 := (zero_kernel_bound_m4w7z hRH t ht10000).2
    have hC0nonneg : 0 ≤ C0 := by
      dsimp only [C0]
      exact div_nonneg
        (add_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hxpos.le _))
        hLpos.le
    have h5 : C0 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) ≤
        C0 * (9 * Real.log t) := mul_le_mul_of_nonneg_left h4 hC0nonneg
    have hC0eq : C0 = (1 + Real.exp 1.278) * (Real.sqrt T)⁻¹ / L := by
      dsimp only [C0]
      rw [hxpow_half, hTsqrt]
      field_simp [hLpos.ne'] <;> ring
    have hceq : C0 * (9 * Real.log t) =
        (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t := by
      rw [hC0eq, hLdef]
      have hsqrtne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
      field_simp [hsqrtne, (by norm_num : (2 * 1.278 : ℝ) ≠ 0)] <;> ring
    calc ‖∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ‖
        ≤ ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, ‖KZfun ρ‖ := h1
      _ ≤ ∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            C0 * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
            (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := h2
      _ = C0 * (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall,
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
              (1 / 4 + (t - (ρ : ℂ).im) ^ 2)) := h3
      _ ≤ C0 * (9 * Real.log t) := h5
      _ = (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t := hceq
  have hKTterm_bound : ∀ k : ℕ, ‖KTfun k‖ ≤
      (1 / (L * t ^ 2)) *
        (T ^ (-(2 * ((k : ℝ) + 1) + 1)) + x ^ (-(2 * ((k : ℝ) + 1) + 1))) := by
    intro k
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    set w : ℂ := (-(2 * ((k : ℂ) + 1))) - s with hwdef
    have hwre : w.re = -(2 * ((k : ℝ) + 1) + 1) := by
      rw [hwdef]
      simp [hsre] <;> ring
    have hsim : s.im = t := by simp [hsdef]
    have hwim : w.im = -t := by
      rw [hwdef]
      simp [hsim] <;> ring
    have hw_sq_ge : t ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w)]
      simp only [Complex.normSq_apply, hwre, hwim]
      nlinarith [sq_nonneg (2 * ((k : ℝ) + 1) + 1)]
    have hnum : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ ≤
        T ^ (-(2 * ((k : ℝ) + 1) + 1)) + x ^ (-(2 * ((k : ℝ) + 1) + 1)) := by
      have h1 := norm_sub_le ((T : ℂ) ^ w) ((x : ℂ) ^ w)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hwre] at h1
      exact h1
    have hnum_nonneg : 0 ≤
        T ^ (-(2 * ((k : ℝ) + 1) + 1)) + x ^ (-(2 * ((k : ℝ) + 1) + 1)) := by
      exact add_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hxpos.le _)
    dsimp only [KTfun]
    rw [← hwdef]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLpos]
    have hstep : ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * ‖w‖ ^ 2) ≤
        (T ^ (-(2 * ((k : ℝ) + 1) + 1)) + x ^ (-(2 * ((k : ℝ) + 1) + 1))) /
          (L * ‖w‖ ^ 2) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hLpos.le (by positivity))
    have hstep2 : (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
          x ^ (-(2 * ((k : ℝ) + 1) + 1))) / (L * ‖w‖ ^ 2) ≤
        (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
          x ^ (-(2 * ((k : ℝ) + 1) + 1))) / (L * t ^ 2) := by
      apply div_le_div_of_nonneg_left hnum_nonneg (mul_pos hLpos ht2pos)
      exact mul_le_mul_of_nonneg_left hw_sq_ge hLpos.le
    calc ‖(T : ℂ) ^ w - (x : ℂ) ^ w‖ / (L * ‖w‖ ^ 2)
        ≤ (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
            x ^ (-(2 * ((k : ℝ) + 1) + 1))) / (L * ‖w‖ ^ 2) := hstep
      _ ≤ (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
            x ^ (-(2 * ((k : ℝ) + 1) + 1))) / (L * t ^ 2) := hstep2
      _ = (1 / (L * t ^ 2)) * (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
            x ^ (-(2 * ((k : ℝ) + 1) + 1))) := by ring
  have hTsum := summable_rpow_neg_odd_m4w7z hT2
  have hxsum := summable_rpow_neg_odd_m4w7z hx_ge2
  have hmajor_summ : Summable (fun k : ℕ =>
      (1 / (L * t ^ 2)) * (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
        x ^ (-(2 * ((k : ℝ) + 1) + 1)))) :=
    (hTsum.add hxsum).mul_left (1 / (L * t ^ 2))
  have hKTnormSum : Summable (fun k : ℕ => ‖KTfun k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hKTterm_bound hmajor_summ
  have hKTbound : ‖∑' k : ℕ, KTfun k‖ ≤ 1 / t ^ 2 := by
    have h1 := norm_tsum_le_tsum_norm hKTnormSum
    have h2 := hKTnormSum.tsum_le_tsum hKTterm_bound hmajor_summ
    have h3 : (∑' k : ℕ, (1 / (L * t ^ 2)) *
        (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
          x ^ (-(2 * ((k : ℝ) + 1) + 1)))) =
        (1 / (L * t ^ 2)) *
          ((∑' k : ℕ, T ^ (-(2 * ((k : ℝ) + 1) + 1))) +
            (∑' k : ℕ, x ^ (-(2 * ((k : ℝ) + 1) + 1)))) := by
      rw [tsum_mul_left, hTsum.tsum_add hxsum]
    have hTle := tsum_rpow_neg_odd_le_half_m4w7z hT2
    have hxle := tsum_rpow_neg_odd_le_half_m4w7z hx_ge2
    have h4 : (∑' k : ℕ, T ^ (-(2 * ((k : ℝ) + 1) + 1))) +
        (∑' k : ℕ, x ^ (-(2 * ((k : ℝ) + 1) + 1))) ≤ 1 := by linarith
    have h5 : (1 / (L * t ^ 2)) * 1 ≤ 1 / t ^ 2 := by
      rw [mul_one]
      rw [div_le_div_iff₀ (mul_pos hLpos ht2pos) ht2pos]
      nlinarith [mul_le_mul_of_nonneg_right hL1 ht2pos.le]
    calc ‖∑' k : ℕ, KTfun k‖
        ≤ ∑' k : ℕ, ‖KTfun k‖ := h1
      _ ≤ ∑' k : ℕ, (1 / (L * t ^ 2)) *
            (T ^ (-(2 * ((k : ℝ) + 1) + 1)) +
              x ^ (-(2 * ((k : ℝ) + 1) + 1))) := h2
      _ = (1 / (L * t ^ 2)) *
            ((∑' k : ℕ, T ^ (-(2 * ((k : ℝ) + 1) + 1))) +
              (∑' k : ℕ, x ^ (-(2 * ((k : ℝ) + 1) + 1)))) := h3
      _ ≤ (1 / (L * t ^ 2)) * 1 := by
          exact mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_one (mul_nonneg hLpos.le ht2pos.le))
      _ ≤ 1 / t ^ 2 := h5
  rw [hKrepr]
  have htri1 := norm_sub_le K0 (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ)
  have htri2 := norm_sub_le (K0 - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ))
    (∑' k : ℕ, KTfun k)
  have hsum_le : ‖K0 - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ) -
      (∑' k : ℕ, KTfun k)‖ ≤
      (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t +
        2 / t ^ 2 := by
    calc ‖K0 - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ) -
          (∑' k : ℕ, KTfun k)‖
        ≤ ‖K0 - (∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ)‖ +
            ‖∑' k : ℕ, KTfun k‖ := htri2
      _ ≤ (‖K0‖ + ‖∑' ρ : LeanLab.PNTPort.ExplicitPsi1.Zall, KZfun ρ‖) +
            ‖∑' k : ℕ, KTfun k‖ := by linarith [htri1]
      _ ≤ (1 / t ^ 2 +
            (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t) +
            1 / t ^ 2 := by
          linarith [hK0norm, hKZbound, hKTbound]
      _ = (9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)) * Real.log t +
            2 / t ^ 2 := by ring
  have h2le : (2 : ℝ) / t ^ 2 ≤ 3.2 / t ^ 2 := by
    apply div_le_div_of_nonneg_right (by norm_num) ht2pos.le
  linarith

/-- P0075 page 5 display 2.10, the square envelope from the norm envelope.
CONDITIONAL ON the smaller pointwise Selberg formula estimate. -/
theorem selberg_square_envelope (hRH : RiemannHypothesis) (T : ℝ)
    (hT : 4 * 10 ^ 13 ≤ T) (t : ℝ) (ht : t ∈ Set.Icc (10000 : ℝ) T) :
    ‖deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) +
        polynomial T t‖ ^ 2 ≤
      (522.295 / T) * Real.log t ^ 2 + 20.48 / t ^ 4 := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  let C := 9 * (1 + Real.exp 1.278) / (2 * 1.278 * Real.sqrt T)
  have hc : 2 * C ^ 2 ≤ 522.295 / T := by
    have heq : 2 * C ^ 2 =
        (40.5 * ((1 + Real.exp 1.278) / 1.278) ^ 2) / T := by
      dsimp [C]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT0.le]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right selberg_coefficient_bound hT0.le
  have hnorm := pow_le_pow_left₀
    (norm_nonneg (deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) + polynomial T t))
    (selberg_pointwise_remainder hRH T hT t ht) 2
  have hcross := sq_nonneg (C * Real.log t - 3.2 / t ^ 2)
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log t))
  have heq : 2 * (3.2 / t ^ 2) ^ 2 = 20.48 / t ^ 4 := by
    rw [div_pow]
    ring
  change _ ≤ (522.295 / T) * Real.log t ^ 2 + _
  dsimp only [C] at hcross hmul ⊢
  nlinarith

/-- Exact existing Decomp377a.remainder_mean_square statement.
CONDITIONAL ON the smaller pointwise Selberg square envelope. -/
theorem remainder_mean_square (hRH : RiemannHypothesis) (T : ℝ)
    (hT : 4 * 10 ^ 13 ≤ T) :
    IntervalIntegrable (fun t : ℝ =>
      ‖deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) +
        polynomial T t‖ ^ 2) volume (10 ^ 4) T ∧
    (∫ t in (10 ^ 4 : ℝ)..T,
      ‖deriv riemannZeta (1 + t * Complex.I) / riemannZeta (1 + t * Complex.I) +
        polynomial T t‖ ^ 2) ≤
      522.295 * Real.log T ^ 2 + 7 / 10 ^ 12 := by
  have hT' : 10000 ≤ T := by linarith
  norm_num only [show (10 : ℝ) ^ 4 = 10000 by norm_num]
  refine ⟨remainder_square_integrable T hT', ?_⟩
  convert square_envelope_integral T hT' _ (remainder_square_integrable T hT')
    (selberg_square_envelope hRH T hT) using 1 <;> norm_num

end LeanLab.ChirreHagen2025.Decomp429b
