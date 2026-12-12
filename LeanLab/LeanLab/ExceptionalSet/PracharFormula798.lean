import LeanLab.ExceptionalSet.PracharHyperbola798
import Mathlib.NumberTheory.Harmonic.Int
import LeanLab.PNTPort.DirichletZF.NearOne
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LeanLab.ExceptionalSet.PracharHyperbola798

open Finset Filter MeasureTheory Set
open LeanLab.PNTPort.DirichletZF
open scoped Topology

/-- LEAF. Class MEDIUM. Knapowski 1962 page 176, before display 7.3.
A bounded character sum controls the error in truncating the integral
representation for a weighted series at an integer cutoff. -/
theorem character_abel_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (F F' D : ℝ → ℝ)
    (hF : ∀ t : ℝ, 1 ≤ t → HasDerivAt F (F' t) t)
    (hm : Measurable F') (hD : IntegrableOn D (Set.Ioi (1 : ℝ)))
    (hbound : ∀ t : ℝ, 1 < t → |F' t| ≤ D t) (K : ℕ) (hK : 1 ≤ K) :
    ‖(∑ n ∈ Finset.Icc 1 K, (F n : ℂ) * χ (n : ZMod q)) +
      ∫ t in Set.Ioi (1 : ℝ), (F' t : ℂ) * A χ t‖ ≤
      (q : ℝ) * (|F K| + ∫ t in Set.Ioi (K : ℝ), D t) := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q)
  let G : ℝ → ℂ := fun t => F t
  let J : ℝ → ℂ := fun t => (F' t : ℂ) * A χ t
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : q ≠ 1 := by
    rintro rfl
    exact hχ (Subsingleton.elim _ _)
  have hc0 : c 0 = 0 := by simpa [c] using χ.map_zero' hq
  have hA (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) = A χ t := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, hc0, zero_add]
    rfl
  have hA₁ : A χ 1 = c 1 := by simp [A, c]
  have hderiv (t : ℝ) (ht : 1 ≤ t) : HasDerivAt G (F' t : ℂ) t :=
    (hF t ht).ofReal_comp
  have hnorm (t : ℝ) (ht : 1 < t) : ‖J t‖ ≤ (q : ℝ) * D t := by
    dsimp [J]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (norm_A_le hχ t) (hbound t ht) (abs_nonneg _) (Nat.cast_nonneg _)
  have hJ : IntegrableOn J (Set.Ioi (1 : ℝ)) := by
    apply (hD.const_mul (q : ℝ)).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp hm).mul (measurable_A χ)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hnorm t ht
  have hderiv_int : IntegrableOn (deriv G) (Set.Icc (1 : ℝ) K) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine ((hD.mono_set Set.Ioc_subset_Ioi_self).mono' (measurable_deriv _).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [(hderiv t ht.1.le).deriv, Complex.norm_real, Real.norm_eq_abs]
    exact hbound t ht.1
  have hab := sum_mul_eq_sub_sub_integral_mul' (f := G) c hK
    (fun t ht => (hderiv t (by exact_mod_cast ht.1)).differentiableAt)
    (by simpa only [Nat.cast_one] using hderiv_int)
  have hAK : (∑ n ∈ Finset.Icc 0 K, c n) = A χ K := by
    simpa only [Nat.floor_natCast] using hA K
  have hAOne : (∑ n ∈ Finset.Icc 0 1, c n) = A χ 1 := by
    simpa only [Nat.floor_one] using hA 1
  rw [hAK, hAOne] at hab
  simp_rw [hA] at hab
  have hhalf : (∫ t in Set.Ioc (1 : ℝ) K, deriv G t * A χ t) = ∫ t in Set.Ioc (1 : ℝ) K, J t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv G t * A χ t = J t
    rw [(hderiv t ht.1.le).deriv]
  simp only [Nat.cast_one] at hab
  rw [hhalf, hA₁] at hab
  have hsum : (∑ n ∈ Finset.Icc 1 K, G n * c n) = G K * A χ K - ∫ t in Set.Ioc (1 : ℝ) K, J t := by
    rw [Finset.Icc_eq_cons_Ioc hK, sum_cons, hab]
    simp only [Nat.cast_one]
    ring
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), J t) =
      (∫ t in Set.Ioc (1 : ℝ) K, J t) + ∫ t in Set.Ioi (K : ℝ), J t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hK', setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
    · exact hJ.mono_set Set.Ioc_subset_Ioi_self
    · exact hJ.mono_set (Set.Ioi_subset_Ioi hK')
  have ht : ‖∫ t in Set.Ioi (K : ℝ), J t‖ ≤ (q : ℝ) * ∫ t in Set.Ioi (K : ℝ), D t := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hD.mono_set (Set.Ioi_subset_Ioi hK')).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm t (lt_of_le_of_lt hK' ht)
  change ‖(∑ n ∈ Finset.Icc 1 K, G n * c n) + ∫ t in Set.Ioi (1 : ℝ), J t‖ ≤ _
  rw [hsum, hsplit, ← add_assoc, sub_add_cancel]
  calc
    _ ≤ ‖G K * A χ K‖ + ‖∫ t in Set.Ioi (K : ℝ), J t‖ := norm_add_le _ _
    _ ≤ |F K| * (q : ℝ) + (q : ℝ) * ∫ t in Set.Ioi (K : ℝ), D t := by
      rw [norm_mul, show ‖G K‖ = |F K| by simp [G, Real.norm_eq_abs]]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_A_le hχ K) (abs_nonneg _)) ht
    _ = _ := by ring

/-- LEAF. Class EASY. Knapowski 1962 page 176, before display 7.3.
The integrable majorant for the derivative of the logarithmic weight
has the stated integral at every cutoff at least one. -/
theorem log_inv_sq_integral (a : ℝ) (ha : 1 ≤ a) :
    let D : ℝ → ℝ := fun t => (1 + Real.log t) / t ^ 2
    IntegrableOn D (Set.Ioi a) ∧ (∫ t in Set.Ioi a, D t) = (Real.log a + 2) / a := by
  dsimp only
  let G : ℝ → ℝ := fun t => -((Real.log t + 2) / t)
  let D : ℝ → ℝ := fun t => (1 + Real.log t) / t ^ 2
  have hG (t : ℝ) (ht : t ∈ Set.Ici a) : HasDerivAt G (D t) t := by
    have h0 : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht)
    have h := (((Real.hasDerivAt_log h0.ne').add_const 2).div (hasDerivAt_id t) h0.ne').neg
    change HasDerivAt G (-((t⁻¹ * t - (Real.log t + 2) * 1) / t ^ 2)) t at h
    have hd : -((t⁻¹ * t - (Real.log t + 2) * 1) / t ^ 2) = D t := by
      dsimp [D]
      field_simp
      ring
    rwa [hd] at h
  have hLog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hInv : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have hlim : Tendsto G atTop (𝓝 0) := by
    simpa only [zero_add, neg_zero, Pi.neg_apply, G, add_div] using (hLog.add hInv).neg
  have hD : IntegrableOn D (Set.Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hG (fun t ht => by
      have hlog := Real.log_nonneg (ha.trans ht.le)
      exact div_nonneg (by linarith) (sq_nonneg _)) hlim
  refine ⟨hD, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hG hD hlim]
  simp [G]

/-- LEAF. Class MEDIUM. Knapowski 1962 page 176, before display 7.3.
Truncating the reciprocal character sum and its logarithmic derivative
has explicit errors from the bounded partial sums of a nonprincipal character. -/
theorem character_sum_errors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (K : ℕ) (hK : 1 ≤ K) :
    ‖(∑ n ∈ Finset.Icc 1 K, ((n : ℂ)⁻¹) * χ (n : ZMod q)) - χ.LFunction 1‖ ≤
        2 * q / (K : ℝ) ∧
      ‖(∑ n ∈ Finset.Icc 1 K, ((Real.log n / (n : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)) +
          deriv χ.LFunction 1‖ ≤ (q : ℝ) * (2 * Real.log K + 2) / K := by
  let D₀ : ℝ → ℝ := fun t => (t ^ 2)⁻¹
  let D₁ : ℝ → ℝ := fun t => (1 + Real.log t) / t ^ 2
  let a : ℝ → ℂ := fun t => (D₀ t : ℂ) * A χ t
  let b : ℝ → ℂ := fun t => ((Real.log t / t ^ 2 : ℝ) : ℂ) * A χ t
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK'
  have hD₀eq (t : ℝ) : D₀ t = t ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    rfl
  have hD₀ : IntegrableOn D₀ (Set.Ioi (1 : ℝ)) := by
    rw [funext hD₀eq]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hD₀int : (∫ t in Set.Ioi (K : ℝ), D₀ t) = (K : ℝ)⁻¹ := by
    simp_rw [hD₀eq]
    rw [integral_Ioi_rpow_of_lt (by norm_num) hK0]
    norm_num [Real.rpow_neg_one]
  have hD₁ := (log_inv_sq_integral 1 le_rfl).1
  have hD₁int := (log_inv_sq_integral K hK').2
  have hFin (f : ℝ → ℝ) (hf : Measurable f) (hle : ∀ t : ℝ, 1 < t → |f t| ≤ D₁ t) :
      IntegrableOn (fun t => (f t : ℂ) * A χ t) (Set.Ioi (1 : ℝ)) := by
    apply (hD₁.const_mul (q : ℝ)).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp hf).mul (measurable_A χ)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (norm_A_le hχ t) (hle t ht) (abs_nonneg _) (Nat.cast_nonneg _)
  have hPos (t : ℝ) (ht : 1 < t) : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have ha : IntegrableOn a (Set.Ioi (1 : ℝ)) := by
    refine hFin D₀ (by dsimp [D₀]; fun_prop) fun t ht => ?_
    dsimp [D₀, D₁]
    rw [abs_of_nonneg (by positivity), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [hPos t ht]) (sq_nonneg _)
  have hb : IntegrableOn b (Set.Ioi (1 : ℝ)) := by
    refine hFin (fun t => Real.log t / t ^ 2) (by fun_prop) fun t ht => ?_
    dsimp [D₁]
    rw [abs_of_nonneg (div_nonneg (hPos t ht) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hpow (t : ℝ) : (t : ℂ) ^ (-(1 + 1) : ℂ) = (D₀ t : ℂ) := by
    rw [show (-(1 + 1) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, zpow_neg]
    simp only [D₀, Complex.ofReal_inv, Complex.ofReal_pow]
    rfl
  have hL : χ.LFunction 1 = ∫ t in Set.Ioi (1 : ℝ), a t := by
    rw [LFunction_eq_integral hχ (by norm_num : (0 : ℝ) < (1 : ℂ).re), one_mul]
    congr 1
    funext t
    rw [hpow, mul_comm]
  have hLd : deriv χ.LFunction 1 = ∫ t in Set.Ioi (1 : ℝ), (a t - b t) := by
    have hev : χ.LFunction =ᶠ[𝓝 (1 : ℂ)] fun z => z * mellin (g χ) (-z) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with z hz
      rw [LFunction_eq_integral hχ hz, integral_eq_mellin]
    have hM := hasDerivAt_mellin_g hχ (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    have hderiv := (hasDerivAt_id (1 : ℂ)).mul (hM.comp 1 (hasDerivAt_neg 1))
    change HasDerivAt (fun z : ℂ => z * mellin (g χ) (-z)) _ 1 at hderiv
    rw [hev.deriv_eq, hderiv.deriv]
    simp only [Function.comp_apply, id_eq, one_mul, mul_neg, mul_one, ← sub_eq_add_neg]
    rw [← integral_eq_mellin, mellin_log_g_eq, integral_sub ha hb]
    congr 1
    · congr 1
      funext t
      rw [hpow, mul_comm]
    · congr 1
      funext t
      rw [hpow]
      dsimp [D₀, b]
      push_cast
      rw [div_eq_mul_inv]
      ring
  have hInv : ‖(∑ n ∈ Finset.Icc 1 K, (n : ℂ)⁻¹ * χ (n : ZMod q)) - χ.LFunction 1‖ ≤
      2 * q / (K : ℝ) := by
    have h := character_abel_error χ hχ (fun t => t⁻¹) (fun t => -D₀ t) D₀
      (fun t ht => hasDerivAt_inv (ne_of_gt (zero_lt_one.trans_le ht)))
      (by dsimp [D₀]; fun_prop) hD₀
      (fun t _ => by rw [abs_neg, abs_of_nonneg (by dsimp [D₀]; positivity)]) K hK
    rw [hD₀int, abs_of_nonneg (inv_nonneg.mpr hK0.le)] at h
    have hRewrite : (fun t => ((-D₀ t : ℝ) : ℂ) * A χ t) = fun t => -a t := by
      funext t
      simp [a]
    rw [hRewrite, integral_neg, ← hL] at h
    push_cast at h
    convert h using 1
    ring
  refine ⟨hInv, ?_⟩
  let F' : ℝ → ℝ := fun t => (1 - Real.log t) / t ^ 2
  have hF' (t : ℝ) (ht : 1 ≤ t) : HasDerivAt (fun t => Real.log t / t) (F' t) t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h := (Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id t) ht0.ne'
    change HasDerivAt (fun t => Real.log t / t) ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t at h
    have heq : (t⁻¹ * t - Real.log t * 1) / t ^ 2 = F' t := by
      dsimp [F']
      field_simp
    rwa [heq] at h
  have hAbs (t : ℝ) (ht : 1 < t) : |F' t| ≤ D₁ t := by
    dsimp [F', D₁]
    rw [abs_div, abs_of_nonneg (sq_nonneg t)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    simpa [abs_of_nonneg (hPos t ht)] using (abs_sub_le (1 : ℝ) 0 (Real.log t))
  have h := character_abel_error χ hχ (fun t => Real.log t / t) F' D₁ hF'
    (by dsimp [F']; fun_prop) hD₁ hAbs K hK
  have heq : (fun t => (F' t : ℂ) * A χ t) = fun t => a t - b t := by
    funext t
    dsimp [F', a, b, D₀]
    push_cast
    ring
  rw [heq, ← hLd, hD₁int,
    abs_of_nonneg (div_nonneg (Real.log_nonneg hK') hK0.le)] at h
  convert h using 1
  ring

/-- LEAF. Class MEDIUM. Knapowski 1962 page 176, before display 7.3.
The divisor weight formula holds with Euler's constant and an explicit
absolute constant in the error term. The real part handles arbitrary
nonprincipal characters as well as the real characters in the paper. -/
theorem divisor_weight_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (x : ℝ) (hx : 2 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ (d : ZMod q)).re) / n) -
      (χ.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) +
        deriv χ.LFunction 1).re| ≤ 36 * q * Real.log x / Real.sqrt x := by
  let f : ℕ → ℝ := fun n => (χ (n : ZMod q)).re
  let N := ⌊x⌋₊
  let K := Nat.sqrt N
  let B := Real.log x + Real.eulerMascheroniConstant
  let U := ∑ n ∈ Ioc 0 K, f n / n
  let V := ∑ n ∈ Ioc 0 K, (Real.log n / n) * f n
  let L := (χ.LFunction 1).re
  let L' := (deriv χ.LFunction 1).re
  let T := ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, f d) / n
  let R := (q : ℝ) * (1 + Real.log x) / Real.sqrt x
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hxlog : (1 / 2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hK : 1 ≤ K := by
    have hN : 1 ≤ N := (Nat.one_le_floor_iff x).2 (by linarith)
    exact (Nat.le_sqrt).2 (by simpa using hN)
  have hk0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK)
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (K : ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    have h := (Nat.sqrt_le' N)
    exact (by exact_mod_cast h : (K : ℝ) ^ 2 ≤ N).trans (Nat.floor_le hx0.le)
  have hks : Real.sqrt x ≤ (K : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : N + 1 ≤ (K + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have h' : (N : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by exact_mod_cast h
    exact (Nat.lt_floor_add_one x).le.trans h'
  have hkx : (K : ℝ) ≤ x :=
    (show (K : ℝ) ≤ N by exact_mod_cast Nat.sqrt_le_self N).trans (Nat.floor_le hx0.le)
  have hlogK : Real.log K ≤ Real.log x := Real.log_le_log hk0 hkx
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hk1
  have hB : 0 ≤ B := by dsimp [B]; linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hB' : B ≤ 1 + Real.log x := by
    dsimp [B]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hpart (m : ℕ) : |∑ n ∈ range m, f n| ≤ (q : ℝ) := by
    have h := (Complex.abs_re_le_norm (∑ n ∈ range m, χ (n : ZMod q))).trans
      (norm_sum_range_le hχ m)
    simpa only [Complex.re_sum, f] using h
  have hcoeff (n : ℕ) : |f n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hHead := divisor_sum_truncated_log f q x (Nat.cast_nonneg _) (by linarith) hcoeff hpart
  have hExpand : (∑ n ∈ Ioc 0 K, (f n / n) * (B - Real.log n)) = B * U - V := by
    dsimp [U, V]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring
  change |T - ∑ n ∈ Ioc 0 K, (f n / n) * (B - Real.log n)| ≤
    2 * K / x + 2 * q / ((K : ℝ) + 1) * (harmonic K : ℝ) at hHead
  rw [hExpand] at hHead
  obtain ⟨hLC, hL'C⟩ := character_sum_errors χ hχ K hK
  have hL : |U - L| ≤ 2 * q / (K : ℝ) := by
    have h := (Complex.abs_re_le_norm _).trans hLC
    dsimp [U, L]
    rw [Complex.sub_re, Complex.re_sum] at h
    have heq (n : ℕ) : ((n : ℂ)⁻¹ * χ (n : ZMod q)).re = f n / n := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, f]
      rw [div_eq_mul_inv, mul_comm]
    simpa only [heq, show Finset.Ioc 0 K = Finset.Icc 1 K by rfl] using h
  have hL' : |V + L'| ≤ (q : ℝ) * (2 * Real.log K + 2) / K := by
    have h := (Complex.abs_re_le_norm _).trans hL'C
    dsimp [V, L']
    rw [Complex.add_re, Complex.re_sum] at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, f,
      show Finset.Ioc 0 K = Finset.Icc 1 K by rfl] using h
  have hR₀ : 2 / Real.sqrt x ≤ 2 * R := by
    have hNum : 1 ≤ (q : ℝ) * (1 + Real.log x) := by
      exact one_le_mul_of_one_le_of_one_le hq (by linarith)
    dsimp [R]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have hR₁ : 2 * (K : ℝ) / x ≤ 2 * R :=
    calc
      _ ≤ 2 * Real.sqrt x / x := div_le_div_of_nonneg_right (by linarith) hx0.le
      _ = 2 / Real.sqrt x := by field_simp; nlinarith [Real.sq_sqrt hx0.le]
      _ ≤ _ := hR₀
  have hharm : (harmonic K : ℝ) ≤ 1 + Real.log x := (harmonic_le_one_add_log K).trans (by linarith)
  have hR₂ : 2 * q / ((K : ℝ) + 1) * (harmonic K : ℝ) ≤ 2 * R := by
    have hfrac := div_le_div_of_nonneg_left (show 0 ≤ 2 * (q : ℝ) by positivity) hs0 hks
    have hh0 : 0 ≤ (harmonic K : ℝ) := by
      exact_mod_cast (harmonic_pos (Nat.ne_of_gt hK)).le
    dsimp [R]
    calc
      _ ≤ (2 * q / Real.sqrt x) * (1 + Real.log x) := mul_le_mul hfrac hharm hh0 (by positivity)
      _ = _ := by ring
  have hScale : ((K : ℝ)⁻¹) ≤ 2 / Real.sqrt x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hk0 hs0, one_mul]
    linarith
  have hR₃ : |B * (U - L)| ≤ 4 * R := by
    rw [abs_mul, abs_of_nonneg hB]
    have hquot : 2 * q / (K : ℝ) ≤ 4 * q / Real.sqrt x := by
      calc
        _ = (2 * q) * (K : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 * q) * (2 / Real.sqrt x) := mul_le_mul_of_nonneg_left hScale (by positivity)
        _ = _ := by ring
    dsimp [R]
    calc
      _ ≤ (1 + Real.log x) * (4 * q / Real.sqrt x) :=
        mul_le_mul hB' (hL.trans hquot) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hR₄ : |V + L'| ≤ 4 * R := by
    dsimp [R]
    calc
      _ ≤ ((q : ℝ) * (2 * Real.log K + 2)) * (K : ℝ)⁻¹ := hL'.trans_eq (div_eq_mul_inv _ _)
      _ ≤ ((q : ℝ) * (2 * Real.log x + 2)) * (2 / Real.sqrt x) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hScale (by positivity) ?_
        · linarith
        · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring
  have hEq : (χ.LFunction 1 * (B : ℂ) + deriv χ.LFunction 1).re = B * L + L' := by
    simp [Complex.mul_re, L, L', mul_comm]
  change |T - (χ.LFunction 1 * (B : ℂ) + deriv χ.LFunction 1).re| ≤ _
  rw [hEq, show T - (B * L + L') = (T - (B * U - V)) + B * (U - L) - (V + L') by ring]
  have hTriangle := abs_sub_le ((T - (B * U - V)) + B * (U - L)) 0 (V + L')
  simp only [sub_zero, zero_sub, abs_neg] at hTriangle
  have hTriangle' := abs_add_le (T - (B * U - V)) (B * (U - L))
  have htotal : 12 * R ≤ 36 * q * Real.log x / Real.sqrt x := by
    dsimp [R]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs0.le
    have h := mul_le_mul_of_nonneg_left (show 1 + Real.log x ≤ 3 * Real.log x by linarith)
      (show 0 ≤ 12 * (q : ℝ) by positivity)
    nlinarith only [h]
  linarith only [hHead, hR₁, hR₂, hR₃, hR₄, hTriangle, hTriangle', htotal]

end LeanLab.ExceptionalSet.PracharHyperbola798
