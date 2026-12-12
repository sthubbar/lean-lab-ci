import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129
import LeanLab.PNTPort.ExplicitPsi1.CharEdges1122
import LeanLab.PNTPort.DirichletZF.ZeroFreeReal
import LeanLab.Linnik.Decomp1532b2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Knapowski 1962, pages 172 and 173, display 4.1.
Control the logarithmic derivative on the new left line.
The functional equation handles primitive characters.
The finite Euler factors give the bound at the original modulus.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLeftLogDeriv
open Complex Finset Filter Topology
open KnapowskiSec36Split1129
open LeanLab.PNTPort.ExplicitPsi1.CharEdges1122

/-- Knapowski 1962, page 172. The logarithmic derivative of the real gamma factor shifts by two with a reciprocal correction. -/
private theorem logDeriv_gammaR_recurrence {z : ℂ} (hz : z ≠ 0) (hgamma : Gammaℝ z ≠ 0) :
    logDeriv Gammaℝ z = logDeriv Gammaℝ (z + 2) - 1 / z := by
  have he : (fun w : ℂ => Gammaℝ (w + 2)) =ᶠ[𝓝 z]
      (fun w : ℂ => (Gammaℝ w * w) * (2 * (Real.pi : ℂ))⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [Gammaℝ_add_two hw]
    ring
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hleft : logDeriv (fun w : ℂ => Gammaℝ (w + 2)) z =
      logDeriv Gammaℝ (z + 2) := by
    simp only [logDeriv_apply, deriv_comp_add_const]
  have h := (logDeriv_congr_nhds he).eq_of_nhds
  rw [hleft, logDeriv_mul_const _ _ (inv_ne_zero h2π)] at h
  change logDeriv Gammaℝ (z + 2) = logDeriv (Gammaℝ * id) z at h
  rw [logDeriv_mul _ hgamma hz (Gammaℝ_differentiableAt_of_ne hgamma) differentiableAt_id,
    logDeriv_id] at h
  linear_combination -h

/-- Knapowski 1962, page 172. The gamma factor has a logarithmic bound throughout the left band. -/
private theorem gamma_logDerivative_neg_band :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ),
      -1 / 2 ≤ s.re → s.re ≤ -1 / 4 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖ ≤ A * Real.log (‖s‖ + 2) := by
  obtain ⟨C, hC, hright⟩ := logDeriv_Gammaℝ_right1122
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * C + 4 / Real.log 2, by positivity, ?_⟩
  intro m χ s hlo hhi
  obtain ⟨a, ha, hA⟩ := gammaFactor_eq_shift χ
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have ha₁ : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  let z : ℂ := s + (a : ℂ)
  have hzre : z.re = s.re + a := by simp [z]
  have hsz : (1 : ℝ) ≤ (z + 2).re := by
    norm_num [Complex.add_re, hzre]
    linarith
  have hquarter : (1 / 4 : ℝ) ≤ ‖z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · rw [hzre, Nat.cast_zero, add_zero, abs_of_nonpos (by linarith)]
      linarith
    · rw [hzre, Nat.cast_one, abs_of_nonneg (by linarith)]
      linarith
  have hz : z ≠ 0 := by
    intro h
    simp [h] at hquarter
    linarith
  have hG : Gammaℝ z ≠ 0 := by
    intro h0
    have hpos := Gammaℝ_ne_zero_of_re_pos (show 0 < (z + 2).re by linarith)
    rw [Gammaℝ_add_two hz, h0, zero_mul, zero_div, zero_div] at hpos
    exact hpos rfl
  rw [logDeriv_gammaFactor_eq χ hA hG, logDeriv_gammaR_recurrence hz hG]
  have hnorm : ‖z + 2‖ ≤ ‖s‖ + 4 := by
    calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖s‖ + ‖(a : ℂ)‖) + ‖(2 : ℂ)‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖s‖ + 4 := by simp; linarith
  have hL : Real.log (‖z + 2‖ + 2) ≤ 4 * Real.log (‖s‖ + 2) := by
    have hL1 : ‖z + 2‖ + 2 ≤ 4 * (‖s‖ + 2) := by linarith [norm_nonneg s]
    have hn : 0 < ‖z + 2‖ + 2 := by positivity
    refine (Real.log_le_log hn hL1).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [norm_nonneg s] : 2 ≤ ‖s‖ + 2)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    linarith
  have hOne : ‖(1 : ℂ) / z‖ ≤ 4 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hz)]
    linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by linarith [norm_nonneg s] : 2 ≤ ‖s‖ + 2)
  calc
    _ ≤ ‖logDeriv Gammaℝ (z + 2)‖ + ‖(1 : ℂ) / z‖ := norm_sub_le _ _
    _ ≤ C * Real.log (‖z + 2‖ + 2) + 4 := add_le_add (hright _ hsz) hOne
    _ ≤ (4 * C + 4 / Real.log 2) * Real.log (‖s‖ + 2) := by
      have h1 := mul_le_mul_of_nonneg_left hL hC
      have h2 : 4 ≤ 4 / Real.log 2 * Real.log (‖s‖ + 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        linarith
      nlinarith only [h1, h2]

/-- Knapowski 1962, page 172. The primitive L function has no zeros in the negative band and has a uniform logarithmic derivative bound there. -/
private theorem primitive_logDerivative_neg_band :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ -1 / 4 →
      χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * Real.log (q * (‖s‖ + 2)) := by
  obtain ⟨AL, hAL, hL⟩ := gamma_logDerivative_neg_band
  obtain ⟨AR, hAR, hR⟩ := logDeriv_Gammaℝ_right1122
  obtain ⟨AC, hAC, hC⟩ := LeanLab.Linnik.Decomp1532b2.norm_logDeriv_right_halfplane
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 2 * AR + AL + (4 + AC) / Real.log 2, by positivity, ?_⟩
  intro q _ χ hχ s hs₁ hs₂
  have hint (n : ℤ) : s ≠ n := by
    intro h
    have h' : s.re = n := by rw [h]; simp
    by_cases hn : 0 ≤ n
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
  obtain ⟨hne, he⟩ := logDeriv_fe_far1122 hχ (by linarith) hint
  refine ⟨hne, ?_⟩
  let L := Real.log (q * (‖s‖ + 2))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLq : Real.log q ≤ L := Real.log_le_log (by linarith) (by nlinarith [norm_nonneg s])
  have hLs : Real.log (‖s‖ + 2) ≤ L := Real.log_le_log (by positivity) (by nlinarith [norm_nonneg s])
  have hL2 : Real.log 2 ≤ L := (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])).trans hLs
  have h1 : ‖(Real.log q : ℂ)‖ ≤ L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hq)]
    exact hLq
  have ha1 : ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖ ≤ AL * L :=
    (hL q χ s hs₁ hs₂).trans (mul_le_mul_of_nonneg_left hLs hAL)
  have ha2 : ‖logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)‖ ≤ 2 * AR * L := by
    obtain ⟨a, ha, hshift⟩ := gammaFactor_eq_shift χ⁻¹
    have hcast : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    have hre : (1 : ℝ) ≤ (1 - s + a).re := by
      simp only [add_re, sub_re, one_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) a]
    rw [logDeriv_gammaFactor_eq χ⁻¹ hshift (Gammaℝ_ne_zero_of_re_pos (by linarith))]
    have hn : ‖1 - s + (a : ℂ)‖ ≤ ‖s‖ + 2 := by
      calc
        _ ≤ ‖(1 : ℂ) - s‖ + ‖(a : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖s‖) + ‖(a : ℂ)‖ := add_le_add_left (norm_sub_le _ _) _
        _ ≤ _ := by simp; linarith
    have hh := log_norm_add_two_le hn
    have hslog : Real.log (‖1 - s + (a : ℂ)‖ + 2) ≤ 2 * L := by linarith
    exact (hR _ hre).trans (by
      have h := mul_le_mul_of_nonneg_left hslog hAR
      linarith)
  have ha3 : ‖deriv (χ⁻¹).LFunction (1 - s) / (χ⁻¹).LFunction (1 - s)‖ ≤
      (4 + AC) / Real.log 2 * L := by
    have hd : -s.re ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hh := hC q χ⁻¹ (-s.im) (-s.re) hd
    have heq : (1 : ℂ) + ((-s.re : ℝ) : ℂ) + Complex.I * ((-s.im : ℝ) : ℂ) = 1 - s := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq] at hh
    have hInv : 1 / (-s.re) ≤ 4 := by
      rw [div_le_iff₀ hd.1]
      linarith
    have hF : 4 + AC ≤ (4 + AC) / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      gcongr
    exact hh.trans ((add_le_add_left hInv AC).trans hF)
  rw [logDeriv_apply, he]
  calc
    _ ≤ ‖(Real.log q : ℂ)‖ + ‖logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)‖ +
          ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖ +
          ‖deriv (χ⁻¹).LFunction (1 - s) / (χ⁻¹).LFunction (1 - s)‖ := by
      let x : ℂ := (Real.log q : ℂ)
      let y : ℂ := logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)
      let z : ℂ := logDeriv (DirichletCharacter.gammaFactor χ) s
      let w : ℂ := deriv (χ⁻¹).LFunction (1 - s) / (χ⁻¹).LFunction (1 - s)
      change ‖-x - y - z - w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖
      calc
        _ ≤ ‖-x - y - z‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ (‖-x - y‖ + ‖z‖) + ‖w‖ := add_le_add_left (norm_sub_le _ _) _
        _ ≤ ((‖-x‖ + ‖y‖) + ‖z‖) + ‖w‖ := add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
        _ = _ := by rw [norm_neg]
    _ ≤ L + 2 * AR * L + AL * L + (4 + AC) / Real.log 2 * L :=
      add_le_add (add_le_add (add_le_add h1 ha2) ha1) ha3
    _ = _ := by dsimp [L]; ring


/-- Knapowski 1962, page 172. Each finite Euler factor is nonzero in the negative band and its logarithmic derivative is bounded by a constant times log p. -/
private theorem eulerFactor_left_bound {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (s : ℂ) (hs : s.re ≤ -1 / 4) :
    (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 ∧
    ‖logDeriv (fun z : ℂ => 1 - χ p * (p : ℂ) ^ (-z)) s‖ ≤
      (1 + ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹) * Real.log p := by
  let D := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hd : 1 < D := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  by_cases hχ : χ (p : ZMod q) = 0
  · simpa [hχ, D] using (show 0 ≤ (1 + (D - 1)⁻¹) * Real.log p by positivity)
  let w := χ p * (p : ℂ) ^ (-s)
  have hu : IsUnit (p : ZMod q) := MulChar.apply_ne_zero_iff.mp hχ
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hnw : ‖w‖ = (p : ℝ) ^ (-s.re) := by
    rw [show ‖w‖ = _ from norm_mul ..,
      show ‖χ (p : ZMod q)‖ = 1 from χ.unit_norm_eq_one hu.unit,
      one_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  have hwlo : D ≤ ‖w‖ := by
    rw [hnw]
    exact (Real.rpow_le_rpow (by norm_num) h2p (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
  have hnorm : ‖w‖ - 1 ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le w (1 : ℂ)
    rwa [norm_one, norm_sub_rev] at h
  have hd0 : 0 < ‖w‖ - 1 := by linarith
  have hden : 0 < ‖1 - w‖ := hd0.trans_le hnorm
  have hW : 1 - w ≠ 0 := norm_pos_iff.mp hden
  refine ⟨hW, ?_⟩
  have hD (z : ℂ) : HasDerivAt (fun z : ℂ => 1 - χ p * (p : ℂ) ^ (-z))
      (χ p * ((p : ℂ) ^ (-z) * Complex.log p)) z := by
    have hd := (hasDerivAt_id z).neg.const_cpow (Or.inl hpn)
    convert (hd.const_mul (χ p)).const_sub (1 : ℂ) using 1 <;> simp [Pi.neg_apply]
  have hlogcast : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [logDeriv_apply, (hD s).deriv]
  rw [← mul_assoc]
  change ‖(w * Complex.log p) / (1 - w)‖ ≤ _
  rw [norm_div, norm_mul, hlogcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ ‖w‖ * Real.log p / (‖w‖ - 1) := div_le_div_of_nonneg_left (by positivity) hd0 hnorm
    _ = (1 + (‖w‖ - 1)⁻¹) * Real.log p := by
      field_simp
      ring
    _ ≤ _ := by
      gcongr

/-- Knapowski 1962, page 172. The finite Euler product contributes a constant times the logarithm of the modulus. -/
private theorem eulerProduct_left_bound {m q : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s.re ≤ -1 / 4) :
    (∏ p ∈ m.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 ∧
    ‖logDeriv (fun z : ℂ => ∏ p ∈ m.primeFactors, (1 - χ p * (p : ℂ) ^ (-z))) s‖ ≤
      (1 + ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹) * Real.log m := by
  have hpr (p : ℕ) (hp : p ∈ m.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hne p hp := (eulerFactor_left_bound χ (hpr p hp) s hs).1
  have hdiff (p : ℕ) (hp : p ∈ m.primeFactors) :
      DifferentiableAt ℂ (fun z : ℂ => 1 - χ p * (p : ℂ) ^ (-z)) s := by
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (hpr p hp).ne_zero
    exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _ |>.const_sub _
  refine ⟨Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  rw [logDeriv_fun_prod hne hdiff]
  let C := (1 + ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hd : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    positivity
  calc
    _ ≤ ∑ p ∈ m.primeFactors, ‖logDeriv (fun z : ℂ => 1 - χ p * (p : ℂ) ^ (-z)) s‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ m.primeFactors, C * Real.log p :=
      Finset.sum_le_sum fun p hp => (eulerFactor_left_bound χ (hpr p hp) s hs).2
    _ = C * ∑ p ∈ m.primeFactors, Real.log p := (Finset.mul_sum ..).symm
    _ ≤ C * Real.log m := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.log_prod (fun p hp => by exact_mod_cast (hpr p hp).ne_zero)]
      rw [← Nat.cast_prod]
      have hprod : 0 < ∏ p ∈ m.primeFactors, p :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (hpr p hp).ne_zero))
      exact Real.log_le_log (by exact_mod_cast hprod)
        (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.prod_primeFactors_dvd m))

/-- Knapowski 1962, page 172. The primitive and Euler product bounds give the logarithmic derivative bound at the original modulus. -/
private theorem logDerivative_neg_band :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
      -1 / 2 ≤ s.re → s.re ≤ -1 / 4 →
      χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * Real.log (m * (‖s‖ + 2)) := by
  obtain ⟨CP, hCP, hp⟩ := primitive_logDerivative_neg_band
  let CE := (1 + ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹)
  have hCE : 0 ≤ CE := by
    dsimp [CE]
    have h : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    positivity
  refine ⟨CP + CE, add_nonneg hCP hCE, ?_⟩
  intro m _ χ s hs₁ hs₂
  let q := χ.conductor
  let ψ := χ.primitiveCharacter
  let : NeZero q := ⟨χ.conductor_ne_zero⟩
  have hqm : q ∣ m := χ.conductor_dvd_level
  have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let E : ℂ → ℂ := fun z => ∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-z))
  have hE := eulerProduct_left_bound (m := m) ψ s hs₂
  change E s ≠ 0 ∧ ‖logDeriv E s‖ ≤ CE * Real.log m at hE
  have hev : χ.LFunction =ᶠ[𝓝 s] (ψ.LFunction * E) := by
    have hs : s ≠ 1 := by
      intro h
      simp [h] at hs₂
      linarith
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]
    rw [DirichletCharacter.LFunction_changeLevel _ _ (Or.inr hz)]
    rfl
  have hψL := hp q ψ hψ s hs₁ hs₂
  refine ⟨?_, ?_⟩
  · rw [hev.eq_of_nhds]
    exact mul_ne_zero hψL.1 hE.1
  have hdψ : DifferentiableAt ℂ ψ.LFunction s := by
    apply DirichletCharacter.differentiableAt_LFunction
    left
    intro h
    simp [h] at hs₂
    linarith
  have hdE : DifferentiableAt ℂ E s := by
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact ((differentiableAt_id.neg.const_cpow (Or.inl hpn)).const_mul _).const_sub _
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hψL.1 hE.1 hdψ hdE]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hq1 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hle : (q : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm
  have hLL : Real.log (q * (‖s‖ + 2)) ≤ Real.log (m * (‖s‖ + 2)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hle (by positivity))
  have hLM : Real.log m ≤ Real.log (m * (‖s‖ + 2)) :=
    Real.log_le_log (by linarith) (by nlinarith [norm_nonneg s])
  exact (norm_add_le _ _).trans ((add_le_add
    (hψL.2.trans (mul_le_mul_of_nonneg_left hLL hCP))
    (hE.2.trans (mul_le_mul_of_nonneg_left hLM hCE))).trans_eq (by ring))

/-- LEAF. Class MEDIUM. Knapowski 1962, page 172, the logarithmic derivative on the new left line.
The nonzero shift stays within one quarter of the left line. -/
theorem knapowski_product_logDerivative_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m] (_ : 2 ≤ m)
        (χ₁ χ : DirichletCharacter ℂ m) (gap t : ℝ),
      0 ≤ gap → gap ≤ 1 / 4 →
      let z : ℂ := -1 / 2 + (t : ℂ) * Complex.I
      let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + (gap : ℂ))
      f z ≠ 0 ∧ ‖logDeriv f z‖ ≤ C * Real.log (m * (|t| + 1)) := by
  obtain ⟨C, hC, hL⟩ := logDerivative_neg_band
  refine ⟨6 * C, by positivity, ?_⟩
  intro m _ hm χ₁ χ gap t hgap hcut z f
  have hz : z.re = -1 / 2 := by simp [z]
  have hshift : (z + (gap : ℂ)).re = -1 / 2 + gap := by simp [hz]
  obtain ⟨h₁, hb₁⟩ := hL m χ z (by rw [hz]) (by rw [hz]; norm_num)
  obtain ⟨h₂, hb₂⟩ := hL m (χ * χ₁) (z + (gap : ℂ))
    (by rw [hshift]; linarith) (by rw [hshift]; linarith)
  have hne₁ : z ≠ (1 : ℂ) := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hne₂ : z + (gap : ℂ) ≠ 1 := by
    intro h
    rw [h, one_re] at hshift
    linarith
  have hd₁ := DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hne₁)
  have hd₂ : DifferentiableAt ℂ (fun w : ℂ => (χ * χ₁).LFunction (w + (gap : ℂ))) z :=
    ((χ * χ₁).differentiableAt_LFunction _ (Or.inl hne₂)).comp z (differentiableAt_id.add_const _)
  refine ⟨mul_ne_zero h₁ h₂, ?_⟩
  change ‖logDeriv (χ.LFunction * fun w : ℂ => (χ * χ₁).LFunction (w + (gap : ℂ))) z‖ ≤ _
  rw [logDeriv_mul z h₁ h₂ hd₁ hd₂]
  have hlog : logDeriv (fun w : ℂ => (χ * χ₁).LFunction (w + (gap : ℂ))) z =
      logDeriv (χ * χ₁).LFunction (z + (gap : ℂ)) := by
    simp only [logDeriv_apply, deriv_comp_add_const]
  rw [hlog]
  have hzn : ‖z‖ ≤ |t| + 1 / 2 := by
    have h := norm_add_le (-1 / 2 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    convert h using 1
    rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
    ring
  have hshiftNorm : ‖z + (gap : ℂ)‖ ≤ |t| + 1 := by
    have h := norm_add_le z (gap : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgap] at h
    linarith
  let L := Real.log (m * (|t| + 1))
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (2 : ℝ) ≤ m * (|t| + 1) := by nlinarith [abs_nonneg t]
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hM
  have hb (w : ℂ) (hw : ‖w‖ ≤ |t| + 1) :
      Real.log (m * (‖w‖ + 2)) ≤ 3 * L := by
    have h : (m : ℝ) * (‖w‖ + 2) ≤ 4 * (m * (|t| + 1)) := by
      have h' : ‖w‖ + 2 ≤ 4 * (|t| + 1) := by linarith [abs_nonneg t]
      nlinarith only [mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ m by positivity)]
    refine (Real.log_le_log (by positivity) h).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    change _ + L ≤ _
    linarith
  calc
    _ ≤ ‖logDeriv χ.LFunction z‖ + ‖logDeriv (χ * χ₁).LFunction (z + (gap : ℂ))‖ := norm_add_le _ _
    _ ≤ C * (3 * L) + C * (3 * L) := add_le_add
      (hb₁.trans (mul_le_mul_of_nonneg_left (hb z (by linarith)) hC))
      (hb₂.trans (mul_le_mul_of_nonneg_left (hb _ hshiftNorm) hC))
    _ = _ := by dsimp [L]; ring


/-- Knapowski 1962, page 172. On the new line the kernel has an integrable majorant with the needed exponential saving. -/
private theorem leftSmoothedKernel_bound (U alpha beta c rlog : ℝ) (r : ℕ)
    (hU : 1 ≤ U) (ha : 1 < alpha) (hb₁ : 1 / 2 ≤ beta) (hb₂ : beta < 1)
    (hc : 12 ≤ c) (hr : 4 ≤ r) (hlog : rlog = (1 - beta) * Real.log U)
    (hrlo : c * rlog ≤ r) (t : ℝ) :
    let B := alpha / (1 - beta)
    let w : ℂ := ((-1 / 2 - beta : ℝ) : ℂ) + (t : ℂ) * Complex.I
    ‖(Complex.exp ((2 * B : ℝ) * w) *
      ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / (2 * (B : ℂ) * w))) ^ r‖ ≤
      (1 / alpha) ^ r * U⁻¹ ^ 2 * ((1 + t ^ 2)⁻¹ ^ 2) := by
  intro B w
  have hB : 0 < B := by dsimp [B]; positivity
  have hre : w.re = -1 / 2 - beta := by simp [w]
  have him : w.im = t := by simp [w]
  have hwσ : w.re ≤ -1 := by rw [hre]; linarith
  have hwn : ‖w‖ ^ 2 = (-1 / 2 - beta) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him, sq, sq]
  have hnorm2 : 1 + t ^ 2 ≤ ‖w‖ ^ 2 := by rw [hwn]; nlinarith
  have hnorm1 : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w, sq_nonneg t]
  have hG : ‖Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))‖ ≤
      2 * Real.exp (-(B * w.re)) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hm : B * w.re ≤ -(B * w.re) := by nlinarith
    linarith [Real.exp_le_exp.mpr hm]
  have hf : ‖Complex.exp ((2 * B : ℝ) * w) *
      ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / (2 * (B : ℂ) * w))‖ ≤
      Real.exp (B * w.re) * B⁻¹ * ‖w‖⁻¹ := by
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG (by positivity))
      (by positivity)).trans_eq ?_
    have heq : (2 * Real.exp (-(B * w.re))) / (2 * B * ‖w‖) =
        Real.exp (-(B * w.re)) * (B⁻¹ * ‖w‖⁻¹) := by
      field_simp
    rw [heq, ← mul_assoc, ← Real.exp_add,
      show 2 * B * w.re + -(B * w.re) = B * w.re by ring]
    ring
  have he : Real.exp (B * w.re) ^ r ≤ U⁻¹ ^ 2 := by
    have hU₀ : 0 < U := by linarith
    have hlogU := Real.log_nonneg hU
    have hrB : 2 * Real.log U ≤ (r : ℝ) * B := by
      have hr' := mul_le_mul_of_nonneg_right hrlo hB.le
      rw [hlog] at hr'
      have heq : c * ((1 - beta) * Real.log U) * B = c * alpha * Real.log U := by
        dsimp [B]
        field_simp
      rw [heq] at hr'
      have hca : 2 ≤ c * alpha := by nlinarith
      exact (mul_le_mul_of_nonneg_right hca hlogU).trans hr'
    have hrw : (r : ℝ) * (B * w.re) ≤ -(2 * Real.log U) := by
      have hrB0 : 0 ≤ (r : ℝ) * B := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hwσ hrB0, hrB]
    rw [← Real.exp_nat_mul, ← Real.exp_log hU₀, ← Real.exp_neg, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hBa : alpha ≤ B := by
    dsimp [B]
    rw [le_div_iff₀ (sub_pos.mpr hb₂)]
    nlinarith
  have hBinv : B⁻¹ ^ r ≤ (1 / alpha) ^ r := by
    rw [one_div]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hBa) _
  have hwinv : ‖w‖⁻¹ ^ r ≤ (1 + t ^ 2)⁻¹ ^ 2 := by
    have h₄ : (1 + t ^ 2) ^ 2 ≤ ‖w‖ ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hnorm2 2
      rwa [← pow_mul] at h
    rw [inv_pow, inv_pow]
    exact inv_anti₀ (by positivity) (h₄.trans (pow_le_pow_right₀ hnorm1 hr))
  rw [norm_pow]
  calc
    _ ≤ (Real.exp (B * w.re) * B⁻¹ * ‖w‖⁻¹) ^ r :=
      pow_le_pow_left₀ (norm_nonneg _) hf r
    _ = B⁻¹ ^ r * Real.exp (B * w.re) ^ r * ‖w‖⁻¹ ^ r := by simp only [mul_pow]; ring
    _ ≤ _ := by gcongr

open MeasureTheory

private noncomputable def knapowskiLeftIntegrand {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (gap alpha : ℝ) (ρ : ℂ) (r : ℕ) (t : ℝ) : ℂ :=
  let B := alpha / (1 - ρ.re)
  let w : ℂ := ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
  (Complex.exp ((2 * B : ℝ) * w) *
    ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / (2 * (B : ℂ) * w))) ^ r *
      logDeriv (fun s : ℂ => χ.LFunction s * (χ * χ₁).LFunction (s + (gap : ℂ))) (ρ + w)

/-- LEAF. Class MEDIUM. Knapowski 1962, pages 172 and 173, display 4.1.
The shifted integral converges and its normalized norm is at most the
one over alpha to the power r error used after the shift. -/
private theorem left_integral_error_bound :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (m : ℕ) [NeZero m] (_ : K ≤ (m : ℝ))
       (χ₁ χ : DirichletCharacter ℂ m) (gap alpha c : ℝ) (ρ : ℂ) (r : ℕ),
      0 ≤ gap → gap ≤ 1 / 4 → 1 < alpha → 12 ≤ c →
      1 / 2 ≤ ρ.re → ρ.re < 1 → 4 ≤ r →
      c * ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|))) ≤ r →
      Integrable (knapowskiLeftIntegrand χ₁ χ gap alpha ρ r) ∧
      ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, knapowskiLeftIntegrand χ₁ χ gap alpha ρ r t‖ ≤
        (1 / alpha) ^ r := by
  obtain ⟨C, hC, hL⟩ := knapowski_product_logDerivative_left
  refine ⟨max 2 (C + 1), le_max_left _ _, ?_⟩
  intro m _ hm χ₁ χ gap alpha c ρ r hgap hcut ha hc hρ₁ hρ₂ hr hrlo
  let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + (gap : ℂ))
  let U : ℝ := m * (1 + |ρ.im|)
  let B := alpha / (1 - ρ.re)
  let a : ℝ := (1 / alpha) ^ r
  let g : ℝ → ℂ := knapowskiLeftIntegrand χ₁ χ gap alpha ρ r
  let w : ℝ → ℂ := fun t => ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hm₂ : (2 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm₂' : 2 ≤ m := by exact_mod_cast hm₂
  have hU : (m : ℝ) ≤ U := by
    dsimp [U]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (abs_nonneg ρ.im)]
  have hU₁ : 1 ≤ U := by linarith
  have hU₀ : 0 < U := by linarith
  have hLog := Real.log_nonneg hU₁
  have hB : 0 < B := by dsimp [B]; positivity
  have hline (t : ℝ) : ρ + w t = -1 / 2 + ((ρ.im + t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w, sub_eq_add_neg]
  have logbound (t : ℝ) : f (ρ + w t) ≠ 0 ∧
      ‖logDeriv f (ρ + w t)‖ ≤ C * Real.log (m * (|ρ.im + t| + 1)) := by
    rw [hline]
    exact hL m hm₂' χ₁ χ gap (ρ.im + t) hgap hcut
  have hbnd (t : ℝ) : Real.log (m * (|ρ.im + t| + 1)) ≤
      (Real.log U + 1) * (1 + t ^ 2) := by
    have he : (m : ℝ) * (|ρ.im + t| + 1) ≤ U * (1 + |t|) := by
      have h : |ρ.im + t| + 1 ≤ (1 + |ρ.im|) * (1 + |t|) := by
        nlinarith only [abs_add_le ρ.im t, mul_nonneg (abs_nonneg ρ.im) (abs_nonneg t)]
      dsimp [U]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have ht : |t| ≤ 1 + t ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|t| - (1 / 2 : ℝ))]
    refine (Real.log_le_log (by positivity) he).trans ?_
    rw [Real.log_mul hU₀.ne' (by positivity)]
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| by positivity)
    nlinarith only [hl, ht, mul_nonneg hLog (sq_nonneg t)]
  let A := a * U⁻¹ ^ 2 * (C * (Real.log U + 1))
  have hA : 0 ≤ A := by dsimp [A, a]; positivity
  have hg (t : ℝ) : ‖g t‖ ≤ A * (1 + t ^ 2)⁻¹ := by
    have hkernel := leftSmoothedKernel_bound U alpha ρ.re c
      ((1 - ρ.re) * Real.log U) r hU₁ ha hρ₁ hρ₂ hc hr rfl hrlo t
    have hlog := (logbound t).2.trans (mul_le_mul_of_nonneg_left (hbnd t) hC)
    dsimp only [g, knapowskiLeftIntegrand]
    rw [norm_mul]
    refine (mul_le_mul hkernel hlog (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [A, a]
    field_simp
  have hwt (t : ℝ) : w t ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [w] at hh
    linarith
  have ch : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    have hLc : ContinuousAt (logDeriv f) (ρ + w t) := by
      have hA : AnalyticAt ℂ f (ρ + w t) := by
        apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
        have hf : (ρ + w t).re + gap < 0 := by rw [hline]; simp; linarith
        filter_upwards [(isOpen_lt (Complex.continuous_re.add continuous_const) continuous_const).mem_nhds hf]
          with s hs
        change s.re + gap < 0 at hs
        have hs₁ : s ≠ 1 := by
          intro h
          simp [h] at hs
          linarith
        have hs₂ : s + (gap : ℂ) ≠ 1 := by
          intro h
          have hh := congrArg Complex.re h
          simp at hh
          linarith
        exact (χ.differentiableAt_LFunction s (Or.inl hs₁)).mul
          (((χ * χ₁).differentiableAt_LFunction _ (Or.inl hs₂)).comp s (differentiableAt_id.add_const _))
      exact hA.deriv.continuousAt.div hA.continuousAt (logbound t).1
    have hcbase : ContinuousAt (fun t : ℝ => ρ + w t) t := by dsimp [w]; fun_prop
    have hLc' : ContinuousAt (fun t : ℝ => logDeriv f (ρ + w t)) t := Filter.Tendsto.comp hLc hcbase
    have hkc : ContinuousAt (fun u : ℝ => (Complex.exp ((2 * B : ℝ) * w u) *
        ((Complex.exp ((B : ℂ) * w u) - Complex.exp (-((B : ℂ) * w u))) /
          (2 * (B : ℂ) * w u))) ^ r) t := by
      have hz : 2 * (B : ℂ) * w t ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hB.ne')) (hwt t)
      apply ContinuousAt.pow
      apply ContinuousAt.mul (by dsimp [w]; fun_prop)
      exact ContinuousAt.div (by dsimp [w]; fun_prop) (by dsimp [w]; fun_prop) hz
    exact hkc.mul hLc'
  have hM := integrable_inv_one_add_sq.const_mul A
  refine ⟨hM.mono' ch.aestronglyMeasurable (ae_of_all _ hg), ?_⟩
  have hnorm := norm_integral_le_of_norm_le hM (ae_of_all _ hg)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hnorm
  change ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, g t‖ ≤ a
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  have h1 : C ≤ U := by linarith [le_trans (le_max_right 2 (C + 1)) hm]
  have h2 : Real.log U + 1 ≤ U := by linarith [Real.log_le_sub_one_of_pos hU₀]
  have h3 : A ≤ a := by
    have hpart : C * (Real.log U + 1) ≤ U ^ 2 := by
      simpa [pow_two] using mul_le_mul h1 h2 (by positivity) hU₀.le
    have hh : U⁻¹ ^ 2 * U ^ 2 = 1 := by field_simp
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    calc
      A = (a * U⁻¹ ^ 2) * (C * (Real.log U + 1)) := rfl
      _ ≤ (a * U⁻¹ ^ 2) * U ^ 2 :=
        mul_le_mul_of_nonneg_left hpart (mul_nonneg ha0 (by positivity))
      _ = a := by rw [mul_assoc, hh, mul_one]
  calc _ ≤ (2 * Real.pi)⁻¹ * (a * Real.pi) := by gcongr
    _ ≤ _ := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, show 0 ≤ a by positivity]



/-- LEAF. Class MEDIUM. Knapowski 1962, pages 172 and 173, display 4.1.
This is the bound on the shifted line with the paper's kernel and product. -/
theorem knapowski_left_integral_error :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (m : ℕ) [NeZero m] (_ : K ≤ (m : ℝ))
       (χ₁ χ : DirichletCharacter ℂ m) (gap alpha c : ℝ) (ρ : ℂ) (r : ℕ),
      0 ≤ gap → gap ≤ 1 / 4 → 1 < alpha → 12 ≤ c →
      1 / 2 ≤ ρ.re → ρ.re < 1 → 4 ≤ r →
      c * lamKnap1129 m ρ ≤ r →
      let g : ℝ → ℂ := fun t =>
        let w : ℂ := ((-1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
        kerKnap1129 (2 * alpha / (1 - ρ.re)) (alpha / (1 - ρ.re)) w ^ r *
          logDeriv (fKnap1129 χ₁ χ gap) (ρ + w)
      Integrable g ∧
        ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, g t‖ ≤ (1 / alpha) ^ r := by
  obtain ⟨K, hK, h⟩ := left_integral_error_bound
  refine ⟨K, hK, ?_⟩
  intro m _ hm χ₁ χ gap alpha c ρ r hg₁ hg₂ hα hc hρ₁ hρ₂ hr hlow g
  have hf : fKnap1129 χ₁ χ gap = fun z : ℂ =>
      χ.LFunction z * (χ * χ₁).LFunction (z + (gap : ℂ)) := rfl
  have hA : 2 * (alpha / (1 - ρ.re)) = 2 * alpha / (1 - ρ.re) := by ring
  have he : knapowskiLeftIntegrand χ₁ χ gap alpha ρ r = g := by
    funext t
    simp only [g, hf, knapowskiLeftIntegrand, kerKnap1129, hA]
  rw [← he]
  exact h m hm χ₁ χ gap alpha c ρ r hg₁ hg₂ hα hc hρ₁ hρ₂ hr hlow

end LeanLab.ExceptionalSet.UpJ200.KnapowskiLeftLogDeriv
