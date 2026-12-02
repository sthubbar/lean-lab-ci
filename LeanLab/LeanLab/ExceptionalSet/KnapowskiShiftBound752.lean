import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
import LeanLab.Linnik1951.Mellin473
import LeanLab.PNTPort.DirichletZF.LogDeriv
import LeanLab.PNTPort.LargeSieve.Multiplicative

/-!
Knapowski 1962, page 177, the shifted-line error in display 8.1.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate

private theorem norm_primitive_rootNumber {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hp, Real.sqrt_sq (norm_nonneg _)]
  have hq : ‖((q : ℂ)) ^ ((1 / 2 : ℂ))‖ = Real.sqrt q := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Real.sqrt_eq_rpow]
    norm_num
  have hI : ‖(Complex.I) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    split_ifs <;> simp
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hτ, hq, hI, div_one]
  exact div_self (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).ne'

private theorem norm_gammaReal_left_ratio (s : ℂ) (hs : s.re = -1 / 2) (a : ℕ)
    (ha : a = 0 ∨ a = 1) :
    ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ 1 + |s.im| := by
  let z := s + (a : ℂ)
  have hzre : z.re = -1 / 2 + (a : ℝ) := by simp [z, hs]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hzre
    rcases ha with rfl | rfl <;> norm_num at hzre
  have hΓ0 : Gammaℝ z ≠ 0 := by
    intro hzero
    obtain ⟨n, hz⟩ := Gammaℝ_eq_zero_iff.mp hzero
    have hre := congrArg Complex.re hz
    simp [hzre] at hre
    rcases ha with rfl | rfl <;> push_cast at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ (n : ℝ) by
        rcases n.eq_zero_or_pos with rfl | hn
        · norm_num at hre
        · exact_mod_cast hn]
  have hrel : 1 - s + (a : ℂ) = conj z + 2 := by
    apply Complex.ext
    · simp [z, hs]
      ring
    · simp [z]
  rw [hrel, Gammaℝ_add_two ((map_ne_zero _).2 hz0), norm_div, norm_div, norm_div, norm_mul,
    Gammaℝ_conj, norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hnorm : ‖z‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rcases ha with rfl | rfl <;> norm_num [z, hs]
  change ‖Gammaℝ z‖ * ‖conj z‖ / 2 / π / ‖Gammaℝ z‖ ≤ _
  rw [norm_conj, show ‖Gammaℝ z‖ * ‖z‖ / 2 / π / ‖Gammaℝ z‖ = ‖z‖ / (2 * π) by
    field_simp [norm_ne_zero_iff.mpr hΓ0, Real.pi_ne_zero]]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hnorm

private theorem quadratic_LFunction_fe {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hds : 0 < (1 - s).re) (hs : s ≠ 0 ∨ q ≠ 1)
    (a : ℕ) (hpar : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) :
    χ.LFunction s =
      (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber * χ.LFunction (1 - s) *
        (Gammaℝ (1 - s + a) / Gammaℝ (s + a)) := by
  have hInv : χ⁻¹ = χ := (eq_inv_of_mul_eq_one_left hχ).symm
  have hF (w : ℂ) : χ.gammaFactor w = Gammaℝ (w + a) := by
    rcases hpar with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simp [he.gammaFactor_def]
    · simp [ho.gammaFactor_def]
  have ha0 : 0 < (1 - s + (a : ℂ)).re := by
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hds (Nat.cast_nonneg _)
  have hdual : χ.completedLFunction (1 - s) = χ.LFunction (1 - s) * Gammaℝ (1 - s + a) := by
    have hd0 : 1 - s ≠ 0 := by intro hz; rw [hz, zero_re] at hds; exact (lt_irrefl 0) hds
    have h := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hd0)
    rw [hF, eq_div_iff (Gammaℝ_ne_zero_of_re_pos ha0)] at h
    exact h.symm
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hInv, hdual] at hfe
  rw [χ.LFunction_eq_completed_div_gammaFactor s hs, hF, hfe]
  simp only [div_eq_mul_inv]
  ring

private theorem primitive_quadratic_LFunction_left_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * Z * (1 + |s.im|) := by
  have hds : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
  have hq : ‖(q : ℂ) ^ (1 - s - 1 / 2)‖ = (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    simp [hs]
    norm_num
  have hdLine : 1 - s = (3 : ℂ) / 2 + I * (-(s.im) : ℝ) := by
    apply Complex.ext <;> norm_num [hs]
  have hd : ‖χ.LFunction (1 - s)‖ ≤ Z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hds]; norm_num), hdLine]
    exact norm_LSeries_le_Z (fun n => χ.norm_le_one _) (-s.im)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  rw [quadratic_LFunction_fe hp hχ s (by rw [hds]; norm_num) (.inl hs0) a hp',
    norm_mul, norm_mul, norm_mul, hq, norm_primitive_rootNumber hp, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (norm_gammaReal_left_ratio s hs a (hp'.imp And.right And.right))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Z_pos.le)

private theorem changeLevel_euler_bound {q m : ℕ} [NeZero q] [NeZero m]
    (hqm : q ∣ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : -1 / 2 ≤ s.re) :
    ‖∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ 2 * (m / q : ℕ) := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hdiv : ∏ p ∈ P, p ∣ m / q := by
    refine (Finset.prod_dvd_prod_of_subset _ _ id (show P ⊆ (m / q).primeFactors from ?_)).trans
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hm : q * (m / q) = m := Nat.mul_div_cancel' hqm
    rw [← hm] at hpm
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, ((hP p hp).1.dvd_mul.mp hpm).resolve_left
      (hP p hp).2, by
      intro hz
      rw [hz, mul_zero] at hm
      exact NeZero.ne m hm.symm⟩
  have hnorm (p : ℕ) (hp : p ∈ P) :
      ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hP p hp).1.pos, neg_re, Real.sqrt_eq_rpow]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))) 1
  have heuler : (∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) =
      ∏ p ∈ P, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    rw [show P = m.primeFactors.filter (fun p => ¬ p ∣ q) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p ∣ q
    · have hn : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
        exact not_not_intro h
      simp [h, MulChar.map_nonunit _ hn]
    · simp [h]
  have hfac (p : ℕ) (hp : p ∈ P) : 1 + Real.sqrt (p : ℝ) ≤ (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
    by_cases he : p = 2
    · subst p
      have : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by
        have := (hP p hp).1.two_le
        omega)
      have hr : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]⟩
      simp [he]
      linarith
  rw [heuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun p hp => (hnorm p hp).trans (hfac p hp)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ ≤ 2 * (m / q : ℕ) := by
      have hconst : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
        rw [← Finset.prod_filter]
        by_cases hmem : 2 ∈ P
        · have he : P.filter (fun p => p = 2) = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro rfl
              exact ⟨hmem, rfl⟩
          simp [he]
        · have he : P.filter (fun p => p = 2) = ∅ := Finset.filter_eq_empty_iff.mpr (by
            intro p hp h
            exact hmem (h ▸ hp))
          rw [he]
          norm_num
      have hp : (∏ p ∈ P, p) ≤ m / q := by
        apply Nat.le_of_dvd _ hdiv
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm)
          (Nat.pos_of_ne_zero (NeZero.ne q))
      gcongr
      rw [← Nat.cast_prod]
      exact_mod_cast hp


private theorem quadratic_primitiveCharacter_sq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1) :
    χ.primitiveCharacter * χ.primitiveCharacter = 1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_mul, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hχ]

private theorem quadratic_LFunction_left_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ 2 * (m : ℝ) * Z * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; norm_num at hs
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have he : (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hq
  have hψ := primitive_quadratic_LFunction_left_bound χ.primitiveCharacter_isPrimitive
    (quadratic_primitiveCharacter_sq χ hχ) s hs
  have hf := changeLevel_euler_bound hq ψ s (le_of_eq hs.symm)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hs1), norm_mul]
  calc
    _ ≤ ((q : ℝ) * Z * (1 + |s.im|)) * (2 * ↑(m / q)) :=
      mul_le_mul hψ hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z_pos.le) (by positivity))
    _ = _ := by
      rw [show (q : ℝ) * Z * (1 + |s.im|) * (2 * ↑(m / q)) =
        2 * ((q : ℝ) * ↑(m / q)) * Z * (1 + |s.im|) by ring, he]

private theorem zeta_left_bound (s : ℂ) (hs : s.re = -1 / 2) :
    ‖riemannZeta s‖ ≤ Z * (1 + |s.im|) := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have h := primitive_quadratic_LFunction_left_bound hp (one_mul _) s hs
  simpa using h

private theorem gammaReal_ratio_bounded_on_real (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  let f := fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)
  have hc : ContinuousOn (fun u => ‖f u‖) K := by
    intro u hu
    have hz : 0 < (1 - (u : ℂ) + (a : ℂ)).re := by
      have hu' : u ≤ 0 := hu.2
      simp
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hInv : Continuous (fun w : ℂ => (Gammaℝ w)⁻¹) :=
      differentiable_Gammaℝ_inv.continuous
    have hdu : ContinuousAt (fun u : ℝ => (Gammaℝ (1 - (u : ℂ) + a))⁻¹) u :=
      (hInv.comp (by fun_prop)).continuousAt
    have hn : ContinuousAt (fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a)) u := by
      have h := hdu.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
      change ContinuousAt (fun y : ℝ => ((Gammaℝ (1 - (y : ℂ) + a))⁻¹)⁻¹) u at h
      simpa only [inv_inv] using h
    have hd : Continuous (fun u : ℝ => (Gammaℝ ((u : ℂ) + a))⁻¹) :=
      hInv.comp (by fun_prop)
    exact (hn.mul hd.continuousAt).norm.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖f u₀‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem zeta_real_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖riemannZeta (u : ℂ)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  have hc : ContinuousOn (fun u : ℝ => ‖riemannZeta (u : ℂ)‖) K := by
    intro u hu
    have hneq : (u : ℂ) ≠ 1 := by
      exact_mod_cast (show u ≠ 1 from ne_of_lt ((show u ≤ 0 from hu.2).trans_lt zero_lt_one))
    exact (((differentiableAt_riemannZeta hneq).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖riemannZeta (u₀ : ℂ)‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem norm_LFunction_real_ge_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (u : ℝ) (hu : 1 ≤ u) :
    ‖χ.LFunction (u : ℂ)‖ ≤ u * (Real.log q + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hu0 : 0 < u := one_pos.trans_le hu
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
    unfold A
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ ≤ t := by simpa using Nat.floor_le ht
  let f : ℝ → ℂ := fun t => A χ t * (t : ℂ) ^ (-((u : ℂ) + 1))
  have hfn (t : ℝ) (ht : 1 < t) : ‖f t‖ ≤ ‖A χ t‖ * t ^ (-2 : ℝ) := by
    rw [show f t = A χ t * (t : ℂ) ^ (-((u : ℂ) + 1)) from rfl,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp only [neg_re, add_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
      (norm_nonneg _)
  have hfmeas : Measurable f := (measurable_A χ).mul (by fun_prop)
  have hshort (t : ℝ) (ht : t ∈ Ioc 1 (q : ℝ)) : ‖f t‖ ≤ t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have htiden : t * t ^ (-2 : ℝ) = t⁻¹ := by
      calc
        _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = t⁻¹ := by rw [← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]
    exact (hfn t ht.1).trans ((mul_le_mul_of_nonneg_right (hA t ht0.le) (by positivity)).trans_eq htiden)
  have htail (t : ℝ) (ht : t ∈ Ioi (q : ℝ)) : ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (hfn t (hq1.trans_lt ht)).trans (mul_le_mul_of_nonneg_right (norm_A_le hχ _) (by
      have ht0 : 0 ≤ t := hq0.le.trans ht.le
      positivity))
  have hshortI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 (q : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hq1] at ht
    exact (continuousAt_inv₀ (ne_of_gt (zero_lt_one.trans_le ht.1))).continuousWithinAt
  have htailI : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) (Ioi (q : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
  have hmS : ∀ᵐ t ∂volume.restrict (Ioc 1 (q : ℝ)), ‖f t‖ ≤ t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono hshort
  have hmT : ∀ᵐ t ∂volume.restrict (Ioi (q : ℝ)), ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono htail
  have hs1 : IntegrableOn f (Ioc 1 (q : ℝ)) := hshortI.mono' hfmeas.aestronglyMeasurable hmS
  have ht1 : IntegrableOn f (Ioi (q : ℝ)) := htailI.mono' hfmeas.aestronglyMeasurable hmT
  have hfirst : ‖∫ t in Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have h := norm_integral_le_of_norm_le hshortI hmS
    have he : (∫ t in Ioc 1 (q : ℝ), t⁻¹) = Real.log q := by
      rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq0, div_one]
    rwa [he] at h
  have hsecond : ‖∫ t in Ioi (q : ℝ), f t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le htailI hmT
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0] at h
    norm_num [Real.rpow_neg_one, hq0.ne'] at h
    exact h
  rw [LFunction_eq_integral hχ (by simpa using hu0), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0.le]
  change u * ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs1 ht1]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hu0.le


private theorem quadratic_LFunction_real_left_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ ≠ 1 → χ * χ = 1 → ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖χ.LFunction (u : ℂ)‖ ≤ C * m := by
  obtain ⟨B₀, hB₀, h₀⟩ := gammaReal_ratio_bounded_on_real 0
  obtain ⟨B₁, hB₁, h₁⟩ := gammaReal_ratio_bounded_on_real 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨2 * (25 / 4 * B), by positivity, ?_⟩
  intro m _ χ hχ hχ2 u hu₀ hu₁
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro hh
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, show χ.primitiveCharacter = 1 from hh, map_one]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hqne : q ≠ 1 := hψ ∘ DirichletCharacter.level_one' ψ
  have he : (q : ℝ) * (m / q : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hq
  have h2 := quadratic_primitiveCharacter_sq χ hχ2
  have him : (1 - (u : ℂ)).re = 1 - u := by simp
  have hlog : Real.log q + 1 ≤ 5 * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ))
    rw [Real.log_rpow hq0] at hlog'
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hdual : ‖ψ.LFunction (1 - (u : ℂ))‖ ≤ (25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
    refine (norm_LFunction_real_ge_one hψ (1 - u) (by linarith)).trans ?_
    have hlog0 : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hq1]
    calc
      _ ≤ (5 / 4) * (5 * (q : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by linarith) hlog hlog0 (by norm_num)
      _ = _ := by ring
  have hpow : ‖(q : ℂ) ^ (1 - (u : ℂ) - 1 / 2)‖ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (ψ.Even ∧ a = 0) ∨ (ψ.Odd ∧ a = 1) := by
    rcases ψ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  have hG : ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
    rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (h₀ u hu₀ hu₁).trans (le_max_left _ _)
    · exact (h₁ u hu₀ hu₁).trans (le_max_right _ _)
  have hP : ‖ψ.LFunction (u : ℂ)‖ ≤ (25 / 4 * B) * q := by
    rw [quadratic_LFunction_fe χ.primitiveCharacter_isPrimitive h2 (u : ℂ)
      (by rw [him]; linarith) (.inr hqne) a hp', norm_mul, norm_mul, norm_mul,
      norm_primitive_rootNumber χ.primitiveCharacter_isPrimitive, mul_one]
    calc
      _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * ((25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ)) * B := by
        gcongr
      _ = (25 / 4 * B) * q := by
        calc
          _ = (25 / 4 * B) * ((q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; norm_num
  have hE := changeLevel_euler_bound hq ψ (u : ℂ) (by simpa using (show -1 / 2 ≤ u by linarith))
  have hu1 : (u : ℂ) ≠ 1 := by exact_mod_cast (show u ≠ 1 by linarith)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hu1), norm_mul]
  calc
    _ ≤ (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) :=
      mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) =
        2 * (25 / 4 * B) * ((q : ℝ) * ↑(m / q)) by ring, he]

private theorem norm_gamma_shifted_negative (β t : ℝ) (hlo : 3 / 4 ≤ β) (hhi : β < 1) :
    ‖Gamma ((-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ))‖ ≤
      8 * Real.sqrt (2 * π) * (1 + |t|) * Real.exp (-(π * |t| / 2)) := by
  let z : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ)
  have hre : z.re = -1 / 2 - β := by norm_num [z]
  have him : z.im = t := by norm_num [z]
  have h1re : 0 < -(z.re) := by rw [hre]; linarith
  have h2re : 0 < -((z + 1).re) := by simp only [add_re, hre, one_re]; linarith
  have h1 : (5 / 4 : ℝ) ≤ ‖z‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h1re), hre]; linarith) (abs_re_le_norm z)
  have h2 : (1 / 4 : ℝ) ≤ ‖z + 1‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h2re), add_re, hre, one_re]; linarith) (abs_re_le_norm (z + 1))
  have h1n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2n : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let w := z + 1 + 1
  have hwre : w.re = 3 / 2 - β := by simp only [w, add_re, hre, one_re]; ring
  have hwim : w.im = t := by simp [w, him]
  have hb : ‖Gamma w‖ ≤ Real.sqrt (2 * π) * ‖w + 1‖ * Real.exp (-(π * |t| / 2)) := by
    have h := LeanLab.Linnik1951.gamma_absolute_decay442 w
      (by rw [hwre]; linarith) (by rw [hwre]; linarith)
    simpa only [hwim] using h
  have hwb : ‖w + 1‖ ≤ 2 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (w + 1)).trans ?_
    simp only [add_re, hwre, one_re, add_im, hwim, one_im, add_zero,
      abs_of_pos (by linarith : 0 < 3 / 2 - β + 1)]
    linarith [abs_nonneg t]
  have hΓeq : ‖Gamma w‖ = ‖z + 1‖ * ‖z‖ * ‖Gamma z‖ := by
    dsimp [w]
    rw [Gamma_add_one (z + 1) h2n, Gamma_add_one z h1n, norm_mul, norm_mul]
    ring
  have hmul : (1 / 4 : ℝ) ≤ ‖z + 1‖ * ‖z‖ := by
    have ht := mul_le_mul h2 h1 (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (z + 1))
    linarith
  have hΓ : (1 / 4 : ℝ) * ‖Gamma z‖ ≤ Real.sqrt (2 * π) * (2 * (1 + |t|)) *
      Real.exp (-(π * |t| / 2)) :=
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans
      (hΓeq ▸ hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwb (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  change ‖Gamma z‖ ≤ _
  linarith

/-- Bound the residue at beta minus one and the integral on the left line in display 8.1. -/
theorem leaf_d72_shifted_bound_1129_proved : type_of% @leaf_d72_shifted_bound_1129 := by
  have hgI := LeanLab.Linnik1951.exp_decay_cubic_integrable473 (Real.pi / 2) (by positivity)
  obtain ⟨CL, hCL, hL⟩ := quadratic_LFunction_real_left_bound
  obtain ⟨CZ, hCZ, hZ⟩ := zeta_real_bounded
  let g := fun t : ℝ => Real.exp (-((Real.pi / 2) * |t|)) * (1 + |t|) ^ 3
  let G := 8 * Real.sqrt (2 * Real.pi)
  let A := 2 * G * Z ^ 2
  let J := ∫ t : ℝ, g t
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity [Z_pos]
  have hJ0 : 0 ≤ J := integral_nonneg (fun t => by dsimp [g]; positivity)
  refine ⟨CZ * CL + A * J, 1, by positivity, ?_⟩
  intro m _ χ β hm hχ hχ2 hβ0 hβ1 X hX
  have hX1 : 1 ≤ X := hm.trans hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  let Y := X ^ (-3 / 2 : ℝ)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  let s := fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs (t : ℝ) : (s t).re = -1 / 2 := by norm_num [s]
  have hsIm (t : ℝ) : (s t).im = t := by norm_num [s]
  have hy (t : ℝ) : ‖(Y : ℂ) ^ ((β : ℂ) - s t)‖ ≤ X ^ (-15 / 8 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, sub_re, ofReal_re, hs]
    calc
      _ ≤ Y ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)
      _ = _ := by dsimp [Y]; rw [← Real.rpow_mul hX0.le]; norm_num
  have hgn (t : ℝ) : ‖Gamma (s t - (β : ℂ))‖ ≤
      G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    norm_gamma_shifted_negative β t hβ0 hβ1
  have hintegrand (t : ℝ) : ‖knapMellin1129 χ β Y (s t)‖ ≤
      (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t := by
    have hζ := zeta_left_bound (s t) (hs t)
    have hχL := quadratic_LFunction_left_bound χ hχ2 (s t) (hs t)
    rw [hsIm] at hζ hχL
    rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ X ^ (-15 / 8 : ℝ) * (G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) *
          (Z * (1 + |t|)) * (2 * (m : ℝ) * Z * (1 + |t|)) := by
        have hZpos := Z_pos
        gcongr <;> first | exact hy t | exact hgn t
      _ = _ := by
        dsimp [A, g]
        rw [show -(Real.pi * |t| / 2) = -((Real.pi / 2) * |t|) by ring]
        ring
  have hInt : ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := by
    have hi : Integrable (fun t : ℝ => (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t) :=
      hgI.const_mul _
    have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hintegrand)
    rwa [integral_const_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hPow : (m : ℝ) * X ^ (-15 / 8 : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ X * X ^ (-15 / 8 : ℝ) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (-7 / 8 : ℝ) := by
        calc
          _ = X ^ (1 : ℝ) * X ^ (-15 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hInt' : ‖1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      (A * J) * X ^ (-1 / 2 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hscale
      _ ≤ A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := hInt
      _ = (A * J) * ((m : ℝ) * X ^ (-15 / 8 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hβx : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)‖ ≤
      (CZ * CL) * X ^ (-1 / 2 : ℝ) := by
    rw [hβx, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hZr := hZ (β - 1) (by linarith) (by linarith)
    have hLr := hL m χ hχ hχ2 (β - 1) (by linarith) (by linarith)
    have hYm : Y * (m : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hX hY0.le).trans_eq ?_
      dsimp [Y]
      calc
        _ = X ^ (-3 / 2 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    calc
      _ ≤ Y * CZ * (CL * (m : ℝ)) := by gcongr
      _ = (CZ * CL) * (Y * (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYm (by positivity)
  change ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1) +
      1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hR hInt').trans_eq (by ring))

end LeanLab.ExceptionalSet.Task752
