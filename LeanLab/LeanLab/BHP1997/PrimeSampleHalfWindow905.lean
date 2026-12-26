/-
P0069 pages 11, 20 and 24. The lower half-window prime sample.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S208LowHeightPrime
import LeanLab.PNTPort.StrongPNT.Bridge
import LeanLab.BHP1997.SmoothTaper860
import LeanLab.BHP1997.PrimeSample905
import LeanLab.BHP1997.PrimeSampleEndpoint905
import LeanLab.BHP1997.PrimeSampleSpacing905

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Decomp132 Filter Decomp528a DecompC165d MeasureTheory
open scoped BigOperators

/-- P0069 pages 20 and 24. The strong prime number theorem approximates the
sharp half-window tapered prime sum by its density integral. -/
theorem half_window_tapered_prime_discrepancy :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → 2 ≤ Real.log x → ∀ t : ℝ,
      ‖(∑ k ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t) -
        ∫ y in (x / 2)..x, (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t) /
          (Real.log y : ℂ)‖ ≤
      C * (1 + |t|) * x ^ (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log x)) := by
  -- The theta estimate is the prime-power subtraction used in S208RootLogHeight.
  have thetaError :
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
        |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
    obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨min c (1 / 2), max K 0 + max B 0, lt_min hc (by norm_num), by positivity, ?_⟩
    intro x hx
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      norm_num at h
      exact h
    have hx2 : 2 ≤ x := h2e.trans hx
    have hx0 : 0 < x := zero_lt_two.trans_le hx2
    have hlog : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hroot : Real.sqrt (Real.log x) ≤ Real.log x :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
    have hpsi := hK x hx2
    have hsqrt : Real.sqrt x ≤ x * Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x)) := by
      calc
        _ = x * Real.exp (-(1 / 2) * Real.log x) := by
          rw [show -(1 / 2 : ℝ) * Real.log x = Real.log x * (-(1 / 2)) by ring,
            ← Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow, mul_comm x,
            ← Real.rpow_add_one hx0.ne']
          congr 1
          norm_num
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hx0.le
          have h₁ := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2))
            (Real.sqrt_nonneg (Real.log x))
          linarith
    let E := Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x))
    have hpsi' : |Chebyshev.psi x - x| ≤ max K 0 * x * E := by
      refine hpsi.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
      · apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (min_le_left c (1 / 2))
          (Real.sqrt_nonneg (Real.log x))
        linarith
    change |Chebyshev.theta x - x| ≤ (max K 0 + max B 0) * x * E
    rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) -
      (Chebyshev.psi x - Chebyshev.theta x) by ring]
    calc
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ max K 0 * x * E + max B 0 * (x * E) := by
        apply add_le_add hpsi'
        rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
        exact (hB x).trans (mul_le_mul (le_max_left _ _) hsqrt (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by ring
  obtain ⟨c, C, hc, hC, hθ⟩ := thetaError
  obtain ⟨K, hK, hk⟩ := taper_power_deriv_bound
  refine ⟨c / 2, C * (K + 16), by positivity, by positivity, ?_⟩
  intro x hx hL t
  let u := x / 2
  let E := Real.exp (-(c / 2) * Real.sqrt (Real.log x))
  let f (y : ℝ) := (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t)
  let l (y : ℝ) := (Real.log y : ℂ)
  let v (y : ℝ) := f y / l y
  let g (y : ℝ) := deriv f y / l y - f y / ((y : ℂ) * l y ^ 2)
  let M := x ^ (-(1 / 2) : ℝ)
  let N := x ^ (-(3 / 2) : ℝ)
  have hu : u ≤ x := by dsimp [u]; linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hM : 0 ≤ M := Real.rpow_nonneg hx.le _
  have hN : 0 ≤ N := Real.rpow_nonneg hx.le _
  have hsub (y : ℝ) (hy : y ∈ Set.Icc u x) : y ∈ Set.Icc (x / 2) (2 * x) :=
    ⟨hy.1, hy.2.trans (by linarith)⟩
  have hypos {y : ℝ} (hy : y ∈ Set.Icc u x) : 0 < y :=
    (half_pos hx).trans_le hy.1
  have hln {y : ℝ} (hy : y ∈ Set.Icc u x) : Real.log x - Real.log 2 ≤ Real.log y := by
    rw [← Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (half_pos hx) hy.1
  have hln₁ {y : ℝ} (hy : y ∈ Set.Icc u x) : 1 ≤ Real.log y := by
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [hln hy]
  have hln_ne {y : ℝ} (hy : y ∈ Set.Icc u x) : l y ≠ 0 := by
    have h : 0 < Real.log y := zero_lt_one.trans_le (hln₁ hy)
    change (Real.log y : ℂ) ≠ 0
    exact_mod_cast h.ne'
  have hlc : ContinuousOn l (Set.Icc u x) := by
    intro y hy
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (hypos hy).ne')).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc u x) :=
    fun y hy => ((hk x hx t).2 y (hsub y hy)).1.continuousAt.continuousWithinAt
  have hdfc : ContinuousOn (deriv f) (Set.Icc u x) :=
    (hk x hx t).1.mono (fun y hy => hsub y hy)
  have hgc : ContinuousOn g (Set.Icc u x) :=
    (hdfc.div hlc (fun _ hy => hln_ne hy)).sub
      (hfc.div (Complex.continuous_ofReal.continuousOn.mul (hlc.pow 2))
        (fun _ hy => mul_ne_zero (by exact_mod_cast (hypos hy).ne') (pow_ne_zero _ (hln_ne hy))))
  have hg (y : ℝ) (hy : y ∈ Set.Icc u x) : HasDerivAt v (g y) y := by
    have h₁ : HasDerivAt f (deriv f y) y := ((hk x hx t).2 y (hsub y hy)).1.hasDerivAt
    have h₂ : HasDerivAt l (y : ℂ)⁻¹ y := by
      simpa [l] using (Real.hasDerivAt_log (hypos hy).ne').ofReal_comp
    convert h₁.div h₂ (hln_ne hy) using 1
    dsimp [g]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast (hypos hy).ne'
    field_simp [hyne, hln_ne hy]
  have hf_bound (y : ℝ) (hy : y ∈ Set.Icc u x) : ‖f y‖ ≤ 4 * M := by
    have hpower : ‖(y : ℂ) ^ (-Thm4.half t)‖ ≤ 4 * M := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos hy)]
      rw [show (-Thm4.half t).re = -(1 / 2 : ℝ) by norm_num [Thm4.half]]
      calc
        _ ≤ (x / 2) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hx) hy.1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * M := by
          rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          simp [M, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show (1 / 2 : ℝ) ≤ 2 by norm_num)).trans_eq (by norm_num)) hM
    calc
      _ = taper x y * ‖(y : ℂ) ^ (-Thm4.half t)‖ := by
        simp [f, abs_of_nonneg (taper_bounds x y).1]
      _ ≤ 1 * (4 * M) := mul_le_mul (taper_bounds x y).2 hpower (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hl_norm (y : ℝ) (hy : y ∈ Set.Icc u x) : 1 ≤ ‖l y‖ := by
    simpa [l, abs_of_nonneg (zero_le_one.trans (hln₁ hy))] using hln₁ hy
  have hv_bound (y : ℝ) (hy : y ∈ Set.Icc u x) : ‖v y‖ ≤ 4 * M := by
    rw [show ‖v y‖ = ‖f y‖ / ‖l y‖ by simp [v]]
    exact (div_le_self (norm_nonneg _) (hl_norm y hy)).trans (hf_bound y hy)
  have hxd : x * N = M := by
    dsimp [M, N]
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    norm_num
  have hg_bound (y : ℝ) (hy : y ∈ Set.Icc u x) : ‖g y‖ ≤ (K + 8) * (1 + |t|) * N := by
    have hd := ((hk x hx t).2 y (hsub y hy)).2
    have hden : 0 < y * ‖l y‖ ^ 2 := mul_pos (hypos hy) (sq_pos_of_pos (zero_lt_one.trans_le (hl_norm y hy)))
    have hden₁ : x / 2 ≤ y * ‖l y‖ ^ 2 := by
      refine hy.1.trans ?_
      have hsq : 1 ≤ ‖l y‖ ^ 2 := one_le_pow₀ (hl_norm y hy)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (hypos hy).le
    have hsecond : ‖f y‖ / (y * ‖l y‖ ^ 2) ≤ 8 * N := by
      apply (div_le_iff₀ hden).mpr
      calc
        _ ≤ 4 * M := hf_bound y hy
        _ = 8 * N * (x / 2) := by rw [← hxd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden₁ (by positivity)
    calc
      _ ≤ ‖deriv f y / l y‖ + ‖f y / ((y : ℂ) * l y ^ 2)‖ := norm_sub_le _ _
      _ ≤ K * (1 + |t|) * N + 8 * N := by
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hypos hy).le]
        exact add_le_add ((div_le_self (norm_nonneg _) (hl_norm y hy)).trans hd) hsecond
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg t) hN]
  have hθ' (y : ℝ) (hy : y ∈ Set.Icc u x) : |Chebyshev.theta y - y| ≤ C * x * E := by
    have hly := hln₁ hy
    have hey : Real.exp 1 ≤ y := (Real.exp_le_exp.mpr hly).trans_eq (Real.exp_log (hypos hy))
    have hroot : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log y) := by
      rw [← show Real.sqrt (4 : ℝ) = 2 by norm_num,
        ← Real.sqrt_div (by linarith : 0 ≤ Real.log x) 4]
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      apply Real.sqrt_le_sqrt
      linarith [hln hy]
    have herror : Real.exp (-c * Real.sqrt (Real.log y)) ≤ E := by
      dsimp [E]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hroot hc.le])
    exact (hθ y hey).trans (mul_le_mul (mul_le_mul_of_nonneg_left hy.2 hC) herror
      (Real.exp_pos _).le (by positivity))
  have hab := s208_weighted_prime_discrepancy (show 0 ≤ u by dsimp [u]; positivity) hu
    hg hgc hθ' hg_bound
  have hs :
      (∑ k ∈ (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime, v k * (Real.log k : ℂ)) =
        ∑ k ∈ (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkprime := (Finset.mem_filter.mp hk).2
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hkprime.one_lt)
    have hlogk_ne : (Real.log k : ℂ) ≠ 0 := by exact_mod_cast hlogk.ne'
    change ((taper x k : ℂ) * (k : ℂ) ^ (-Thm4.half t) / (Real.log k : ℂ)) *
      (Real.log k : ℂ) = _
    rw [div_mul_cancel₀ _ hlogk_ne, Complex.cpow_neg, div_eq_mul_inv]
  rw [← hs]
  change ‖(∑ k ∈ (Finset.Ioc ⌊u⌋₊ ⌊x⌋₊).filter Nat.Prime, v k * (Real.log k : ℂ)) -
    ∫ y in u..x, v y‖ ≤ _
  refine hab.trans ?_
  have hsum :
      ‖v u‖ + ‖v x‖ + (x - u) * ((K + 8) * (1 + |t|) * N) ≤
        (K + 16) * (1 + |t|) * M := by
    have hmul : (x - u) * ((K + 8) * (1 + |t|) * N) ≤ (K + 8) * (1 + |t|) * M := by
      calc
        _ ≤ x * ((K + 8) * (1 + |t|) * N) :=
          mul_le_mul_of_nonneg_right (by dsimp [u]; linarith) (by positivity)
        _ = _ := by rw [← hxd]; ring
    nlinarith [hv_bound u ⟨le_rfl, hu⟩, hv_bound x ⟨hu, le_rfl⟩, mul_nonneg (abs_nonneg t) hM]
  calc
    _ ≤ (C * x * E) * ((K + 16) * (1 + |t|) * M) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (K + 16) * (1 + |t|) * (x * M) * E := by ring
    _ = _ := by
      rw [show x * M = x ^ (1 / 2 : ℝ) by
        dsimp [M]
        rw [mul_comm, ← Real.rpow_add_one hx.ne']
        norm_num]


/-- P0069 pages 11, 20 and 24. The lower half-window prime sum has a nonzero
sharp endpoint contribution over the first dyadic band. Thus the lab
half-window estimate fails for logarithmic power two at modulus one for both signs. -/
theorem sharp_lower_half_prime_sample_saving_false :
    ∀ C X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 ≤ Real.log x ∧ ∃ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ)) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) ∧
      ∀ σ ∈ ({-1, 1} : Finset ℝ),
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) <
        ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (σ * t)‖ := by
  let P (x t : ℝ) := ∑ k ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊).filter Nat.Prime,
    (taper x k : ℂ) / (k : ℂ) ^ Thm4.half t
  let I (x t : ℝ) := ∫ y in (x / 2)..x,
    (taper x y : ℂ) * (y : ℂ) ^ (-Thm4.half t) / (Real.log y : ℂ)
  obtain ⟨H, _, hH⟩ := half_window_density_integral_lower_bound (taper 1)
    ((taper_contDiff 1).of_le (by simp)) (taper_zero zero_lt_one (Or.inl le_rfl))
    (taper_one zero_lt_one (by norm_num) (by norm_num))
  obtain ⟨c, K, hc, hK, hP⟩ := half_window_tapered_prime_discrepancy
  have hR := Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp Real.tendsto_log_atTop)
  have hpoint : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t →
      t ≤ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
      x ^ (1 / 2 : ℝ) / (4 * Real.log x * t) ≤ ‖P x t‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
      hR.eventually_ge_atTop (max 1 H), root_log_error_below_sample_endpoint hc hK]
      with x hx₁ hL hheight hE
    intro t htlo hthi
    have hx : 0 < x := zero_lt_one.trans_le hx₁
    have hR₁ : 1 ≤ t := ((le_max_left _ _).trans hheight).trans htlo
    have ht : 0 < t := zero_lt_one.trans_le hR₁
    have hHt : H ≤ |t| := by rw [abs_of_pos ht]; exact ((le_max_right _ _).trans hheight).trans htlo
    have hlow : x ^ (1 / 2 : ℝ) / (2 * Real.log x * t) ≤ ‖I x t‖ := by
      have h := hH x t hx hL ht.ne' hHt
      rw [abs_of_pos ht] at h
      simpa only [I, taper, div_one, Thm4.half] using h
    have herr := hP x hx hL t
    rw [abs_of_pos ht] at herr
    have hbudget : ‖P x t - I x t‖ ≤ x ^ (1 / 2 : ℝ) / (4 * Real.log x * t) := by
      calc
        _ ≤ K * (1 + t) * x ^ (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log x)) := herr
        _ = x ^ (1 / 2 : ℝ) * (K * (1 + t) * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * (1 / (4 * Real.log x * t)) :=
          mul_le_mul_of_nonneg_left (hE t hR₁ hthi) (Real.rpow_nonneg hx.le _)
        _ = _ := by ring
    have htri : ‖I x t‖ ≤ ‖P x t‖ + ‖P x t - I x t‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (P x t) (P x t - I x t)
    have heq : x ^ (1 / 2 : ℝ) / (2 * Real.log x * t) =
        2 * (x ^ (1 / 2 : ℝ) / (4 * Real.log x * t)) := by ring
    rw [heq] at hlow
    linarith
  intro C X
  obtain ⟨x, hx, S, hS, hsep, hbound⟩ :=
    sample_log_squared_saving_obstruction (fun x t => ‖P x t‖) (D := 4) (by norm_num)
      hpoint C (max X (Real.exp 1))
  refine ⟨x, (le_max_left _ _).trans hx, ?_, S, hS, hsep, ?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hx)
  · intro σ hσ
    have hsign : σ = -1 ∨ σ = 1 := by simpa using hσ
    convert hbound using 1
    apply Finset.sum_congr rfl
    intro t _
    have hpositive :
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (σ * t)‖ =
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (tapered (fun _ k => primeWeight k) x k : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t‖ := by
      rcases hsign with rfl | rfl
      · rw [neg_one_mul]
        simpa only [star_one] using norm_dirichlet_sum_neg_eq_star
          (tapered (fun _ k => primeWeight k) x) (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊)
          (1 : DirichletCharacter ℂ 1) t
      · rw [one_mul]
    rw [hpositive]
    congr 1
    dsimp only [P]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · have hunit : IsUnit (k : ZMod 1) :=
        (ZMod.isUnit_iff_coprime k 1).mpr (Nat.coprime_one_right k)
      simp [tapered, primeWeight, hp, MulChar.one_apply hunit]
    · simp [tapered, primeWeight, hp]

end LeanLab.BHP1997.LowerSupply795.Recut888
