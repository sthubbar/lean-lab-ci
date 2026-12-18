/-
P0069 pages 24, 26 and 27. Second-order error for the
critical-line weight and the Section 4 block.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Section4Quadrature860
import LeanLab.BHP1997.Section4SmallOuter860
namespace LeanLab.BHP1997.LowerSupply795
open Classical Complex MeasureTheory Filter Decomp528a Decomp312c DecompC165b
open scoped Interval Topology

/-- The smooth critical-line weight has a globally bounded second
derivative. The bound scales with the square of one plus the height
over the scale to the power five halves. P0069 page 24, display 4.1. -/
theorem taper_power_second_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ t : ℝ,
      let f (u : ℝ) := (Decomp528a.taper x u : ℂ) * (u : ℂ) ^ (-Thm4.half t)
      ContDiff ℝ 2 f ∧ ∀ u : ℝ, ‖iteratedDeriv 2 f u‖ ≤
        C * (1 + |t|) ^ 2 * x ^ (-(5 / 2) : ℝ) := by
  let τ (u : ℝ) := (taper 1 u : ℂ)
  have hτ : ContDiff ℝ 2 τ :=
    Complex.ofRealCLM.contDiff.comp ((taper_contDiff 1).of_le (by simp))
  have hI : IsCompact (Set.Icc (1 / 2 : ℝ) 2) := isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hI.exists_bound_of_continuousOn
    (hτ.continuous_iteratedDeriv 1 (by simp)).continuousOn
  obtain ⟨B₂, hB₂⟩ := hI.exists_bound_of_continuousOn
    (hτ.continuous_iteratedDeriv 2 (by simp)).continuousOn
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 1 (by norm_num))
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 1 (by norm_num))
  let C := 16 * (1 + B₁ + B₂)
  refine ⟨C, by dsimp [C]; positivity, fun x hx t => ?_⟩
  let w := -Thm4.half t
  let g (u : ℝ) := (u : ℂ) ^ w
  let F (u : ℝ) := τ u * g u
  have hwre : w.re = -(1 / 2 : ℝ) := by norm_num [w, Thm4.half]
  have hw0 : w ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [hwre] at h
  have hw1 : w - 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [hwre] at h
  have hg (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ 2 g u := by
    have hlog : ContDiffAt ℝ 2 (fun y : ℝ => (Real.log y : ℂ)) u :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp u (Real.contDiffAt_log.mpr hu.ne')
    have hE : ContDiffAt ℝ 2 (fun y : ℝ => Complex.exp ((Real.log y : ℂ) * w)) u :=
      Complex.contDiff_exp.contDiffAt.comp u (hlog.mul contDiffAt_const)
    apply hE.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hu] with y hy
    simp [g, cpow_def_of_ne_zero (show (y : ℂ) ≠ 0 by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]
  have hzero (u : ℝ) (hu : u < 1 / 2 ∨ 2 < u) : F =ᶠ[𝓝 u] fun _ => 0 := by
    rcases hu with hu | hu
    · filter_upwards [eventually_lt_nhds hu] with y hy
      simp [F, τ, Decomp528a.taper_zero zero_lt_one (Or.inl hy.le)]
    · filter_upwards [eventually_gt_nhds hu] with y hy
      simp [F, τ, Decomp528a.taper_zero zero_lt_one (Or.inr (by simpa using hy.le))]
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : 0 < u
    · exact hτ.contDiffAt.mul (hg u hu)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero u (Or.inl (by linarith)))
  let T := 1 + |t|
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hTw : ‖w‖ ≤ T := by
    have h := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
    norm_num [norm_mul] at h
    dsimp [w, Thm4.half, T]
    rw [norm_neg]
    linarith
  have hTw1 : ‖w - 1‖ ≤ 2 * T := by
    have h := norm_sub_le w (1 : ℂ)
    norm_num at h
    linarith
  have hF2 (u : ℝ) : ‖iteratedDeriv 2 F u‖ ≤ C * T ^ 2 := by
    by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) 2
    · have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      have hg1 : iteratedDeriv 1 g u = w * (u : ℂ) ^ (w - 1) := by
        rw [iteratedDeriv_one]
        exact Complex.deriv_ofReal_cpow_const hu0.ne' hw0
      have hg2 : iteratedDeriv 2 g u = w * ((w - 1) * (u : ℂ) ^ (w - 2)) := by
        have he : deriv g =ᶠ[𝓝 u] fun y => w * (y : ℂ) ^ (w - 1) := by
          filter_upwards [eventually_gt_nhds hu0] with y hy
          exact Complex.deriv_ofReal_cpow_const hy.ne' hw0
        rw [show iteratedDeriv 2 g = deriv (deriv g) by
          rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one] ]
        refine he.deriv_eq.trans ?_
        have hd := (hasDerivAt_ofReal_cpow_const hu0.ne' hw1).const_mul w
        simpa only [sub_sub, one_add_one_eq_two] using hd.deriv
      have hpower (v : ℂ) (hv : -3 ≤ v.re) (hv' : v.re ≤ 0) : ‖(u : ℂ) ^ v‖ ≤ 8 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        calc
          _ ≤ (1 / 2 : ℝ) ^ v.re := Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 hv'
          _ ≤ (1 / 2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
            (by norm_num) (by norm_num) hv
          _ = _ := by norm_num [Real.rpow_neg, Real.rpow_natCast]
      have hg0b : ‖g u‖ ≤ 8 := hpower w (by linarith) (by linarith)
      have hg1b : ‖iteratedDeriv 1 g u‖ ≤ T * 8 := by
        rw [hg1, norm_mul]
        exact mul_le_mul hTw (hpower _ (by norm_num [Complex.sub_re, hwre]) (by norm_num [Complex.sub_re, hwre]))
          (norm_nonneg _) (by linarith)
      have hg2b : ‖iteratedDeriv 2 g u‖ ≤ T * (2 * T * 8) := by
        rw [hg2, norm_mul, norm_mul]
        have hpow := hpower (w - 2) (by norm_num [Complex.sub_re, hwre]) (by norm_num [Complex.sub_re, hwre])
        gcongr
      have hτb : ‖τ u‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Decomp528a.taper_bounds 1 u).1]
        exact (Decomp528a.taper_bounds 1 u).2
      have hprod := iteratedDeriv_fun_mul (n := 2) (hτ.of_le (by simp)).contDiffAt (hg u hu0)
      change iteratedDeriv 2 F u = _ at hprod
      norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.reduceSub,
        Nat.cast_ofNat, Nat.cast_one, zero_add, one_mul, iteratedDeriv_zero] at hprod
      rw [hprod]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul]
      have hT2 : T ≤ T ^ 2 := by nlinarith
      calc
        _ ≤ 1 * (T * (2 * T * 8)) + 2 * B₁ * (T * 8) + B₂ * 8 := by
          norm_num only [Complex.norm_ofNat]
          gcongr
          · exact hB₁ u hu
          · exact hB₂ u hu
        _ ≤ C * T ^ 2 := by
          dsimp only [C]
          nlinarith [mul_le_mul_of_nonneg_left hT2 hB₁0,
            mul_le_mul_of_nonneg_left (show 1 ≤ T ^ 2 by nlinarith) hB₂0]
    · have hnear := hzero u (by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        exact hu)
      rw [hnear.iteratedDeriv_eq]
      simp
      dsimp [C]
      positivity
  have heq : (fun u : ℝ => (Decomp528a.taper x u : ℂ) * (u : ℂ) ^ w) =
      fun u : ℝ => (x : ℂ) ^ w * F (x⁻¹ * u) := by
    funext u
    have hτeq : Decomp528a.taper x u = Decomp528a.taper 1 (x⁻¹ * u) := by
      simp [Decomp528a.taper, div_eq_mul_inv, mul_comm]
    rw [hτeq]
    dsimp only [F, τ, g]
    by_cases hu : 0 ≤ u
    · have hs : x * (x⁻¹ * u) = u := by rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
      have hp : (u : ℂ) ^ w = (x : ℂ) ^ w * ((x⁻¹ * u : ℝ) : ℂ) ^ w := calc
        _ = ((x * (x⁻¹ * u) : ℝ) : ℂ) ^ w :=
          congrArg (fun y : ℝ => (y : ℂ) ^ w) hs.symm
        _ = _ := by
          rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (mul_nonneg (by positivity) hu)]
      rw [hp]
      ring
    · have hcut : x⁻¹ * u ≤ 1 / 2 := by
        have : x⁻¹ * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hu)
        linarith
      simp [Decomp528a.taper_zero zero_lt_one (Or.inl hcut)]
  change ContDiff ℝ 2 (fun u : ℝ => (Decomp528a.taper x u : ℂ) * (u : ℂ) ^ w) ∧ _
  rw [heq]
  refine ⟨contDiff_const.mul (hF.comp (contDiff_const.mul contDiff_id)), ?_⟩
  intro u
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_smul hF,
    norm_mul, norm_smul, Real.norm_of_nonneg (by positivity),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hwre]
  calc
    _ ≤ x ^ (-(1 / 2) : ℝ) * ((x⁻¹) ^ 2 * (C * T ^ 2)) := by gcongr; apply hF2
    _ = _ := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      have hmul : x ^ (-(1 / 2) : ℝ) * x ^ ((-1 : ℝ) * (2 : ℕ)) = x ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_add hx]
        congr 1
        norm_num
      calc
        _ = C * T ^ 2 * (x ^ (-(1 / 2) : ℝ) * x ^ ((-1 : ℝ) * (2 : ℕ))) := by ring
        _ = _ := by rw [hmul]


/-- Second-order sampling of a tapered character on multiples of s
has a Mellin main term and a smaller power error when the residue
class spacing fits inside the taper scale. P0069 pages 24 and 27. -/
private theorem norm_tapered_divisor_supported_polynomial_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ q s : ℕ, 0 < q → 0 < s →
      ((s * q : ℕ) : ℝ) ≤ x / 2 → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (taper x k : ℂ) * (if s ∣ k then χ (k : ZMod q) else 0) /
            (k : ℂ) ^ Thm4.half t‖ ≤
          x ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ *
            (s : ℝ)⁻¹ + C * s * (q : ℝ) ^ 2 * (1 + |t|) ^ 2 * x ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, h⟩ := taper_power_second_deriv_bound
  refine ⟨C / 2, by positivity, fun x hx q s hq hs hstep χ t => ?_⟩
  let f (u : ℝ) := (taper x u : ℂ) * (u : ℂ) ^ (-Thm4.half t)
  let μ := (∑ r ∈ Finset.range q, χ ((s * r : ℕ) : ZMod q)) / ((s * q : ℕ) : ℂ)
  let S := ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, f k * (if s ∣ k then χ (k : ZMod q) else 0)
  let I := ∫ u in (x / 2)..(2 * x), f u
  obtain ⟨hf, hbound⟩ := h x hx t
  have hsupp (u : ℝ) (hu : u ≤ x / 2 ∨ 2 * x ≤ u) : f u = 0 := by
    simp [f, taper_zero hx hu]
  have herror := norm_divisor_supported_sum_sub_integral hx f hf hsupp hbound hq hs hstep χ
  change ‖S - I * μ‖ ≤ (C * (1 + |t|) ^ 2 * x ^ (-(5 / 2) : ℝ)) * x * s * (q : ℝ) ^ 2 / 2 at herror
  have hsum : ‖∑ r ∈ Finset.range q, χ ((s * r : ℕ) : ZMod q)‖ ≤ q := calc
    _ ≤ ∑ r ∈ Finset.range q, ‖χ ((s * r : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range q, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => DirichletCharacter.norm_le_one χ _
    _ = _ := by simp
  have hμ : ‖μ‖ ≤ (s : ℝ)⁻¹ := by
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul]
    calc
      _ ≤ (q : ℝ) / ((s : ℝ) * q) := div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
        field_simp
  have hxpow : x ^ (-(5 / 2) : ℝ) * x = x ^ (-(3 / 2) : ℝ) := calc
    _ = x ^ (-(5 / 2) : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hI := norm_taper_power_integral hx t
  have hmain : ‖S‖ ≤
      x ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ *
        (s : ℝ)⁻¹ + (C / 2) * s * (q : ℝ) ^ 2 * (1 + |t|) ^ 2 * x ^ (-(3 / 2) : ℝ) := by
    calc
      _ = ‖I * μ + (S - I * μ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖I * μ‖ + ‖S - I * μ‖ := norm_add_le _ _
      _ ≤ ‖I‖ * (s : ℝ)⁻¹ + (C * (1 + |t|) ^ 2 * x ^ (-(5 / 2) : ℝ)) *
          x * s * (q : ℝ) ^ 2 / 2 := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hμ (norm_nonneg _)) herror
      _ = _ := by
        change ‖I‖ = _ at hI
        rw [hI, show (C * (1 + |t|) ^ 2 * x ^ (-(5 / 2) : ℝ)) * x * s * (q : ℝ) ^ 2 / 2 =
          C / 2 * s * (q : ℝ) ^ 2 * (1 + |t|) ^ 2 * (x ^ (-(5 / 2) : ℝ) * x) by ring, hxpow]
  simpa only [S, f, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, mul_right_comm] using hmain

/-- The second-order sampling bound integrates over either Section 4
height range. Its error decays as the scale to the power minus
0.15 minus twice epsilon. P0069 page 24, display 4.1. -/
theorem tapered_divisor_supported_second_order_height_integral {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) :
    ∃ K C X : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q s : ℕ, 0 < q → 0 < s →
      ((s * q : ℕ) : ℝ) ≤ x / 2 → ∀ χ : DirichletCharacter ℂ q,
        ∀ σ ∈ ({-1, 1} : Finset ℝ),
          (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
            ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              (taper x k : ℂ) * (if s ∣ k then χ (k : ZMod q) else 0) / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
            K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
              C * s * (q : ℝ) ^ 2 * x ^ (-0.15 - 2 * ε) := by
  obtain ⟨C, hC, hpoly⟩ := norm_tapered_divisor_supported_polynomial_le
  obtain ⟨K, hK, hkernel⟩ := Decomp528d.taper_mellin_rapid_decay (1 / 2) 2
  have hθ : 0 < (0.45 : ℝ) - 2 * ε / 3 := by linarith
  have hLoGo : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have hExp := hLoGo.eventually
    ((isLittleO_rpow_exp_atTop (3 * A)).bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨K, 4 * C, ?_⟩
  suffices ∀ᶠ x : ℝ in atTop, ∀ q s : ℕ, 0 < q → 0 < s →
      ((s * q : ℕ) : ℝ) ≤ x / 2 → ∀ χ : DirichletCharacter ℂ q,
      ∀ σ ∈ ({-1, 1} : Finset ℝ),
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (taper x k : ℂ) * (if s ∣ k then χ (k : ZMod q) else 0) / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
          K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
            (4 * C) * s * (q : ℝ) ^ 2 * x ^ (-0.15 - 2 * ε) by
    obtain ⟨X, hX⟩ := eventually_atTop.mp this
    exact ⟨X, hK, by positivity, hX⟩
  filter_upwards [hExp, Decomp312aSupplyAdd.eventually_lower_le_upper hθ,
    eventually_ge_atTop (Real.exp 1)] with x hExp horder hx
  intro q s hq hs hstep χ σ hσ
  let L := Real.log x
  let lo := Real.exp (L ^ (1 / 3 : ℝ))
  let hi := x ^ ((0.45 : ℝ) - 2 * ε / 3)
  let f (t : ℝ) :=
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (taper x k : ℂ) * (if s ∣ k then χ (k : ZMod q) else 0) / (k : ℂ) ^ Thm4.half (σ * t)‖
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlo : 1 ≤ lo := Real.one_le_exp (by positivity)
  have hlo0 : 0 < lo := zero_lt_one.trans_le hlo
  have hhi : 1 ≤ hi := hlo.trans horder
  have hhi0 : 0 < hi := zero_lt_one.trans_le hhi
  have hσabs : |σ| = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl <;> norm_num
  have hLex : L ^ A ≤ lo := by
    have hpow : (L ^ (1 / 3 : ℝ)) ^ (3 * A) = L ^ A := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      ring
    change ‖(L ^ (1 / 3 : ℝ)) ^ (3 * A)‖ ≤ 1 * ‖lo‖ at hExp
    rw [hpow, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg hlo0.le, one_mul] at hExp
    exact hExp
  have hlo_inv : lo⁻¹ ≤ L ^ (-A) := by
    rw [Real.rpow_neg hL0.le]
    exact (inv_le_inv₀ hlo0 (Real.rpow_pos_of_pos hL0 _)).mpr hLex
  have hrate : hi ^ 3 * x ^ (-(3 / 2) : ℝ) = x ^ (-0.15 - 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hpoint : ∀ t ∈ Set.Icc lo hi,
      f t ≤ (K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ)) * t ^ (-2 : ℝ) +
        C * s * (q : ℝ) ^ 2 * (2 * hi) ^ 2 * x ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hlo0.trans_le ht.1
    have hpoly' : f t ≤
        x ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ))
          (1 - Thm4.half (σ * t))‖ * (s : ℝ)⁻¹ +
        C * s * (q : ℝ) ^ 2 * (1 + |σ * t|) ^ 2 * x ^ (-(3 / 2) : ℝ) :=
      hpoly x hx0 q s hq hs hstep χ (σ * t)
    have hphase : (1 - Thm4.half (σ * t)) =
        ((1 / 2 : ℝ) : ℂ) + ((-(σ * t) : ℝ) : ℂ) * Complex.I := by
      unfold Thm4.half
      push_cast
      ring
    have hm : ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half (σ * t))‖ ≤
        K * t ^ (-2 : ℝ) := by
      have hk := hkernel (-(σ * t))
      rw [abs_neg, abs_mul, hσabs, one_mul, abs_of_pos ht0] at hk
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, hphase]
      exact (le_div_iff₀ (sq_pos_of_pos ht0)).mpr (by simpa only [mul_comm] using hk)
    rw [abs_mul, hσabs, one_mul, abs_of_pos ht0] at hpoly'
    refine hpoly'.trans ?_
    calc
      _ ≤ x ^ (1 / 2 : ℝ) * (K * t ^ (-2 : ℝ)) * (s : ℝ)⁻¹ +
          C * s * (q : ℝ) ^ 2 * (2 * hi) ^ 2 * x ^ (-(3 / 2) : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
          (by
            gcongr
            linarith [ht.2])
      _ = _ := by ring
  have hcont : Continuous f := by
    apply Continuous.norm
    apply continuous_finsetSum
    intro k hk
    have hkpos := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    apply Continuous.div continuous_const
    · apply Continuous.const_cpow
      · unfold Thm4.half
        fun_prop
      · exact Or.inl hk0
    · intro t
      rw [Complex.cpow_def_of_ne_zero hk0]
      exact Complex.exp_ne_zero _
  have hinvInt : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℝ)) volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    refine continuousOn_id.rpow_const ?_
    intro t ht
    exact Or.inl ((hlo0.trans_le ht.1).ne')
  have hint := intervalIntegral.integral_mono_on horder (hcont.intervalIntegrable _ _)
    ((hinvInt.const_mul (K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ))).add intervalIntegrable_const) hpoint
  have hexact : ∫ t in lo..hi, t ^ (-2 : ℝ) = lo⁻¹ - hi⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
    · norm_num [Real.rpow_neg_one]; ring
    · rw [Set.uIcc_of_le horder]
      exact fun h0 => (not_le_of_gt hlo0) h0.1
  rw [intervalIntegral.integral_add (hinvInt.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hexact] at hint
  change (∫ t in lo..hi, f t) ≤
    K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-A) + (4 * C) * s * (q : ℝ) ^ 2 * x ^ (-0.15 - 2 * ε)
  refine hint.trans ?_
  calc
    _ ≤ K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * lo⁻¹ +
        hi * (C * s * (q : ℝ) ^ 2 * (2 * hi) ^ 2 * x ^ (-(3 / 2) : ℝ)) := by
      gcongr <;> linarith [inv_nonneg.mpr hhi0.le]
    _ = K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * lo⁻¹ +
        (4 * C) * s * (q : ℝ) ^ 2 * (hi ^ 3 * x ^ (-(3 / 2) : ℝ)) := by ring
    _ ≤ _ := by rw [hrate]; gcongr


/-- The second-order error gives the Section 4 height estimate when
the nonnegative outer exponents sum to less than thirteen fortieths
plus eleven twelfths of epsilon. P0069 pages 24, 26 and 27. -/
theorem section4Block_second_order_meanValue41 {ε m n : ℝ}
    (hε : 0 < ε) (hεu : ε < 1 / 10) (hm : 0 ≤ m) (hn : 0 ≤ n) (hsize : m + n < 13 / 40 + 11 * ε / 12)
    (B : ℝ) (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    MeanValue41 ε (section4Block ε m n a b) := by
  intro A _
  let R : ℕ := 2 ^ ⌈B⌉₊
  let A' := A + (2 * (R : ℝ) + 1)
  let E := (-3 / 20 : ℝ) + 2 * (m + n) - 11 * ε / 6
  let F := (3 : ℝ) ^ (R * 2)
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_divisor_supported_second_order_height_integral hε hεu A'
  have hθ : (0 : ℝ) < 0.45 - 2 * ε / 3 := by linarith
  have hδ : 0 < (1 / 2 : ℝ) - E := by dsimp only [E]; linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (3 * A + 2 * (R : ℝ)) hδ).bound
    (by norm_num : (0 : ℝ) < 1)
  let e := m + n + ε / 12
  have he : 0 < 1 - e := by dsimp [e]; linarith
  have hSpacing := (isLittleO_log_rpow_rpow_atTop A he).bound (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨F * (8 * K + 16 * C), eventually_atTop.mp ?_⟩
  filter_upwards [hLog, hSpacing, eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1),
    Decomp312aSupplyAdd.eventually_lower_le_upper hθ] with x hLog hSpacing hxX hx horder
  intro q hq hqlog χ σ hσ
  let lo := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let hi := x ^ (0.45 - 2 * ε / 3)
  let L := Real.log x
  let H := (3 * L) ^ R
  let G := x ^ (ε / 12)
  let M := x ^ m
  let N := x ^ n
  let Z := Real.exp (L ^ (9 / 10 : ℝ))
  let D := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ G)
  let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let s (p : ℕ × ℕ × ℕ) := p.1 * p.2.1 * p.2.2
  let w (p : ℕ × ℕ × ℕ) := |a x p.1| * |b x p.2.1|
  let c (p : ℕ × ℕ × ℕ) (k : ℕ) : ℂ := if s p ∣ k then χ (k : ZMod q) else 0
  let g (p : ℕ × ℕ × ℕ) (t : ℝ) :=
    ‖∑ k ∈ S, (taper x k : ℂ) * c p k / (k : ℂ) ^ Thm4.half (σ * t)‖
  let f (t : ℝ) :=
    ‖∑ k ∈ S, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
      (k : ℂ) ^ Thm4.half (σ * t)‖
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx2 : 2 ≤ x := (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hG : 1 ≤ G := Real.one_le_rpow hx1 (by positivity)
  have hGx : G ≤ x := by
    simpa only [G, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show ε / 12 ≤ 1 by linarith)
  have hM : 1 ≤ M := Real.one_le_rpow hx1 hm
  have hMx : M ≤ x := by
    simpa only [M, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show m ≤ 1 by linarith)
  have hN : 1 ≤ N := Real.one_le_rpow hx1 hn
  have hNx : N ≤ x := by
    simpa only [N, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show n ≤ 1 by linarith)
  have hlog : L ^ (3 * A + 2 * (R : ℝ)) ≤ x ^ ((1 / 2 : ℝ) - E) := by
    simpa only [L, E, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hLog
  obtain ⟨hrecip, hmass⟩ := block_period_sums hx2 hL hM hMx hN hNx hG hGx Z B (a x) (b x) (ha x) (hb x)
  have hpoint (t : ℝ) : f t ≤ ∑ p ∈ P, w p * g p t :=
    section4Block_polynomial_le_periodic_sum hx0.le ε m n (σ * t) a b χ
  have hf : Continuous f := Decomp312aSupplyAdd.integrand_continuous _ x σ χ
  have hg (p : ℕ × ℕ × ℕ) : Continuous (g p) := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun y k => if s p ∣ k then taper y k else 0) x σ χ
    convert hcont using 2
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : s p ∣ k <;> simp [c, h]
  have hsumCont : Continuous (fun t => ∑ p ∈ P, w p * g p t) :=
    continuous_finsetSum _ (fun p _ => continuous_const.mul (hg p))
  have hI := intervalIntegral.integral_mono_on (μ := volume) horder (hf.intervalIntegrable lo hi)
    (hsumCont.intervalIntegrable lo hi) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => ((hg p).intervalIntegrable lo hi).const_mul (w p))] at hI
  simp_rw [intervalIntegral.integral_const_mul] at hI
  have hP (p : ℕ × ℕ × ℕ) (hp : p ∈ P) :
      (∫ t in lo..hi, g p t) ≤
        K * (s p : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * (s p : ℝ) * (q : ℝ) ^ 2 * x ^ (-0.15 - 2 * ε) := by
    have hp' := Finset.mem_product.mp hp
    have hp'' := Finset.mem_product.mp hp'.2
    have hi0 : 0 < p.1 := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp'.1).1
    have hj0 : 0 < p.2.1 := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp''.1).1
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hp''.2).1
    have hs : 0 < s p := Nat.mul_pos (Nat.mul_pos hi0 hj0) hd0
    have hq0 : 0 < q := by omega
    have hiM : (p.1 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp'.1).2).trans
      (Nat.floor_le (by positivity))
    have hjN : (p.2.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp''.1).2).trans
      (Nat.floor_le (by positivity))
    have hdG : (p.2.2 : ℝ) ≤ G := (Finset.mem_filter.mp hp''.2).2
    have hsi : (s p : ℝ) ≤ 4 * (M * N * G) := by
      simp only [s, Nat.cast_mul]
      calc
        _ ≤ (2 * M) * (2 * N) * G := by gcongr
        _ = _ := by ring
    have hMNG : M * N * G = x ^ e := by
      simp only [M, N, G, e, ← Real.rpow_add hx0]
    have hspace : L ^ A ≤ (1 / 8 : ℝ) * x ^ (1 - e) := by
      simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hSpacing
    have hstep : ((s p * q : ℕ) : ℝ) ≤ x / 2 := by
      push_cast
      calc
        _ ≤ 4 * (M * N * G) * L ^ A := by gcongr
        _ ≤ 4 * x ^ e * ((1 / 8 : ℝ) * x ^ (1 - e)) := by rw [hMNG]; gcongr
        _ = (1 / 2 : ℝ) * (x ^ e * x ^ (1 - e)) := by ring
        _ = _ := by rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]; ring
    exact h x hxX q (s p) hq0 hs hstep χ σ hσ
  have htotal : (∑ p ∈ P, w p * ∫ t in lo..hi, g p t) ≤
      K * (H ^ 2 * (8 * L)) * x ^ (1 / 2 : ℝ) * L ^ (-A') +
        C * (q : ℝ) ^ 2 * (16 * (M ^ 2 * N ^ 2 * G ^ 2) * H ^ 2) * x ^ (-0.15 - 2 * ε) := by
    calc
      _ ≤ ∑ p ∈ P, w p * (K * (s p : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * (s p : ℝ) * (q : ℝ) ^ 2 * x ^ (-0.15 - 2 * ε)) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hP p hp) (by positivity)
      _ = K * (∑ p ∈ P, w p * (s p : ℝ)⁻¹) * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * (q : ℝ) ^ 2 * (∑ p ∈ P, w p * (s p : ℝ)) * x ^ (-0.15 - 2 * ε) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro p _
          ring
        · apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ _ := by gcongr
  have hH2 : H ^ 2 = F * L ^ (2 * (R : ℝ)) := by
    rw [show H ^ 2 = (3 * L) ^ (R * 2) from (pow_mul _ _ _).symm, mul_pow]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast
    ring
  have hLmul : L ^ (2 * (R : ℝ)) * L * L ^ (-A') = L ^ (-A) := calc
    _ = L ^ (2 * (R : ℝ)) * L ^ (1 : ℝ) * L ^ (-A') := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; dsimp [A']; ring
  have hmain : K * (H ^ 2 * (8 * L)) * x ^ (1 / 2 : ℝ) * L ^ (-A') =
      F * (8 * K) * x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [hH2]
    calc
      _ = F * (8 * K) * x ^ (1 / 2 : ℝ) * (L ^ (2 * (R : ℝ)) * L * L ^ (-A')) := by ring
      _ = _ := by rw [hLmul]
  have hp2 (v : ℝ) : (x ^ v) ^ (2 : ℕ) = x ^ (2 * v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Nat.cast_ofNat, mul_comm v]
  have hE : M ^ 2 * N ^ 2 * G ^ 2 * x ^ (-0.15 - 2 * ε) ≤ x ^ E := by
    simp only [M, N, G, hp2, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [E]; linarith)
  have hqpow : (q : ℝ) ^ 2 * L ^ (2 * (R : ℝ)) * (M ^ 2 * N ^ 2 * G ^ 2 * x ^ (-0.15 - 2 * ε)) ≤
      x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).mpr
    have hqL : (q : ℝ) ^ 2 * L ^ (2 * (R : ℝ)) * L ^ A ≤ x ^ ((1 / 2 : ℝ) - E) := calc
      _ ≤ (L ^ A) ^ 2 * L ^ (2 * (R : ℝ)) * L ^ A := by gcongr
      _ = L ^ (3 * A + 2 * (R : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        congr 1
        push_cast
        ring
      _ ≤ _ := hlog
    calc
      _ = ((q : ℝ) ^ 2 * L ^ (2 * (R : ℝ)) * L ^ A) *
          (M ^ 2 * N ^ 2 * G ^ 2 * x ^ (-0.15 - 2 * ε)) := by ring
      _ ≤ x ^ ((1 / 2 : ℝ) - E) * x ^ E :=
        mul_le_mul hqL hE (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]
  have herror : C * (q : ℝ) ^ 2 * (16 * (M ^ 2 * N ^ 2 * G ^ 2) * H ^ 2) * x ^ (-0.15 - 2 * ε) ≤
      F * (16 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [hH2]
    calc
      _ = (F * (16 * C)) * ((q : ℝ) ^ 2 * L ^ (2 * (R : ℝ)) *
          (M ^ 2 * N ^ 2 * G ^ 2 * x ^ (-0.15 - 2 * ε))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hqpow (by positivity)).trans_eq (by ring)
  change (∫ t in lo..hi, f t) ≤ F * (8 * K + 16 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A)
  rw [hmain] at htotal
  exact (hI.trans (htotal.trans (add_le_add le_rfl herror))).trans_eq (by ring)


end LeanLab.BHP1997.LowerSupply795