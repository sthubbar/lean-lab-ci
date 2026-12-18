/-
P0069 page 24, display 4.1, and page 27, display 4.10.
Smooth summation for the free factor.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp528d
import LeanLab.BHP1997.Decomp312aSupplyAdd
import LeanLab.PNTPort.DirichletZF.Growth
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.AbelSummation
namespace LeanLab.BHP1997.LowerSupply795
open Classical Complex MeasureTheory Filter Decomp528a Decomp312c
open scoped Interval

/-- The endpoint taper lets Abel summation compare a discrete weighted
sum with its density times a continuous integral. The error is at most
the prefix discrepancy times the derivative bound times the interval length.
This is the elementary smoothing step for P0069 page 24, display 4.1. -/
theorem norm_tapered_sum_sub_density_integral {a b K E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hK : 0 ≤ K) (f : ℝ → ℂ) (c : ℕ → ℂ) (μ : ℂ)
    (hfa : f a = 0) (hfb : f b = 0)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hcont : ContinuousOn (deriv f) (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, ‖deriv f t‖ ≤ K)
    (hcount : ∀ t ∈ Set.Icc a b,
      ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t : ℂ) * μ‖ ≤ E) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) -
      (∫ t in a..b, f t) * μ‖ ≤ K * E * (b - a) := by
  let P (t : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  have hInt : IntegrableOn (deriv f) (Set.Icc a b) := hcont.integrableOn_Icc
  have hIP : IntervalIntegrable (fun t => deriv f t * P t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc c ha hInt)
  have hIU : IntervalIntegrable (fun t : ℝ => deriv f t * ((t : ℂ) * μ)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hcont.mul (Complex.continuous_ofReal.mul continuous_const).continuousOn).integrableOn_Icc
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := fun t : ℝ => (t : ℂ)) (u' := deriv f) (v' := fun _ => 1)
    (fun t ht => (hdiff t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    (fun _ _ => Complex.ofRealCLM.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hInt) intervalIntegrable_const
  simp only [hfa, hfb, zero_mul, sub_self, zero_sub, mul_one] at hparts
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab hdiff hInt
  rw [hfa, hfb, zero_mul, zero_mul, sub_self, zero_sub, ← intervalIntegral.integral_of_le hab] at habel
  rw [habel, hparts, neg_mul, ← intervalIntegral.integral_mul_const]
  have eq : (fun t : ℝ => (deriv f t * (t : ℂ)) * μ) =
      fun t : ℝ => deriv f t * ((t : ℂ) * μ) := funext fun _ => mul_assoc _ _ _
  rw [eq]
  have hsign : -(∫ t in a..b, deriv f t * P t) -
      -(∫ t in a..b, deriv f t * ((t : ℂ) * μ)) =
      -((∫ t in a..b, deriv f t * P t) -
        ∫ t in a..b, deriv f t * ((t : ℂ) * μ)) := by ring
  rw [hsign, ← intervalIntegral.integral_sub hIP hIU, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * E) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hderiv t ht') (hcount t ht') (norm_nonneg _) hK
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]

/-- The prefix discrepancy of a bounded periodic sequence is at most
three periods. Applied to characters, this supplies the elementary
counting error for a free factor in P0069 page 27, display 4.10. -/
theorem periodic_prefix_discrepancy (q : ℕ) (hq : 0 < q) (c : ℕ → ℂ)
    (hper : ∀ n : ℕ, c (n + q) = c n) (hbound : ∀ n, ‖c n‖ ≤ 1) :
    let μ := (∑ k ∈ Finset.range q, c k) / (q : ℂ)
    ‖μ‖ ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t : ℂ) * μ‖ ≤ 3 * q := by
  let S := ∑ k ∈ Finset.range q, c k
  let μ := S / (q : ℂ)
  let g (k : ℕ) := c k - μ
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hμ : ‖μ‖ ≤ 1 := by
    rw [show μ = S / (q : ℂ) from rfl, norm_div, Complex.norm_natCast,
      div_le_one hqR]
    calc
      _ ≤ ∑ k ∈ Finset.range q, ‖c k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range q, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hbound k)
      _ = _ := by simp
  have hzero : ∑ k ∈ Finset.range q, g k = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change S - (q : ℂ) * (S / (q : ℂ)) = 0
    field_simp
    simp
  have hstep (n : ℕ) : ∑ k ∈ Finset.range (n + q), g k = ∑ k ∈ Finset.range n, g k := by
    rw [Finset.sum_range_add,
      LeanLab.PNTPort.DirichletZF.sum_range_shift_of_periodic g
        (fun k => by simp only [g, hper]) n, hzero, add_zero]
  have hmod (n : ℕ) : ∑ k ∈ Finset.range n, g k = ∑ k ∈ Finset.range (n % q), g k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n q with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
      · have hrewrite : n = (n - q) + q := by omega
        rw [hrewrite, hstep, Nat.add_mod_right]
        exact ih _ (by omega)
  have hg (n : ℕ) : ‖∑ k ∈ Finset.range n, g k‖ ≤ 2 * q := by
    rw [hmod]
    calc
      _ ≤ ∑ k ∈ Finset.range (n % q), ‖g k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n % q), (2 : ℝ) :=
        Finset.sum_le_sum (fun k _ =>
          (norm_sub_le _ _).trans (by linarith [hbound k]))
      _ = 2 * (n % q : ℕ) := by simp [mul_comm]
      _ ≤ _ := by gcongr; exact_mod_cast (Nat.mod_lt n hq).le
  refine ⟨hμ, fun t ht => ?_⟩
  let n := ⌊t⌋₊ + 1
  have hI : Finset.Icc 0 ⌊t⌋₊ = Finset.range n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and, n]
    omega
  have hgap : ‖((n : ℕ) : ℂ) - (t : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htN : t ≤ (n : ℝ) := by simpa only [n, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
    rw [abs_of_nonneg (sub_nonneg.mpr htN)]
    push_cast [n]
    linarith [Nat.floor_le ht]
  rw [hI]
  have he : (∑ k ∈ Finset.range n, c k) - (t : ℂ) * μ =
      (∑ k ∈ Finset.range n, g k) + (((n : ℕ) : ℂ) - (t : ℂ)) * μ := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ‖∑ k ∈ Finset.range n, g k‖ + ‖(((n : ℕ) : ℂ) - (t : ℂ)) * μ‖ := norm_add_le _ _
    _ ≤ 2 * q + 1 := add_le_add (hg n) (by
      rw [norm_mul]
      exact (mul_le_mul hgap hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ ≤ _ := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith

private theorem taper_power_hasDerivAt {r u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun v : ℝ => (taper r v : ℂ) * (v : ℂ) ^ (-Thm4.half t))
      ((↑(deriv (taper 1) (u / r) / r) : ℂ) * (u : ℂ) ^ (-Thm4.half t) +
        (taper r u : ℂ) * ((-Thm4.half t) * (u : ℂ) ^ (-Thm4.half t - 1))) u := by
  have hscale : taper r = fun v => taper 1 (v / r) := by
    ext v
    simp [taper]
  have hd : HasDerivAt (taper r) (deriv (taper 1) (u / r) / r) u := by
    rw [hscale]
    have hd := ((taper_contDiff 1).differentiable (by simp)).differentiableAt.hasDerivAt
      (x := u / r)
    have hddiv : HasDerivAt (fun v : ℝ => v / r) (1 / r) u := (hasDerivAt_id u).div_const r
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using hd.comp u hddiv
  have hC := hd.ofReal_comp
  have hs : -Thm4.half t ≠ 0 := by
    apply neg_ne_zero.mpr
    apply Complex.ne_zero_of_re_pos
    norm_num [Thm4.half]
  exact hC.mul (hasDerivAt_ofReal_cpow_const hu.ne' hs)

/-- On the support interval of the taper, the derivative of the
critical-line weight is bounded by a constant times one plus the height
divided by the scale to the power three halves. P0069 page 24,
display 4.1. -/
theorem taper_power_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      let f (u : ℝ) := (taper r u : ℂ) * (u : ℂ) ^ (-Thm4.half t)
      ContinuousOn (deriv f) (Set.Icc (r / 2) (2 * r)) ∧
        ∀ u ∈ Set.Icc (r / 2) (2 * r),
          DifferentiableAt ℝ f u ∧ ‖deriv f u‖ ≤ C * (1 + |t|) * r ^ (-(3 / 2) : ℝ) := by
  have hdC := (taper_contDiff 1).continuous_deriv (by simp)
  obtain ⟨K, hK⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc : IsCompact (Set.Icc (1 / 2 : ℝ) 2)) hdC.continuousOn
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨4 * (C + 1), by positivity, fun r hr t => ?_⟩
  dsimp only
  constructor
  · have hpow (s : ℂ) :
        ContinuousOn (fun u : ℝ => (u : ℂ) ^ s) (Set.Icc (r / 2) (2 * r)) := by
      refine Complex.continuous_ofReal.continuousOn.cpow_const ?_
      intro u hu
      exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le (by positivity) hu.1)
    have hscaled : Continuous (fun u : ℝ => (↑(deriv (taper 1) (u / r) / r) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hdC.comp (by fun_prop)).div_const r)
    have htc : Continuous (fun u : ℝ => (taper r u : ℂ)) :=
      Complex.continuous_ofReal.comp (taper_contDiff r).continuous
    have hconst : ContinuousOn (fun _ : ℝ => -Thm4.half t) (Set.Icc (r / 2) (2 * r)) :=
      continuousOn_const
    refine ((hscaled.continuousOn.mul (hpow (-Thm4.half t))).add
      (htc.continuousOn.mul (hconst.mul (hpow (-Thm4.half t - 1))))).congr ?_
    intro u hu
    exact (taper_power_hasDerivAt (lt_of_lt_of_le (by positivity) hu.1) t).deriv
  · intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hd := taper_power_hasDerivAt (r := r) hu0 t
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hx : u / r ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      exact ⟨(le_div_iff₀ hr).mpr (by linarith [hu.1]), (div_le_iff₀ hr).mpr hu.2⟩
    have hdt : ‖(↑(deriv (taper 1) (u / r) / r) : ℂ)‖ ≤ C * r⁻¹ := by
      rw [Complex.norm_real, norm_div, Real.norm_eq_abs r, abs_of_pos hr, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((hK _ hx).trans (le_max_left _ _)) (by positivity)
    have hval : ‖(taper r u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (taper_bounds _ _).1]
      exact (taper_bounds _ _).2
    have ht : ‖-Thm4.half t‖ ≤ 1 + |t| := by
      rw [norm_neg]
      have h := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * I)
      norm_num [norm_mul] at h
      unfold Thm4.half
      linarith
    have hpower {s : ℝ} (hs : s ≤ 0) (hs2 : -s ≤ 2) : u ^ s ≤ 4 * r ^ s := by
      calc
        _ ≤ (r / 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) hu.1 hs
        _ = (2 : ℝ) ^ (-s) * r ^ s := by
          rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs2).trans_eq (by norm_num))
          (Real.rpow_nonneg hr.le _)
    have h1 : ‖(u : ℂ) ^ (-Thm4.half t)‖ ≤ 4 * r ^ (-(1 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simpa only [show (-Thm4.half t).re = -(1 / 2 : ℝ) by norm_num [Thm4.half] ] using
        (hpower (s := -(1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have h2 : ‖(u : ℂ) ^ (-Thm4.half t - 1)‖ ≤ 4 * r ^ (-(3 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simpa only [show (-Thm4.half t - 1).re = -(3 / 2 : ℝ) by norm_num [Thm4.half] ] using
        (hpower (s := -(3 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hrp : r⁻¹ * r ^ (-(1 / 2) : ℝ) = r ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
      norm_num
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ C * r⁻¹ * (4 * r ^ (-(1 / 2) : ℝ)) +
          1 * ((1 + |t|) * (4 * r ^ (-(3 / 2) : ℝ))) := by
        gcongr
      _ = 4 * (C + (1 + |t|)) * r ^ (-(3 / 2) : ℝ) := by
        rw [show C * r⁻¹ * (4 * r ^ (-(1 / 2) : ℝ)) =
          4 * C * (r⁻¹ * r ^ (-(1 / 2) : ℝ)) by ring, hrp]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hC (abs_nonneg t)]

/-- P0069 page 24, the continuous component of the tapered
Dirichlet polynomial. Dilation by the scale multiplies its norm by
the square root of the scale. -/
theorem norm_taper_power_integral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖∫ u in (r / 2)..(2 * r), (taper r u : ℂ) * (u : ℂ) ^ (-Thm4.half t)‖ =
      r ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ := by
  let s := 1 - Thm4.half t
  have hs : s - 1 = -Thm4.half t := by dsimp [s]; ring
  have hM : (∫ u in (r / 2)..(2 * r), (taper r u : ℂ) * (u : ℂ) ^ (-Thm4.half t)) =
      mellin (fun u : ℝ => (taper r u : ℂ)) s := by
    rw [intervalIntegral.integral_of_le (show r / 2 ≤ 2 * r by linarith), mellin, hs]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1
    funext u
    by_cases hu : u ∈ Set.Ioc (r / 2) (2 * r)
    · have hu' : u ∈ Set.Ioc (r / 2) (r * 2) := by simpa only [mul_comm r 2] using hu
      have hpos : u ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le (by positivity) hu.1.le
      simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hpos, smul_eq_mul, mul_comm]
    · have hz : taper r u = 0 := by
        have hout : u ≤ r / 2 ∨ 2 * r < u := by
          simpa only [Set.mem_Ioc, not_and_or, not_lt, not_le] using hu
        exact taper_zero hr (hout.imp id le_of_lt)
      simp only [Set.indicator_of_notMem hu, Set.indicator_apply, hz, Complex.ofReal_zero,
        smul_zero, ite_self]
  have hscale : (fun u : ℝ => (taper r u : ℂ)) =
      fun u : ℝ => (taper 1 (r⁻¹ * u) : ℂ) := by
    funext u
    simp [taper, div_eq_mul_inv, mul_comm]
  rw [hM, hscale, mellin_comp_mul_left (fun u : ℝ => (taper 1 u : ℂ)) s (inv_pos.mpr hr)]
  rw [Complex.ofReal_inv, inv_cpow_ofReal_nonneg hr.le, cpow_neg, inv_inv, smul_eq_mul,
    norm_mul, norm_cpow_eq_rpow_re_of_pos hr]
  have hre : s.re = (1 / 2 : ℝ) := by norm_num [s, Thm4.half]
  rw [hre]

/-- A uniform count discrepancy gives the error in the tapered free factor.
P0069 pages 24 and 27, displays 4.1 and 4.10. -/
private theorem norm_tapered_discrepancy_polynomial_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ E : ℝ, 0 ≤ E →
      ∀ c : ℕ → ℂ, ∀ μ : ℂ,
        (∀ u : ℝ, 0 ≤ u → ‖(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - (u : ℂ) * μ‖ ≤ E) →
        ∀ t : ℝ,
          ‖∑ k ∈ Finset.Ioc ⌊r / 2⌋₊ ⌊2 * r⌋₊,
            (taper r k : ℂ) * c k / (k : ℂ) ^ Thm4.half t‖ ≤
            r ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ *
              ‖μ‖ + C * E * (1 + |t|) * r ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, hK, h⟩ := taper_power_deriv_bound
  refine ⟨2 * K, by positivity, fun r hr E hE c μ hcount t => ?_⟩
  obtain ⟨hcont, hderiv⟩ := h r hr t
  let f (u : ℝ) := (taper r u : ℂ) * (u : ℂ) ^ (-Thm4.half t)
  have hfa : f (r / 2) = 0 := by simp [f, taper_zero hr (Or.inl le_rfl)]
  have hfb : f (2 * r) = 0 := by simp [f, taper_zero hr (Or.inr le_rfl)]
  have herror := norm_tapered_sum_sub_density_integral
    (a := r / 2) (b := 2 * r) (K := K * (1 + |t|) * r ^ (-(3 / 2) : ℝ))
    (E := E) (by positivity) (by linarith)
    (by positivity) f c μ hfa hfb (fun u hu => (hderiv u hu).1) hcont
    (fun u hu => (hderiv u hu).2) (fun u hu => hcount u (le_trans (by positivity) hu.1))
  let S := ∑ k ∈ Finset.Ioc ⌊r / 2⌋₊ ⌊2 * r⌋₊, f k * c k
  let I := ∫ u in (r / 2)..(2 * r), f u
  change ‖S - I * μ‖ ≤ K * (1 + |t|) * r ^ (-(3 / 2) : ℝ) * E * (2 * r - r / 2) at herror
  have hrp : r ^ (-(3 / 2) : ℝ) * r = r ^ (-(1 / 2) : ℝ) := calc
    _ = r ^ (-(3 / 2) : ℝ) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hr]; norm_num
  have hsize : K * (1 + |t|) * r ^ (-(3 / 2) : ℝ) * E * (2 * r - r / 2) ≤
      2 * K * E * (1 + |t|) * r ^ (-(1 / 2) : ℝ) := by
    calc
      _ = (3 / 2 : ℝ) * K * E * (1 + |t|) * (r ^ (-(3 / 2) : ℝ) * r) := by ring
      _ ≤ _ := by rw [hrp]; gcongr; norm_num
  have hsum : ‖S‖ ≤ ‖I‖ * ‖μ‖ + 2 * K * E * (1 + |t|) * r ^ (-(1 / 2) : ℝ) := by
    calc
      _ = ‖I * μ + (S - I * μ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖I * μ‖ + ‖S - I * μ‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_mul _ _).le (herror.trans hsize)
  have hM : ‖I‖ =
      r ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ :=
    norm_taper_power_integral hr t
  rw [hM] at hsum
  simpa only [S, f, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, mul_right_comm] using hsum


/-- P0069 pages 24 and 27, displays 4.1 and 4.10. A periodic coefficient
in a tapered free factor gives a Mellin main bound and a discrete error
of order the period times one plus height divided by the square root
of the scale. The statement applies to every Dirichlet character. -/
theorem norm_tapered_periodic_polynomial_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ q : ℕ, 0 < q →
      ∀ c : ℕ → ℂ, (∀ n : ℕ, c (n + q) = c n) → (∀ n, ‖c n‖ ≤ 1) → ∀ t : ℝ,
        ‖∑ k ∈ Finset.Ioc ⌊r / 2⌋₊ ⌊2 * r⌋₊,
          (taper r k : ℂ) * c k / (k : ℂ) ^ Thm4.half t‖ ≤
          r ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ)) (1 - Thm4.half t)‖ *
            ‖(∑ k ∈ Finset.range q, c k) / (q : ℂ)‖ +
          C * q * (1 + |t|) * r ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, h⟩ := norm_tapered_discrepancy_polynomial_le
  refine ⟨3 * C, by positivity, fun r hr q hq c hp hc t => ?_⟩
  have hd := (periodic_prefix_discrepancy q hq c hp hc).2
  exact (h r hr (3 * q) (by positivity) c _ hd t).trans_eq (by ring)

/-- A uniform count discrepancy controls the height integral of a tapered
free factor. P0069 page 24, display 4.1. -/
private theorem tapered_height_integral_of_discrepancy {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) :
    ∃ K C X : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ E : ℝ, 0 ≤ E →
      ∀ c : ℕ → ℂ, ∀ μ : ℂ,
        (∀ u : ℝ, 0 ≤ u → ‖(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - (u : ℂ) * μ‖ ≤ E) →
        ∀ σ ∈ ({-1, 1} : Finset ℝ),
          (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
            ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              (taper x k : ℂ) * c k / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
            K * ‖μ‖ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
              C * E * x ^ (0.4 - 4 * ε / 3) := by
  obtain ⟨C, hC, hpoly⟩ := norm_tapered_discrepancy_polynomial_le
  obtain ⟨K, hK, hkernel⟩ := Decomp528d.taper_mellin_rapid_decay (1 / 2) 2
  have hθ : 0 < (0.45 : ℝ) - 2 * ε / 3 := by linarith
  have hLoGo : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have hExp := hLoGo.eventually
    ((isLittleO_rpow_exp_atTop (3 * A)).bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨K, 2 * C, ?_⟩
  suffices ∀ᶠ x : ℝ in atTop, ∀ E : ℝ, 0 ≤ E → ∀ c : ℕ → ℂ, ∀ μ : ℂ,
      (∀ u : ℝ, 0 ≤ u → ‖(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - (u : ℂ) * μ‖ ≤ E) →
      ∀ σ ∈ ({-1, 1} : Finset ℝ),
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (taper x k : ℂ) * c k / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
          K * ‖μ‖ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
            (2 * C) * E * x ^ (0.4 - 4 * ε / 3) by
    obtain ⟨X, hX⟩ := eventually_atTop.mp this
    exact ⟨X, hK, by positivity, hX⟩
  filter_upwards [hExp, Decomp312aSupplyAdd.eventually_lower_le_upper hθ,
    eventually_ge_atTop (Real.exp 1)] with x hExp horder hx
  intro E hE c μ hcount σ hσ
  let L := Real.log x
  let lo := Real.exp (L ^ (1 / 3 : ℝ))
  let hi := x ^ ((0.45 : ℝ) - 2 * ε / 3)
  let f (t : ℝ) :=
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (taper x k : ℂ) * c k / (k : ℂ) ^ Thm4.half (σ * t)‖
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
  have hrate : hi ^ 2 * x ^ (-(1 / 2) : ℝ) = x ^ (0.4 - 4 * ε / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hpoint : ∀ t ∈ Set.Icc lo hi,
      f t ≤ (K * ‖μ‖ * x ^ (1 / 2 : ℝ)) * t ^ (-2 : ℝ) +
        C * E * (2 * hi) * x ^ (-(1 / 2) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hlo0.trans_le ht.1
    have hpoly' : f t ≤
        x ^ (1 / 2 : ℝ) * ‖mellin (fun u : ℝ => (taper 1 u : ℂ))
          (1 - Thm4.half (σ * t))‖ * ‖μ‖ +
        C * E * (1 + |σ * t|) * x ^ (-(1 / 2) : ℝ) :=
      hpoly x hx0 E hE c μ hcount (σ * t)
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
      _ ≤ x ^ (1 / 2 : ℝ) * (K * t ^ (-2 : ℝ)) * ‖μ‖ +
          C * E * (2 * hi) * x ^ (-(1 / 2) : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
            (by positivity))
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
    ((hinvInt.const_mul (K * ‖μ‖ * x ^ (1 / 2 : ℝ))).add intervalIntegrable_const) hpoint
  have hexact : ∫ t in lo..hi, t ^ (-2 : ℝ) = lo⁻¹ - hi⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
    · norm_num [Real.rpow_neg_one]; ring
    · rw [Set.uIcc_of_le horder]
      exact fun h0 => (not_le_of_gt hlo0) h0.1
  rw [intervalIntegral.integral_add (hinvInt.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hexact] at hint
  change (∫ t in lo..hi, f t) ≤
    K * ‖μ‖ * x ^ (1 / 2 : ℝ) * L ^ (-A) + (2 * C) * E * x ^ (0.4 - 4 * ε / 3)
  refine hint.trans ?_
  calc
    _ ≤ K * ‖μ‖ * x ^ (1 / 2 : ℝ) * lo⁻¹ +
        hi * (C * E * (2 * hi) * x ^ (-(1 / 2) : ℝ)) := by
      gcongr <;> linarith [inv_nonneg.mpr hhi0.le]
    _ = K * ‖μ‖ * x ^ (1 / 2 : ℝ) * lo⁻¹ +
        (2 * C) * E * (hi ^ 2 * x ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ _ := by rw [hrate]; gcongr

/-- P0069 page 24, display 4.1, for a single tapered free factor.
The mean of the periodic coefficient multiplies the rapidly decaying
Mellin contribution. The discrepancy incurs a power of the height
and one factor of the period. -/
theorem tapered_periodic_height_integral {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) :
    ∃ K C X : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
      ∀ c : ℕ → ℂ, (∀ n, c (n + q) = c n) → (∀ n, ‖c n‖ ≤ 1) →
      ∀ σ ∈ ({-1, 1} : Finset ℝ),
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (taper x k : ℂ) * c k / (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
          K * ‖(∑ k ∈ Finset.range q, c k) / (q : ℂ)‖ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
            C * q * x ^ (0.4 - 4 * ε / 3) := by
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_height_integral_of_discrepancy hε hεu A
  refine ⟨K, 3 * C, X, hK, by positivity, fun x hx q hq c hper hc σ hσ => ?_⟩
  have hd := (periodic_prefix_discrepancy q hq c hper hc).2
  exact (h x hx (3 * q) (by positivity) c _ hd σ hσ).trans_eq (by ring)

/-- On multiples of a positive integer, the character prefix discrepancy
costs the character modulus alone. The density is scaled by the reciprocal
of that integer. P0069 page 27, the free polynomial after display 4.12. -/
theorem divisor_supported_character_discrepancy (q s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (χ : DirichletCharacter ℂ q) :
    ∃ μ : ℂ, ‖μ‖ ≤ (s : ℝ)⁻¹ ∧ ∀ u : ℝ, 0 ≤ u →
      ‖(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, if s ∣ k then χ (k : ZMod q) else 0) -
        (u : ℂ) * μ‖ ≤ 3 * q := by
  classical
  let c (n : ℕ) := χ ((s * n : ℕ) : ZMod q)
  have hper (n : ℕ) : c (n + q) = c n := by
    unfold c
    rw [Nat.mul_add]
    simp
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  let ν := (∑ k ∈ Finset.range q, c k) / (q : ℂ)
  obtain ⟨hν, hcount⟩ := periodic_prefix_discrepancy q hq c hper hc
  refine ⟨ν / (s : ℂ), ?_, fun u hu => ?_⟩
  · rw [norm_div, Complex.norm_natCast, ← one_div]
    exact div_le_div_of_nonneg_right hν (by positivity)
  have hI : (Finset.Icc 0 ⌊u⌋₊).filter (fun k => s ∣ k) =
      (Finset.Icc 0 ⌊u / (s : ℝ)⌋₊).image (fun j => s * j) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_image, Nat.floor_div_natCast]
    simp only [Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨hk, j, rfl⟩
      exact ⟨j, (Nat.le_div_iff_mul_le hs).mpr (by simpa only [mul_comm j s] using hk), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by simpa only [mul_comm j s] using (Nat.le_div_iff_mul_le hs).mp hj, dvd_mul_right _ _⟩
  have hinj : Function.Injective (fun j : ℕ => s * j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hs h
  rw [← Finset.sum_filter, hI, Finset.sum_image hinj.injOn]
  have hm : (u : ℂ) * (ν / (s : ℂ)) = ((u / (s : ℝ) : ℝ) : ℂ) * ν := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hm]
  exact hcount (u / (s : ℝ)) (div_nonneg hu (by positivity))

/-- The height integral of a tapered character supported on multiples
has a principal contribution scaled by the reciprocal of the step.
Its error depends on the modulus. P0069 pages 24 and 27. -/
theorem tapered_divisor_supported_height_integral {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) :
    ∃ K C X : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q s : ℕ, 0 < q → 0 < s →
      ∀ χ : DirichletCharacter ℂ q, ∀ σ ∈ ({-1, 1} : Finset ℝ),
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (taper x k : ℂ) * (if s ∣ k then χ (k : ZMod q) else 0) /
              (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
          K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
            C * q * x ^ (0.4 - 4 * ε / 3) := by
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_height_integral_of_discrepancy hε hεu A
  refine ⟨K, 3 * C, max X 1, hK, by positivity, fun x hx q s hq hs χ σ hσ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨μ, hμ, hcount⟩ := divisor_supported_character_discrepancy q s hq hs χ
  refine (h x ((le_max_left _ _).trans hx) (3 * q) (by positivity) _ μ hcount σ hσ).trans ?_
  calc
    _ ≤ K * (s : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
        C * (3 * q) * x ^ (0.4 - 4 * ε / 3) := by gcongr
    _ = _ := by ring

/-- P0069 page 24, display 4.1, for the smooth unweighted
coefficient. The logarithmic range of the character modulus preserves
the power saving in the discrete error. -/
theorem taper_meanValue41 {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10) :
    MeanValue41 ε (fun x k => taper x k) := by
  intro A _
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_periodic_height_integral hε hεu A
  have hLog := (isLittleO_log_rpow_rpow_atTop (2 * A) (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨K + C, eventually_atTop.mp ?_⟩
  filter_upwards [hLog, eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1)] with x hLog hxX hx
  intro q hq hqlog χ σ hσ
  let c (k : ℕ) := χ (k : ZMod q)
  let μ := (∑ k ∈ Finset.range q, c k) / (q : ℂ)
  let L := Real.log x
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlog : L ^ (2 * A) ≤ x ^ (1 / 10 : ℝ) := by
    simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hLog
  have hper (n : ℕ) : c (n + q) = c n := by simp [c, Nat.cast_add]
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hq0 : 0 < q := by omega
  have hμ : ‖μ‖ ≤ 1 := (periodic_prefix_discrepancy q hq0 c hper hc).1
  have hq_save : (q : ℝ) * x ^ (0.4 - 4 * ε / 3) ≤ x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
    calc
      _ = ((q : ℝ) * L ^ A) * x ^ (0.4 - 4 * ε / 3) := by ring
      _ ≤ (L ^ A * L ^ A) * x ^ (2 / 5 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hqlog (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity) (by positivity)
      _ ≤ x ^ (1 / 10 : ℝ) * x ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hL0, show A + A = 2 * A by ring]
        exact mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  refine (h x hxX q hq0 c hper hc σ hσ).trans ?_
  change
    K * ‖μ‖ * x ^ (1 / 2 : ℝ) * L ^ (-A) + C * q * x ^ (0.4 - 4 * ε / 3) ≤
      (K + C) * x ^ (1 / 2 : ℝ) * L ^ (-A)
  calc
    _ ≤ K * 1 * x ^ (1 / 2 : ℝ) * L ^ (-A) + C * (x ^ (1 / 2 : ℝ) * L ^ (-A)) :=
      add_le_add (by gcongr) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_save hC)
    _ = _ := by ring

end LeanLab.BHP1997.LowerSupply795
