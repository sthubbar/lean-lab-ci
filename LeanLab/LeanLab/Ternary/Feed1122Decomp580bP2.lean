/-
Split of abel_star_bound in Feed1122Decomp580b into the two partial summation
identities and one integrability step, and of abel_numerics into two derivative norms.
Helfgott https://arxiv.org/abs/1312.7748v2 page 59 equation 7.16 replaced by partial
summation against an explicit psi bound. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp580b

namespace LeanLab.Ternary.Feed1122Decomp580bP2

open MeasureTheory
open Filter Real Set
open scoped Interval Topology
open Filter

/-! ### The Gaussian weight `phi` and its derivative -/

private theorem deriv_phi (z : ℝ) :
    deriv LeanLab.Helfgott2013.GaussianL2.phi z =
      (2 * z - z ^ 3) * Real.exp (-(z ^ 2) / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (Real.exp (-(z ^ 2) / 2) * (-z)) z := by
    have h3 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-z) z := by
      have h := (hasDerivAt_pow 2 z).neg.div_const 2
      refine h.congr_deriv ?_
      ring
    simpa using HasDerivAt.exp h3
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  have h4 : HasDerivAt (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2))
      (2 * z * Real.exp (-(z ^ 2) / 2) + z ^ 2 * (Real.exp (-(z ^ 2) / 2) * -z)) z :=
    h1.mul h2
  rw [h4.deriv]
  ring

#print axioms deriv_phi

private theorem exp_half_sq_ge_sq (r : ℝ) :
    r ^ 4 ≤ 16 * Real.exp (r ^ 2 / 2) := by
  have hexp : 1 + r ^ 2 / 4 ≤ Real.exp (r ^ 2 / 4) := by
    have h := Real.add_one_le_exp (r ^ 2 / 4)
    linarith
  have hsq : (1 + r ^ 2 / 4) ^ 2 ≤ Real.exp (r ^ 2 / 2) := by
    have h : Real.exp (r ^ 2 / 2) = Real.exp (r ^ 2 / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h]
    exact pow_le_pow_left₀ (by positivity) hexp 2
  nlinarith [hsq]

#print axioms exp_half_sq_ge_sq

private theorem cubic_gauss_le (r : ℝ) (hr : 0 ≤ r) :
    (2 * r + r ^ 3) * Real.exp (-(r ^ 2) / 2) ≤ 2000 := by
  have hexp1 : Real.exp (-(r ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hexpnn : 0 < Real.exp (-(r ^ 2) / 2) := Real.exp_pos _
  by_cases hr10 : r ≤ 10
  · have h3 : r ^ 3 ≤ 1000 := by
      have h := pow_le_pow_left₀ hr hr10 3
      have h10 : (10 : ℝ) ^ 3 = 1000 := by norm_num
      linarith
    nlinarith
  · have hr10' : 10 ≤ r := by linarith
    have h4 := exp_half_sq_ge_sq r
    have h2 : r ^ 2 * 2 ≤ r ^ 3 := by nlinarith
    have hkey : r ^ 3 * Real.exp (-(r ^ 2) / 2) ≤ 16 / r := by
      have hpos : 0 < r := by linarith
      rw [show -(r ^ 2) / 2 = -(r ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hpos]
      nlinarith [h4]
    have hfin : 16 / r ≤ 16 / 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have := hkey.trans hfin
    nlinarith [hexpnn, this, h2, hr]

#print axioms cubic_gauss_le

private theorem abs_deriv_phi_le (z : ℝ) :
    |deriv LeanLab.Helfgott2013.GaussianL2.phi z| ≤ 2000 := by
  rw [deriv_phi, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hz0 : 0 ≤ abs z := abs_nonneg z
  have hza : |z ^ 3| = abs z ^ 3 := by rw [abs_pow]
  have h1 : |2 * z| = 2 * abs z := by rw [abs_mul]; norm_num
  have hab : |2 * z - z ^ 3| ≤ 2 * abs z + abs z ^ 3 := by
    calc |2 * z - z ^ 3| ≤ |2 * z| + |z ^ 3| := abs_sub _ _
      _ = 2 * abs z + abs z ^ 3 := by rw [h1, hza]
  have he : Real.exp (-(z ^ 2) / 2) = Real.exp (-(abs z ^ 2) / 2) := by
    rw [sq_abs]
  rw [he]
  have hc := cubic_gauss_le (abs z) hz0
  have hnn : 0 ≤ Real.exp (-(abs z ^ 2) / 2) := (Real.exp_pos _).le
  nlinarith [hab, hc, hnn]

#print axioms abs_deriv_phi_le

/-! ### The weight as a compact integral, and its derivative -/

private theorem starWeight_eq_integral (t : ℝ) (ht : 0 ≤ t) :
    LeanLab.Ternary.Task580.starWeight t =
      ∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u := by
  unfold LeanLab.Ternary.Task580.starWeight
  rw [LeanLab.Ternary.Task420.etaStar_eq_mellin (by positivity)]
  rfl

#print axioms starWeight_eq_integral

private theorem measurable_etaTwo : Measurable LeanLab.Helfgott2013.EtaTwo.etaTwo := by
  have h : Measurable (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0) := by
    fun_prop
  exact Measurable.ite measurableSet_Ioi h measurable_const

#print axioms measurable_etaTwo

private theorem continuous_phi : Continuous LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

#print axioms continuous_phi

private theorem differentiable_phi : Differentiable ℝ LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

#print axioms differentiable_phi

private theorem continuous_deriv_phi :
    Continuous (deriv LeanLab.Helfgott2013.GaussianL2.phi) := by
  have he : deriv LeanLab.Helfgott2013.GaussianL2.phi =
      fun z : ℝ => (2 * z - z ^ 3) * Real.exp (-(z ^ 2) / 2) := by
    funext z
    exact deriv_phi z
  rw [he]
  fun_prop

#print axioms continuous_deriv_phi


private theorem hasDerivAt_phi_div (u x : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u))
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) * (49 / u)) x := by
  set g : ℝ := 49 * x / u with hg
  have hz : HasDerivAt (fun x : ℝ => 49 * x / u) (49 / u) x := by
    have h := ((hasDerivAt_id x).const_mul 49).div_const u
    simpa using h
  have hz2 : HasDerivAt (fun x : ℝ => (49 * x / u) ^ 2)
      (2 * (49 * x / u) ^ 1 * (49 / u)) x := hz.pow 2
  have hvv : (fun x : ℝ => -((49 * x / u) ^ 2) / 2) =
      fun x : ℝ => -((49 * x / u) ^ 2 / 2) := by
    funext y; ring
  have hinner : HasDerivAt (fun x : ℝ => -((49 * x / u) ^ 2) / 2)
      (-(2 * (49 * x / u) ^ 1 * (49 / u)) / 2) x := hz2.neg.div_const 2
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-((49 * x / u) ^ 2) / 2))
      (Real.exp (-((49 * x / u) ^ 2) / 2) * (-(2 * (49 * x / u) ^ 1 * (49 / u)) / 2)) x :=
    hinner.exp
  have hkey : HasDerivAt (fun x : ℝ => (49 * x / u) ^ 2 * Real.exp (-((49 * x / u) ^ 2) / 2))
      (2 * (49 * x / u) ^ 1 * (49 / u) * Real.exp (-((49 * x / u) ^ 2) / 2) +
        (49 * x / u) ^ 2 * (Real.exp (-((49 * x / u) ^ 2) / 2) *
          (-(2 * (49 * x / u) ^ 1 * (49 / u)) / 2))) x := hz2.mul hexp
  have hD : 2 * (49 * x / u) ^ 1 * (49 / u) * Real.exp (-((49 * x / u) ^ 2) / 2) +
        (49 * x / u) ^ 2 * (Real.exp (-((49 * x / u) ^ 2) / 2) *
          (-(2 * (49 * x / u) ^ 1 * (49 / u)) / 2))
      = deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) * (49 / u) := by
    rw [deriv_phi]
    ring
  exact hkey.congr_deriv hD

#print axioms hasDerivAt_phi_div

set_option maxHeartbeats 2000000 in
private theorem hasDerivAt_starWeight {s : ℝ} (hs : 0 < s) :
    HasDerivAt LeanLab.Ternary.Task580.starWeight
      (∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 / u)) / u) s := by
  have hIcc : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 1, u ≠ 0 :=
    fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u)
  have h1 : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u))
      (Set.Icc (1 / 4 : ℝ) 1) :=
    continuous_phi.comp_continuousOn (continuousOn_const.div continuousOn_id hIcc)
  have hnum : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u)) (Set.Icc (1 / 4 : ℝ) 1) :=
    LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mul h1
  have hFcont : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) / u) (Set.Icc (1 / 4 : ℝ) 1) :=
    hnum.div continuousOn_id hIcc
  have hF'int : IntervalIntegrable (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) / u) volume (1 / 4) 1 :=
    hFcont.intervalIntegrable_of_Icc (by norm_num)
  have h49cont : ContinuousOn (fun u : ℝ => 2000 * (49 / u)) (Set.Icc (1 / 4 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id hIcc)
  have hboundcont : ContinuousOn (fun u : ℝ => |LeanLab.Helfgott2013.EtaTwo.etaTwo u| *
      (2000 * (49 / u)) / u) (Set.Icc (1 / 4 : ℝ) 1) :=
    (LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.abs.mul h49cont).div
      continuousOn_id hIcc
  have hboundint : IntervalIntegrable (fun u : ℝ => |LeanLab.Helfgott2013.EtaTwo.etaTwo u| *
      (2000 * (49 / u)) / u) volume (1 / 4) 1 :=
    hboundcont.intervalIntegrable_of_Icc (by norm_num)
  have hmeas1 : ∀ x : ℝ, AEStronglyMeasurable (fun u : ℝ =>
      LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) / u) (volume.restrict (Ι (1 / 4) 1)) :=
    fun x => ((measurable_etaTwo.mul (continuous_phi.measurable.comp
      ((measurable_const (a := 49 * x)).div measurable_id))).div measurable_id
      ).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun u : ℝ =>
      LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 / u)) / u)
      (volume.restrict (Ι (1 / 4) 1)) :=
    ((measurable_etaTwo.mul ((continuous_deriv_phi.measurable.comp
      ((measurable_const (a := 49 * s)).div measurable_id)).mul
      ((measurable_const (a := (49 : ℝ))).div measurable_id))).div measurable_id
      ).aestronglyMeasurable
  have hbd : ∀ᵐ u ∂volume, u ∈ Ι (1 / 4 : ℝ) 1 → ∀ x ∈ Set.Ioo (s / 2) (2 * s),
      ‖LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) * (49 / u)) / u‖ ≤
      |LeanLab.Helfgott2013.EtaTwo.etaTwo u| * (2000 * (49 / u)) / u := by
    refine Filter.Eventually.of_forall fun u hu x hx => ?_
    have hub := hu
    rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at hub
    have hu0 : 0 < u := by linarith [hub.1]
    have h2000 := abs_deriv_phi_le (49 * x / u)
    have hd0 : 0 < 49 / u := by positivity
    have heta0 : 0 ≤ |LeanLab.Helfgott2013.EtaTwo.etaTwo u| := abs_nonneg _
    have hkey : |LeanLab.Helfgott2013.EtaTwo.etaTwo u| *
        (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u)| * (49 / u)) ≤
        |LeanLab.Helfgott2013.EtaTwo.etaTwo u| * (2000 * (49 / u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2000 hd0.le) heta0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, abs_mul, abs_mul, abs_of_pos hd0]
    exact div_le_div_of_nonneg_right hkey hu0.le
  have hdiff : ∀ᵐ u ∂volume, u ∈ Ι (1 / 4 : ℝ) 1 → ∀ x ∈ Set.Ioo (s / 2) (2 * s),
      HasDerivAt (fun x : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) / u)
      (LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) * (49 / u)) / u) x := by
    refine Filter.Eventually.of_forall fun u hu x hx => ?_
    have hub := hu
    rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at hub
    have hu0 : 0 < u := by linarith [hub.1]
    have hune : u ≠ 0 := ne_of_gt hu0
    exact (hasDerivAt_phi_div u x hune).const_mul
      (LeanLab.Helfgott2013.EtaTwo.etaTwo u) |>.div_const u
  obtain ⟨-, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (1 / 4 : ℝ)) (b := 1) (μ := volume)
    (F := fun x u => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) / u)
    (F' := fun x u => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / u) * (49 / u)) / u)
    (x₀ := s) (s := Set.Ioo (s / 2) (2 * s))
    (bound := fun u => |LeanLab.Helfgott2013.EtaTwo.etaTwo u| * (2000 * (49 / u)) / u)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall hmeas1) hF'int hmeas2 hbd hboundint hdiff
  have hev : LeanLab.Ternary.Task580.starWeight =ᶠ[𝓝 s]
      fun t => ∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u := by
    filter_upwards [Ioo_mem_nhds (show s / 2 < s by linarith) (show s < 2 * s by linarith)]
      with t ht
    exact starWeight_eq_integral t (by linarith [ht.1])
  exact hd.congr_of_eventuallyEq hev

#print axioms hasDerivAt_starWeight

/-! ### The antiderivative of `phi (A / .) / .` -/

private theorem phi_div_exp {A u : ℝ} (hu : u ≠ 0) :
    Real.exp (-(A ^ 2) / (2 * u ^ 2)) * (A ^ 2 / u ^ 3) =
      LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u := by
  set E := Real.exp (-(A ^ 2) / (2 * u ^ 2)) with hE
  have hexp : -((A / u) ^ 2) / 2 = -(A ^ 2) / (2 * u ^ 2) := by
    rw [div_pow]
    field_simp
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  rw [hexp, ← hE, div_pow]
  field_simp

#print axioms phi_div_exp

private theorem hasDerivAt_exp_quad {A : ℝ} {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.exp (-(A ^ 2) / (2 * u ^ 2)))
      (Real.exp (-(A ^ 2) / (2 * u ^ 2)) * (A ^ 2 / u ^ 3)) u := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hinv := (hasDerivAt_pow 2 u).inv hu2
  have h3 := hinv.const_mul (-(A ^ 2) / 2)
  have hfun : (fun y : ℝ => (-(A ^ 2) / 2) * (fun x : ℝ => x ^ 2)⁻¹ y) =
      fun y : ℝ => -(A ^ 2) / (2 * y ^ 2) := by
    funext v
    simp only [Pi.inv_apply]
    field_simp
  rw [hfun] at h3
  have hderiv : (-(A ^ 2) / 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) = A ^ 2 / u ^ 3 := by
    push_cast
    field_simp
  exact (h3.congr_deriv hderiv).exp

#print axioms hasDerivAt_exp_quad

private theorem psi_hasDerivAt {A : ℝ} {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.exp (-(A ^ 2) / (2 * u ^ 2)))
      (LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u) u := by
  refine (hasDerivAt_exp_quad (A := A) hu).congr_deriv ?_
  exact phi_div_exp hu

#print axioms psi_hasDerivAt

private theorem psi_integral_sub {A : ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u) =
      Real.exp (-(A ^ 2) / (2 * b ^ 2)) - Real.exp (-(A ^ 2) / (2 * a ^ 2)) := by
  have hpos : ∀ u ∈ Set.Icc a b, (0 : ℝ) < u := fun u hu => lt_of_lt_of_le ha hu.1
  have hcont : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u)
      (Set.Icc a b) := by
    refine (continuous_phi.comp_continuousOn ?_).div continuousOn_id ?_
    · exact continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (hpos u hu))
    · intro u hu; exact ne_of_gt (hpos u hu)
  have hint : IntervalIntegrable
      (fun u : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => Real.exp (-(A ^ 2) / (2 * u ^ 2)))
        (LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact psi_hasDerivAt (ne_of_gt (hpos u hu))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

#print axioms psi_integral_sub

/-! ### Derivatives of `etaTwo` on its two logarithmic branches -/

private theorem etaTwo_hasDerivAt_left {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) :
    HasDerivAt LeanLab.Helfgott2013.EtaTwo.etaTwo (4 / u) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hev : LeanLab.Helfgott2013.EtaTwo.etaTwo =ᶠ[𝓝 u]
      fun t : ℝ => 4 * (Real.log t + 2 * Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    rw [LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support
      ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp only [if_pos (le_of_lt ht.2)]
  have hd : HasDerivAt (fun t : ℝ => 4 * (Real.log t + 2 * Real.log 2)) (4 / u) u := by
    have h := ((Real.hasDerivAt_log (ne_of_gt hu0)).add_const (2 * Real.log 2)).const_mul 4
    refine h.congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq hev

#print axioms etaTwo_hasDerivAt_left

private theorem etaTwo_hasDerivAt_right {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt LeanLab.Helfgott2013.EtaTwo.etaTwo (-4 / u) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hlt : u ≤ 1 / 2 → False := by intro h; linarith [hu.1]
  have hev : LeanLab.Helfgott2013.EtaTwo.etaTwo =ᶠ[𝓝 u]
      fun t : ℝ => -4 * Real.log t := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    rw [LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support
      ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [if_neg (show ¬(t ≤ 1 / 2) from by intro h; linarith [h, ht.1])]
  have hd : HasDerivAt (fun t : ℝ => -4 * Real.log t) (-4 / u) u := by
    have h := (Real.hasDerivAt_log (ne_of_gt hu0)).const_mul (-4)
    refine h.congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq hev

#print axioms etaTwo_hasDerivAt_right

private theorem etaTwo_quarter : LeanLab.Helfgott2013.EtaTwo.etaTwo (1 / 4) = 0 := by
  rw [LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support ⟨le_refl _, by norm_num⟩]
  have h : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  simp only [if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2), h]
  ring

#print axioms etaTwo_quarter

private theorem etaTwo_one : LeanLab.Helfgott2013.EtaTwo.etaTwo 1 = 0 := by
  rw [LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support ⟨by norm_num, le_refl _⟩]
  simp only [if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2), Real.log_one]
  ring

#print axioms etaTwo_one

private theorem hasDerivAt_phi_au {A u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (A / u))
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (-(A) / u ^ 2)) u := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hinv := (hasDerivAt_pow 2 u).inv hu2
  -- hinv : HasDerivAt (fun u => (u^2)⁻¹) (-(2*u)/(u^2)^2) u
  have hlin : HasDerivAt (fun y : ℝ => (A ^ 2) * (y ^ 2)⁻¹)
      ((A ^ 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)) u := hinv.const_mul _
  have hexp2 : HasDerivAt (fun y : ℝ => Real.exp (-(A ^ 2 / 2) * (y ^ 2)⁻¹))
      (Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) *
        (-(A ^ 2 / 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2))) u :=
    (hinv.const_mul (-(A ^ 2 / 2))).exp
  have hprod : HasDerivAt (fun y : ℝ => (A ^ 2) * (y ^ 2)⁻¹ *
      Real.exp (-(A ^ 2 / 2) * (y ^ 2)⁻¹))
      ((A ^ 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) *
          Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) +
        (A ^ 2) * (u ^ 2)⁻¹ *
          (Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) *
            (-(A ^ 2 / 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)))) u :=
    hlin.mul hexp2
  have hfun : (fun y : ℝ => (A ^ 2) * (y ^ 2)⁻¹ *
      Real.exp (-(A ^ 2 / 2) * (y ^ 2)⁻¹)) =
      fun y : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (A / y) := by
    funext v
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    have hexp : -((A / v) ^ 2) / 2 = -(A ^ 2 / 2) * (v ^ 2)⁻¹ := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hexp, div_pow, div_eq_mul_inv, div_eq_mul_inv]
  have hderiv : ((A ^ 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) *
          Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) +
        (A ^ 2) * (u ^ 2)⁻¹ *
          (Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) *
            (-(A ^ 2 / 2) * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2))))
      = deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (-(A) / u ^ 2) := by
    set E := Real.exp (-(A ^ 2 / 2) * (u ^ 2)⁻¹) with hE
    have hexp : -((A / u) ^ 2) / 2 = -(A ^ 2 / 2) * (u ^ 2)⁻¹ := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [deriv_phi, hexp, ← hE]
    push_cast
    field_simp <;> ring
  rw [hfun] at hprod
  exact hprod.congr_deriv hderiv

#print axioms hasDerivAt_phi_au

private theorem ibp_half {A a b c : ℝ} (hA : 0 < A) (ha4 : 1 / 4 ≤ a) (hb : b ≤ 1)
    (hab : a < b)
    (hw : ∀ u ∈ Set.Ioo a b, HasDerivAt LeanLab.Helfgott2013.EtaTwo.etaTwo (c / u) u) :
    (∫ u in a..b, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (A / u ^ 2))) =
      LeanLab.Helfgott2013.EtaTwo.etaTwo a * LeanLab.Helfgott2013.GaussianL2.phi (A / a) -
        LeanLab.Helfgott2013.EtaTwo.etaTwo b * LeanLab.Helfgott2013.GaussianL2.phi (A / b) +
        ∫ u in a..b, (c / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u) := by
  have hpos : ∀ u ∈ Set.Icc a b, (0 : ℝ) < u := fun u hu => by linarith [hu.1, ha4]
  have hsol : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu => ne_of_gt (hpos u hu)
  have hid : ContinuousOn (fun u : ℝ => u) (Set.Icc a b) := continuousOn_id
  have hAu : ContinuousOn (fun u : ℝ => A / u) (Set.Icc a b) :=
    continuousOn_const.div hid hsol
  have h2 : ContinuousOn (fun u : ℝ => u ^ 2) (Set.Icc a b) := hid.pow 2
  have h2sol : ∀ u ∈ Set.Icc a b, u ^ 2 ≠ 0 := fun u hu => pow_ne_zero 2 (hsol u hu)
  have hinv' : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.Icc a b) :=
    continuousOn_const.div hid hsol
  have hcs : ContinuousOn (fun u : ℝ => c / u) (Set.Icc a b) :=
    continuousOn_const.div hid hsol
  have hA2 : ContinuousOn (fun u : ℝ => A / u ^ 2) (Set.Icc a b) :=
    continuousOn_const.div h2 h2sol
  have hphiAu : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (A / u))
      (Set.Icc a b) := continuous_phi.comp_continuousOn hAu
  have hdphi : ContinuousOn (fun u : ℝ => deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u))
      (Set.Icc a b) := continuous_deriv_phi.comp_continuousOn hAu
  have heta : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u)
      (Set.Icc a b) := LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mono (by
        intro u hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hcontg : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      LeanLab.Helfgott2013.GaussianL2.phi (A / u)) (Set.Icc a b) := heta.mul hphiAu
  have hcontA : ContinuousOn (fun u : ℝ => (c / u) *
      LeanLab.Helfgott2013.GaussianL2.phi (A / u)) (Set.Icc a b) := hcs.mul hphiAu
  have hcontB : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (A / u ^ 2))) (Set.Icc a b) :=
    heta.mul (hdphi.mul hA2)
  have hintA : IntervalIntegrable (fun u : ℝ => (c / u) *
      LeanLab.Helfgott2013.GaussianL2.phi (A / u)) volume a b :=
    hcontA.intervalIntegrable_of_Icc hab.le
  have hintB : IntervalIntegrable (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (A / u ^ 2))) volume a b :=
    hcontB.intervalIntegrable_of_Icc hab.le
  have hcontD : ContinuousOn (fun u : ℝ => (c / u) *
        LeanLab.Helfgott2013.GaussianL2.phi (A / u) -
      LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (A / u ^ 2))) (Set.Icc a b) :=
    hcontA.sub hcontB
  have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt
      (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (A / u))
      ((c / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u) -
        LeanLab.Helfgott2013.EtaTwo.etaTwo u *
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (A / u) * (A / u ^ 2))) u := by
    intro u hu
    refine ((hw u hu).mul (hasDerivAt_phi_au (hsol u ⟨hu.1.le, hu.2.le⟩))).congr_deriv ?_
    ring
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcontg hderiv
    (hcontD.intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_sub hintA hintB] at hmain
  linarith

#print axioms ibp_half

private theorem exp_arg_half : ∀ A : ℝ, -(A ^ 2) / (2 * (1 / 2 : ℝ) ^ 2) = -(2 * A ^ 2) := by
  intro A
  rw [show (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 by norm_num]
  field_simp

private theorem exp_arg_quarter : ∀ A : ℝ, -(A ^ 2) / (2 * (1 / 4 : ℝ) ^ 2) = -(8 * A ^ 2) := by
  intro A
  rw [show (2 : ℝ) * (1 / 4) ^ 2 = 1 / 8 by norm_num]
  field_simp <;> ring

private theorem exp_arg_one : ∀ A : ℝ, -(A ^ 2) / (2 * (1 : ℝ) ^ 2) = -(A ^ 2 / 2) := by
  intro A
  norm_num
  ring

#print axioms exp_arg_half

private theorem cf_left {A : ℝ} (hA : 0 < A) :
    (∫ u in (1 / 4 : ℝ)..(1 / 2),
        (4 / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u)) =
      4 * (Real.exp (-(2 * A ^ 2)) - Real.exp (-(8 * A ^ 2))) := by
  have hcf : (∫ u in (1 / 4 : ℝ)..(1 / 2),
        (4 / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u)) =
      4 * ∫ u in (1 / 4 : ℝ)..(1 / 2),
        LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    field_simp <;> ring
  rw [hcf, psi_integral_sub (A := A) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    exp_arg_half, exp_arg_quarter]

#print axioms cf_left

private theorem cf_right {A : ℝ} (hA : 0 < A) :
    (∫ u in (1 / 2 : ℝ)..1,
        (-4 / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u)) =
      -4 * (Real.exp (-(A ^ 2 / 2)) - Real.exp (-(2 * A ^ 2))) := by
  have hcf : (∫ u in (1 / 2 : ℝ)..1,
        (-4 / u) * LeanLab.Helfgott2013.GaussianL2.phi (A / u)) =
      -4 * ∫ u in (1 / 2 : ℝ)..1,
        LeanLab.Helfgott2013.GaussianL2.phi (A / u) / u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    field_simp <;> ring
  rw [hcf, psi_integral_sub (A := A) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    exp_arg_one, exp_arg_half]

#print axioms cf_right

set_option maxHeartbeats 1000000 in
private theorem starWeight_deriv_closed {s : ℝ} (hs : 0 < s) :
    deriv LeanLab.Ternary.Task580.starWeight s =
      (4 / s) * (2 * Real.exp (-(2 * (49 * s) ^ 2)) - Real.exp (-(8 * (49 * s) ^ 2)) -
        Real.exp (-((49 * s) ^ 2) / 2)) := by
  have hA : 0 < 49 * s := by positivity
  have hd := (hasDerivAt_starWeight hs).deriv
  have hcongr : (∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 / u)) / u)
      = (1 / s) * ∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * ((49 * s) / u ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    field_simp <;> ring
  rw [hd, hcongr]
  have hi1 : IntervalIntegrable (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 * s / u ^ 2)))
      volume (1 / 4) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mono ?_ |> fun h => h.mul ?_
    · intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine (continuous_deriv_phi.comp_continuousOn ?_).mul ?_
      · exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.1])
      · exact continuousOn_const.div (continuousOn_id.pow 2)
          (fun u hu => pow_ne_zero 2 (by linarith [hu.1] : (0:ℝ) < u).ne')
  have hi2 : IntervalIntegrable (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 * s / u ^ 2)))
      volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mono ?_ |> fun h => h.mul ?_
    · intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine (continuous_deriv_phi.comp_continuousOn ?_).mul ?_
      · exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.1])
      · exact continuousOn_const.div (continuousOn_id.pow 2)
          (fun u hu => pow_ne_zero 2 (by linarith [hu.1] : (0:ℝ) < u).ne')
  have hsum : (∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
      (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 * s / u ^ 2))) =
      (∫ u in (1 / 4 : ℝ)..(1 / 2), LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 * s / u ^ 2))) +
      ∫ u in (1 / 2 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / u) * (49 * s / u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hL := ibp_half (A := 49 * s) (a := 1 / 4) (b := 1 / 2) (c := 4) hA
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => etaTwo_hasDerivAt_left hu)
  have hR := ibp_half (A := 49 * s) (a := 1 / 2) (b := 1) (c := -4) hA
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => etaTwo_hasDerivAt_right hu)
  have e1 : LeanLab.Helfgott2013.GaussianL2.phi ((49 * s) / (1 / 2)) =
      LeanLab.Helfgott2013.GaussianL2.phi (98 * s) := by
    congr 1
    field_simp
    ring
  have e2 : LeanLab.Helfgott2013.GaussianL2.phi ((49 * s) / (1 / 4)) =
      LeanLab.Helfgott2013.GaussianL2.phi (196 * s) := by
    congr 1
    field_simp
    ring
  have e3 : LeanLab.Helfgott2013.GaussianL2.phi ((49 * s) / 1) =
      LeanLab.Helfgott2013.GaussianL2.phi (49 * s) := by
    congr 1
    ring
  rw [hsum, hL, hR, etaTwo_quarter, etaTwo_one, cf_left hA, cf_right hA, e1, e2, e3]
  field_simp <;> ring

#print axioms starWeight_deriv_closed

/-! ### Behaviour at nonpositive arguments -/

private theorem starWeight_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    LeanLab.Ternary.Task580.starWeight t = 0 := by
  unfold LeanLab.Ternary.Task580.starWeight LeanLab.HelfgottArcs.mconv
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
  intro y hy
  have hy0 : (0 : ℝ) < y := hy
  have hz : ¬ (0 < 49 * t / y) := by
    have h1 : 49 * t ≤ 0 := by nlinarith
    have h2 : 49 * t / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hy0.le
    linarith
  rw [LeanLab.HelfgottArcs.etaT2, if_neg hz]
  ring

#print axioms starWeight_of_nonpos

private theorem deriv_starWeight_of_neg {s : ℝ} (hs : s < 0) :
    deriv LeanLab.Ternary.Task580.starWeight s = 0 := by
  have hev : LeanLab.Ternary.Task580.starWeight =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact starWeight_of_nonpos ht.le
  rw [hev.deriv_eq]
  simp

#print axioms deriv_starWeight_of_neg

private theorem abs_phi_le_sq (z : ℝ) :
    |LeanLab.Helfgott2013.GaussianL2.phi z| ≤ z ^ 2 := by
  have hnn : 0 ≤ LeanLab.Helfgott2013.GaussianL2.phi z := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    positivity
  rw [abs_of_nonneg hnn]
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]
  nlinarith [sq_nonneg z]

#print axioms abs_phi_le_sq

private theorem etaTwo_le_three {u : ℝ} :
    LeanLab.Helfgott2013.EtaTwo.etaTwo u ≤ 3 := by
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h : LeanLab.Helfgott2013.EtaTwo.etaTwo u ≤ 4 * Real.log 2 := by
    unfold LeanLab.Helfgott2013.EtaTwo.etaTwo
    split_ifs with hpos
    · have : max (Real.log 2 - |Real.log (2 * u)|) 0 ≤ Real.log 2 :=
        max_le (by have := abs_nonneg (Real.log (2 * u)); linarith) hl2.le
      nlinarith
    · linarith
  linarith

#print axioms etaTwo_le_three

private theorem starWeight_abs_le_sq {t : ℝ} :
    |LeanLab.Ternary.Task580.starWeight t| ≤ 400000 * t ^ 2 := by
  have hu0 : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 1, (0 : ℝ) < u := fun u hu => by linarith [hu.1]
  by_cases ht : 0 < t
  · have hcont : ContinuousOn (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u) (Set.Icc (1 / 4 : ℝ) 1) := by
      refine (LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mul
        (continuous_phi.comp_continuousOn ?_)).div continuousOn_id
        (fun u hu => (hu0 u hu).ne')
      exact continuousOn_const.div continuousOn_id (fun u hu => (hu0 u hu).ne')
    have hi : IntervalIntegrable (fun u : ℝ => LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u) volume (1 / 4) 1 :=
      hcont.intervalIntegrable_of_Icc (by norm_num)
    have habs : |∫ u in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u| ≤
        ∫ u in (1 / 4 : ℝ)..1, |LeanLab.Helfgott2013.EtaTwo.etaTwo u *
          LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u| :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num)
    have hi2 : IntervalIntegrable (fun u : ℝ => |LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u|) volume (1 / 4) 1 :=
      hcont.abs.intervalIntegrable_of_Icc (by norm_num)
    have hcont3 : ContinuousOn (fun u : ℝ => 7203 * t ^ 2 / u ^ 3) (Set.Icc (1 / 4 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_id.pow 3)
        (fun u hu => pow_ne_zero 3 (hu0 u hu).ne')
    have hi3 : IntervalIntegrable (fun u : ℝ => 7203 * t ^ 2 / u ^ 3) volume (1 / 4) 1 :=
      hcont3.intervalIntegrable_of_Icc (by norm_num)
    have heta_nn : ∀ u : ℝ, 0 ≤ LeanLab.Helfgott2013.EtaTwo.etaTwo u := by
      intro u
      unfold LeanLab.Helfgott2013.EtaTwo.etaTwo
      split_ifs with h
      · nlinarith [le_max_right (Real.log 2 - |Real.log (2 * u)|) (0 : ℝ)]
      · norm_num
    have hmono : (∫ u in (1 / 4 : ℝ)..1, |LeanLab.Helfgott2013.EtaTwo.etaTwo u *
        LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) / u|) ≤
        ∫ u in (1 / 4 : ℝ)..1, 7203 * t ^ 2 / u ^ 3 := by
      refine intervalIntegral.integral_mono_on (by norm_num) hi2 hi3 ?_
      intro u hu
      have hu' : (0 : ℝ) < u := hu0 u hu
      have hP : 0 ≤ LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) := by
        unfold LeanLab.Helfgott2013.GaussianL2.phi
        positivity
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (heta_nn u) hP) hu'.le)]
      have hT : LeanLab.Helfgott2013.EtaTwo.etaTwo u ≤ 3 := etaTwo_le_three
      have h2 := abs_phi_le_sq (49 * t / u)
      rw [abs_of_nonneg hP] at h2
      have hsq : (49 * t / u) ^ 2 = 2401 * t ^ 2 / u ^ 2 := by
        rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hsq] at h2
      rw [div_le_div_iff₀ hu' (pow_pos hu' 3)]
      have hm1 : LeanLab.Helfgott2013.EtaTwo.etaTwo u *
          LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u) ≤ 3 * (2401 * t ^ 2 / u ^ 2) :=
        mul_le_mul hT h2 hP (by norm_num)
      have hm2 : (LeanLab.Helfgott2013.EtaTwo.etaTwo u *
          LeanLab.Helfgott2013.GaussianL2.phi (49 * t / u)) * u ^ 3 ≤
          (3 * (2401 * t ^ 2 / u ^ 2)) * u ^ 3 :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      have heq : (3 * (2401 * t ^ 2 / u ^ 2)) * u ^ 3 = 7203 * t ^ 2 * u := by
        rw [div_eq_mul_inv]
        field_simp
        ring
      linarith [hm2, heq]
    have hcube : (∫ u in (1 / 4 : ℝ)..1, (1 : ℝ) / u ^ 3) ≤ 48 := by
      have hc : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 1, (1 : ℝ) / u ^ 3 ≤ 64 := by
        intro u hu
        have hu' : (0 : ℝ) < u := by linarith [hu.1]
        rw [div_le_iff₀ (pow_pos hu' 3)]
        have h4 : ((1 : ℝ) / 4) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu.1 3
        norm_num at h4
        linarith
      have hi4 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 3) volume (1 / 4) 1 :=
        (continuousOn_const.div (continuousOn_id.pow 3)
          (fun u hu => pow_ne_zero 3 (hu0 u hu).ne')).intervalIntegrable_of_Icc (by norm_num)
      have hconst : (∫ u in (1 / 4 : ℝ)..1, (64 : ℝ)) = 48 := by
        rw [intervalIntegral.integral_const]
        norm_num
      have := intervalIntegral.integral_mono_on (a := (1 / 4 : ℝ)) (b := 1) (by norm_num) hi4
        intervalIntegrable_const hc
      rw [hconst] at this
      exact this
    have hval : (∫ u in (1 / 4 : ℝ)..1, 7203 * t ^ 2 / u ^ 3) ≤ 400000 * t ^ 2 := by
      have hstep : (∫ u in (1 / 4 : ℝ)..1, 7203 * t ^ 2 / u ^ 3) =
          7203 * t ^ 2 * ∫ u in (1 / 4 : ℝ)..1, (1 : ℝ) / u ^ 3 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        ring
      rw [hstep]
      nlinarith [hcube, sq_nonneg t]
    rw [starWeight_eq_integral t ht.le]
    nlinarith [habs, hmono, hval]
  · rw [starWeight_of_nonpos (not_lt.mp ht)]
    rw [abs_zero]
    positivity

#print axioms starWeight_abs_le_sq

/-! ### Gaussian decay of the derivative, via the closed form -/

private theorem exp_arg_norm {s : ℝ} :
    -(2 * (49 * s) ^ 2) ≤ -((49 * s) ^ 2 / 2) ∧
      -(8 * (49 * s) ^ 2) ≤ -((49 * s) ^ 2 / 2) := by
  constructor <;> nlinarith [sq_nonneg (49 * s)]

private theorem abs_h_le (A : ℝ) (hA : 0 ≤ A) :
    |2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(8 * A ^ 2)) - Real.exp (-(A ^ 2) / 2)| ≤
      4 * Real.exp (-(A ^ 2) / 2) := by
  have h1 : Real.exp (-(2 * A ^ 2)) ≤ Real.exp (-(A ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h2 : Real.exp (-(8 * A ^ 2)) ≤ Real.exp (-(A ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : 0 < Real.exp (-(A ^ 2) / 2) := Real.exp_pos _
  have h4 : Real.exp (-(2 * A ^ 2)) > 0 := Real.exp_pos _
  have h5 : Real.exp (-(8 * A ^ 2)) > 0 := Real.exp_pos _
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, h3, h4, h5]

#print axioms abs_h_le

private theorem deriv_starWeight_abs_le {s : ℝ} (hs : 0 < s) :
    |deriv LeanLab.Ternary.Task580.starWeight s| ≤ 16 * Real.exp (-1200.5 * s ^ 2) / s := by
  have he : Real.exp (-(49 * s) ^ 2 / 2) = Real.exp (-1200.5 * s ^ 2) := by
    rw [show -(49 * s) ^ 2 / 2 = -1200.5 * s ^ 2 by ring]
  rw [starWeight_deriv_closed hs, he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / s)]
  have hb : |2 * Real.exp (-(2 * (49 * s) ^ 2)) - Real.exp (-(8 * (49 * s) ^ 2)) -
      Real.exp (-1200.5 * s ^ 2)| ≤ 4 * Real.exp (-1200.5 * s ^ 2) := by
    have h := abs_h_le (49 * s) (by positivity)
    have he2 : Real.exp (-((49 * s) ^ 2) / 2) = Real.exp (-1200.5 * s ^ 2) := by
      rw [show -((49 * s) ^ 2) / 2 = -1200.5 * s ^ 2 by ring]
    rw [he2] at h
    exact h
  calc (4 / s) * |2 * Real.exp (-(2 * (49 * s) ^ 2)) - Real.exp (-(8 * (49 * s) ^ 2)) -
        Real.exp (-1200.5 * s ^ 2)|
      ≤ (4 / s) * (4 * Real.exp (-1200.5 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 16 * Real.exp (-1200.5 * s ^ 2) / s := by
        field_simp
        ring

#print axioms deriv_starWeight_abs_le

private theorem integrableOn_gauss_scale {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * (t / x) ^ 2)) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun s : ℝ => Real.exp (-c * s ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => Real.exp (-c * s ^ 2)) 0
    (inv_pos.mpr hx)).mpr (by simpa using hbase)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [div_eq_mul_inv, mul_comm]

#print axioms integrableOn_gauss_scale

private theorem abel_mass_integrable_aux (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => t * deriv LeanLab.Ternary.Task580.starWeight (t / x) / x)
      (Set.Ioi 0) := by
  have hmain : IntegrableOn (fun t : ℝ => 16 * Real.exp (-1200.5 * (t / x) ^ 2))
      (Set.Ioi 0) := (integrableOn_gauss_scale hx (by norm_num)).const_mul 16
  refine Integrable.mono' hmain ?_ ?_
  · exact (((measurable_id.mul ((measurable_deriv LeanLab.Ternary.Task580.starWeight).comp
      (measurable_id.div_const x))).div_const x)).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hs : 0 < t / x := by positivity
    have hb := deriv_starWeight_abs_le hs
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hx]
    have habs : |deriv LeanLab.Ternary.Task580.starWeight (t / x)| ≤
        16 * Real.exp (-1200.5 * (t / x) ^ 2) / (t / x) := hb
    have hE : 0 < Real.exp (-1200.5 * (t / x) ^ 2) := Real.exp_pos _
    have h1 : (t / x) * |deriv LeanLab.Ternary.Task580.starWeight (t / x)| ≤
        16 * Real.exp (-1200.5 * (t / x) ^ 2) := by
      have h2 : (t / x) * (16 * Real.exp (-1200.5 * (t / x) ^ 2) / (t / x)) =
          16 * Real.exp (-1200.5 * (t / x) ^ 2) := by
        field_simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_left habs hs.le
    have hL : t * |deriv LeanLab.Ternary.Task580.starWeight (t / x)| / x =
        (t / x) * |deriv LeanLab.Ternary.Task580.starWeight (t / x)| := by
      field_simp
    rw [hL]
    exact h1

#print axioms abel_mass_integrable_aux



/-- LEAF: Abel summation, step 1 of the partial summation replacing Helfgott 1312.7748v2
page 59 eq 7.16. MEDIUM. With psi of t the sum of Lambda of n for n at most t, the weighted
prime sum equals minus the integral of psi of t against the derivative of eta star at t over x,
divided by x. Uses that eta star is C1, vanishes for t at most 0 and decays like a Gaussian. -/
theorem abel_sum_identity (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) =
      -∫ t in Set.Ioi (0 : ℝ),
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          deriv Task580.starWeight (t / x) / x := by
  sorry

/-- LEAF: integration by parts for the main term, step 2 of the partial summation replacing
Helfgott 1312.7748v2 page 59 eq 7.16. MEDIUM. x times the mass of eta star equals minus the
integral of t against the derivative of eta star at t over x, divided by x; the boundary terms
vanish since eta star is 0 at 0 and decays like a Gaussian. -/
theorem abel_mass_identity (x : ℝ) (hx : 0 < x) :
    x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t) =
      -∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x := by
  sorry

/-- LEAF: integrability of the main term integrand, step 2 of the partial summation replacing
Helfgott 1312.7748v2 page 59 eq 7.16. EASY. t times the derivative of eta star at t over x is
integrable on the positive axis, by the Gaussian decay of the derivative. -/
theorem abel_mass_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => t * deriv Task580.starWeight (t / x) / x) (Set.Ioi 0) :=
  abel_mass_integrable_aux x hx

/-- The psi sum as a function of t is measurable. -/
theorem measurable_psiSum :
    Measurable (fun t : ℝ =>
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) :=
  (measurable_from_top (f := fun k : ℕ =>
      ∑ n ∈ Finset.range (k + 1), (ArithmeticFunction.vonMangoldt n : ℝ))).comp
    Nat.measurable_floor

/-- Glue: abel_star_bound from the three LEAFs, statement copied verbatim. -/
theorem abel_star_bound_of_leaves (x : ℝ) (hx : 0 < x) (B : ℝ → ℝ)
    (hB : ∀ t, 0 ≤ t →
      |(∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - t| ≤ B t)
    (hint : IntegrableOn (fun t => B t * |deriv Task580.starWeight (t / x)| / x)
      (Set.Ioi 0)) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t)| ≤
      ∫ t in Set.Ioi (0 : ℝ), B t * |deriv Task580.starWeight (t / x)| / x := by
  set P : ℝ → ℝ := fun t =>
    (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) with hP
  set D : ℝ → ℝ := fun t => deriv Task580.starWeight (t / x) with hD
  have hDm : Measurable D :=
    (measurable_deriv Task580.starWeight).comp (measurable_id.div_const x)
  have hC := abel_mass_integrable x hx
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(P t - t) * D t / x‖ ≤ B t * |D t| / x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx]
    gcongr
    exact hB t (le_of_lt ht)
  have hE : IntegrableOn (fun t => (P t - t) * D t / x) (Set.Ioi 0) := by
    refine Integrable.mono' hint ?_ hbound
    exact (((measurable_psiSum.sub measurable_id).mul hDm).div_const x).aestronglyMeasurable
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), P t * D t / x) =
      (∫ t in Set.Ioi (0 : ℝ), (P t - t) * D t / x) +
        ∫ t in Set.Ioi (0 : ℝ), t * D t / x := by
    rw [← integral_add hE hC]
    congr 1; funext t; ring
  rw [abel_sum_identity x hx, abel_mass_identity x hx]
  change |-(∫ t in Set.Ioi (0 : ℝ), P t * D t / x) - -∫ t in Set.Ioi (0 : ℝ), t * D t / x| ≤ _
  rw [hsplit]
  have : -((∫ t in Set.Ioi (0 : ℝ), (P t - t) * D t / x) +
        ∫ t in Set.Ioi (0 : ℝ), t * D t / x) - -∫ t in Set.Ioi (0 : ℝ), t * D t / x =
      -∫ t in Set.Ioi (0 : ℝ), (P t - t) * D t / x := by ring
  rw [this, abs_neg, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hint hbound

/-- LEAF: first moment of the eta star derivative, numerics step of the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, eta star from page 60 eq 7.20. MEDIUM.
The integral over the positive axis of s times the absolute derivative of eta star is finite
and at most 0.1; a Python trapezoid run gives 0.04082. -/
theorem abel_deriv_moment :
    IntegrableOn (fun s => s * |deriv Task580.starWeight s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), s * |deriv Task580.starWeight s|) ≤ 0.1 := by
  sorry

/-- LEAF: sup norm of the eta star derivative, numerics step of the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, eta star from page 60 eq 7.20. MEDIUM.
The derivative of eta star is at most 200 in absolute value; a Python grid gives 149.89. -/
theorem abel_deriv_sup : ∀ s : ℝ, |deriv Task580.starWeight s| ≤ 200 := by
  sorry

/-- e to the 50 lies between 1e19 and 5.2e21, from the nine digit bounds on e. -/
theorem exp50_bounds : (1e19 : ℝ) < Real.exp 50 ∧ Real.exp 50 ≤ 5.2e21 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  constructor
  · calc (1e19 : ℝ) < 2.7182818283 ^ 50 := by norm_num
      _ ≤ Real.exp 1 ^ 50 := by gcongr
  · calc Real.exp 1 ^ 50 ≤ 2.7182818286 ^ 50 := by gcongr
      _ ≤ 5.2e21 := by norm_num

/-- Glue: abel_numerics from the two LEAFs, statement copied verbatim. -/
theorem abel_numerics_of_leaves (x : ℝ) (hx : 4.9e26 ≤ x) :
    IntegrableOn (fun t => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) ≤
      1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
  obtain ⟨hAi, hAle⟩ := abel_deriv_moment
  obtain ⟨hE1, hE2⟩ := exp50_bounds
  have hx0 : 0 < x := by linarith
  set E := Real.exp 50 with hEdef
  set B : ℝ → ℝ := fun t => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ E then 1.93378e-8 * t else 1.1199e-9 * t) with hBdef
  set D : ℝ → ℝ := fun t => |deriv Task580.starWeight (t / x)| with hDdef
  set c : ℝ := (1e19 + 1.93378e-8 * E) * 200 / x with hc
  have hDm : Measurable D :=
    ((measurable_deriv Task580.starWeight).comp (measurable_id.div_const x)).abs
  have hBm : Measurable B := by
    refine Measurable.ite measurableSet_Iic measurable_id ?_
    refine Measurable.ite measurableSet_Iic (measurable_const.mul Real.continuous_sqrt.measurable) ?_
    exact Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  -- main term integrability by scaling
  have hmain : IntegrableOn (fun t => t * D t / x) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun s => s * |deriv Task580.starWeight s|) 0 (inv_pos.mpr hx0)).mpr
      (by simpa using hAi)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hDdef]
    rw [show x⁻¹ * t = t / x by ring]
    ring
  have hmainI : (∫ t in Set.Ioi (0 : ℝ), t * D t / x) =
      x * ∫ s in Set.Ioi (0 : ℝ), s * |deriv Task580.starWeight s| := by
    have h := integral_comp_mul_left_Ioi
      (fun s => s * |deriv Task580.starWeight s|) 0 (inv_pos.mpr hx0)
    simp only [mul_zero, smul_eq_mul, inv_inv] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [hDdef]
    rw [show x⁻¹ * t = t / x by ring]
    ring
  set g : ℝ → ℝ := fun t => 1.1199e-9 * (t * D t / x) + Set.indicator (Set.Iic E) (fun _ => c) t
    with hg
  have hind : IntegrableOn (Set.indicator (Set.Iic E) (fun _ => c)) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hgi : IntegrableOn g (Set.Ioi 0) := (hmain.const_mul _).add hind
  have hDb : ∀ t, D t ≤ 200 := fun t => abel_deriv_sup _
  have hpt : ∀ t, 0 < t → 0 ≤ B t * D t / x ∧ B t * D t / x ≤ g t := by
    intro t ht
    have hD0 : 0 ≤ D t := abs_nonneg _
    have hB0 : 0 ≤ B t := by
      simp only [hBdef]; split_ifs <;> positivity
    refine ⟨by positivity, ?_⟩
    simp only [hg]
    by_cases htE : t ≤ E
    · rw [Set.indicator_of_mem (show t ∈ Set.Iic E from htE)]
      have hBle : B t ≤ 1e19 + 1.93378e-8 * E := by
        simp only [hBdef]
        split_ifs with h1 h2
        · linarith
        · have : Real.sqrt t ≤ t := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
          nlinarith
        · nlinarith
      have h1 : B t * D t / x ≤ (1e19 + 1.93378e-8 * E) * 200 / x := by
        gcongr
        exact hDb t
      have h2 : 0 ≤ 1.1199e-9 * (t * D t / x) := by positivity
      simp only [hc]; linarith
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iic E from htE)]
      have hBe : B t = 1.1199e-9 * t := by
        simp only [hBdef]
        rw [ite_cond_eq_false _ _ (eq_false (by linarith)),
          ite_cond_eq_false _ _ (eq_false (by linarith)), ite_cond_eq_false _ _ (eq_false htE)]
      rw [hBe]; ring_nf; simp
  have hfi : IntegrableOn (fun t => B t * D t / x) (Set.Ioi 0) := by
    refine Integrable.mono' hgi ((hBm.mul hDm).div_const x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h0, h1⟩ := hpt t ht
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  refine ⟨hfi, ?_⟩
  have hle : (∫ t in Set.Ioi (0 : ℝ), B t * D t / x) ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_on hfi hgi measurableSet_Ioi (fun t ht => (hpt t ht).2)
  have hgI : (∫ t in Set.Ioi (0 : ℝ), g t) =
      1.1199e-9 * (x * ∫ s in Set.Ioi (0 : ℝ), s * |deriv Task580.starWeight s|) + E * c := by
    simp only [hg]
    rw [integral_add (hmain.const_mul _) hind, integral_const_mul, hmainI,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setIntegral_const]
    rw [Set.Iic_inter_Ioi]
    simp [Real.volume_Ioc, smul_eq_mul, show (0:ℝ) ≤ E by linarith]
  change (∫ t in Set.Ioi (0 : ℝ), B t * D t / x) ≤ _
  rw [hgI] at hle
  have hc' : E * c ≤ 1e-10 * x := by
    simp only [hc]
    rw [← mul_div_assoc, div_le_iff₀ hx0]
    have : E * ((1e19 + 1.93378e-8 * E) * 200) ≤ 1e-10 * 4.9e26 * 4.9e26 := by
      have hE0 : 0 ≤ E := (Real.exp_pos 50).le
      nlinarith
    nlinarith
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hk]
  have : 1.1199e-9 * (x * ∫ s in Set.Ioi (0 : ℝ), s * |deriv Task580.starWeight s|) ≤
      1.1199e-9 * (x * 0.1) := by gcongr
  rw [le_div_iff₀ (by norm_num)]
  nlinarith
end LeanLab.Ternary.Feed1122Decomp580bP2
