import LeanLab.Pintz2018.MiddleFrequencyTransform853
import LeanLab.Pintz2018.MiddleFrequencyTaylor853

/-!
# Enclosure of the Pintz transform at grid corners

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open MiddleFrequencyArithmetic847

noncomputable def gridPoint (n : ℤ) : ℝ := (n : ℝ) / (grid : ℝ)

private theorem rational_bound (n d : ℤ) (hd : d ≠ 0 := by decide) :
    (n : ℝ) / (d : ℝ) ∈ enclosureInterval (enclose n d) :=
  enclose_fraction (R := ℝ) n d hd

private theorem add_enclosed {a b : Enclosure} {x y : ℝ} (ha : x ∈ enclosureInterval a) (hb : y ∈ enclosureInterval b) :
    x+y ∈ enclosureInterval (plus a b) := (plus_minus_encloses a b x y ha hb).1

private theorem sub_enclosed {a b : Enclosure} {x y : ℝ} (ha : x ∈ enclosureInterval a) (hb : y ∈ enclosureInterval b) :
    x-y ∈ enclosureInterval (minus a b) := (plus_minus_encloses a b x y ha hb).2

private theorem mul_enclosed {a b : Enclosure} {x y : ℝ} (ha : x ∈ enclosureInterval a) (hb : y ∈ enclosureInterval b) :
    x*y ∈ enclosureInterval (times a b) := times_encloses a b x y ha hb

private theorem pow_enclosed {a : Enclosure} {x : ℝ} (ha : x ∈ enclosureInterval a) (n : ℕ) :
    x^n ∈ enclosureInterval (power a n) := power_encloses a x n ha

private theorem neg_enclosed {a : Enclosure} {x : ℝ} (ha : x ∈ enclosureInterval a) :
    -x ∈ enclosureInterval (-a.2, -a.1) := by
  constructor <;> push_cast
  · rw [mul_neg]; exact neg_le_neg ha.2
  · rw [mul_neg]; exact neg_le_neg ha.1

private theorem zpow_inv_formula (z : ℂ) (hz : z ≠ 0) :
    Gc z = 16/15 * z⁻¹ - (8/3) * (z⁻¹)^3 +
      4 * ((z⁻¹)^4 - (z⁻¹)^6 + Complex.exp (-2*z) * (1+z⁻¹)^2 * (z⁻¹)^4) := by
  rw [Gc_formula z hz]
  field_simp [hz]
  ring

private theorem rpow_inv_formula (x : ℝ) (hx : x ≠ 0) :
    GR x = 16/15 * x⁻¹ - (8/3) * (x⁻¹)^3 +
      4 * ((x⁻¹)^4 - (x⁻¹)^6 + Real.exp (-2*x) * (x⁻¹+1)^2 * (x⁻¹)^4) := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hx)
  rw [GR_scaled_formula]
  field_simp [hx]
  ring

private theorem V_zero_inverse (t : ℝ) (ht : t ≠ 0) :
    V 0 t = 8 * ((Real.sin t - t * Real.cos t)^2 * (t⁻¹)^6) := by
  simp only [V, Complex.ofReal_zero, zero_add]
  rw [Gc_imaginary_re t ht]
  field_simp [ht]

private theorem complex_exp_grid (x t : ℝ) :
    Complex.exp (-2 * ((x : ℂ) + (t : ℂ) * Complex.I)) =
      (Real.exp (-2*x) : ℂ) * ((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ) * Complex.I) := by
  have h : (-2 : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) =
      ((-2*x : ℝ) : ℂ) + ((-(2*t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add_mul_I]
  simp [Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

/-- The derivative term in the boundary certificate is given by display 6.2 on the imaginary axis. -/
theorem derivative_axis_formula (t : ℝ) (ht : t ≠ 0) :
    let w := t⁻¹
    (deriv Gc ((t : ℂ) * Complex.I)).re =
      16/15*w^2 + (8*w^4) *
        (1 - (Real.cos (2*t) * (1 - 6*w^2) + Real.sin (2*t) * (3*w^3 - 4*w))) := by
  dsimp only
  let z := (t : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hd := (Gc_hasDerivAt z hz).deriv
  have he : Complex.exp (-2*z) = (Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I := by
    simpa [z] using complex_exp_grid 0 t
  have hi : z⁻¹ = -((t⁻¹ : ℝ) : ℂ) * Complex.I := by
    simp [z, Complex.inv_I, mul_comm, Complex.ofReal_inv]
  have hder :
      deriv Gc z = -16 / 15 * (z⁻¹)^2 + 8 * (z⁻¹)^4 - 16 * (z⁻¹)^5 + 24 * (z⁻¹)^7 -
        (8 * Complex.exp (-2*z)) * (z⁻¹)^4 * (1 + 4*z⁻¹ + 6*(z⁻¹)^2 + 3*(z⁻¹)^3) := by
    rw [hd]
    field_simp [hz]
  change (deriv Gc z).re = _
  rw [hder, he, hi]
  have hI5 : Complex.I ^ 5 = Complex.I := by
    simp
  have hI7 : Complex.I ^ 7 = -Complex.I := by
    simp [Complex.I_pow_three]
  simp only [mul_pow, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.I_sq,
    Complex.I_pow_three, Complex.I_pow_four, hI5, hI7]
  rw [show (-16 / 15 : ℂ) = ((-16/15 : ℝ) : ℂ) by push_cast; norm_num]
  simp only [← Complex.ofReal_ofNat, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

/-- The real-axis branch encloses the exponential and transform in display 6.1. -/
theorem realTerms_encloses (n : ℤ) (hn : n ∈ Set.Icc (-640 : ℤ) 6656) :
    let x := gridPoint n
    Real.exp (-2*x) ∈ enclosureInterval (realTerms n).1 ∧ GR x ∈ enclosureInterval (realTerms n).2 := by
  let x := gridPoint n
  let a := enclose (-n) (16*grid)
  have ha : -x/16 ∈ enclosureInterval a := by
    have harg : ((-n : ℤ) : ℝ) / ((16*grid : ℤ) : ℝ) = -x/16 := by
      simp [x, gridPoint, grid]
      ring
    rw [← harg]
    exact rational_bound (-n) (16*grid)
  have hlu : -(640 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hru : (n : ℝ) ≤ 6656 := by exact_mod_cast hn.2
  have hred : |-x/16| ≤ 1 := by
    rw [abs_le]
    dsimp [x, gridPoint, grid]
    norm_num
    constructor <;> linarith
  let e := (List.range 5).foldl (fun y _ => times y y)
    (plus (polynomial a expCoefficients) taylorError)
  have he : Real.exp (-2*x) ∈ enclosureInterval e := by
    have h := exp_square_fold_encloses (List.range 5) _ _ (exp_taylor_encloses a _ ha hred)
    simpa only [e, List.length_range, show (2 : ℝ)^5 * (-x/16) = -2*x by ring] using h
  by_cases h0 : n = 0
  · subst n
    refine ⟨he, ?_⟩
    change GR (gridPoint 0) ∈ enclosureInterval (enclose 8 9)
    rw [show gridPoint 0 = 0 by simp [gridPoint], GR_zero]
    simpa only [Int.cast_ofNat] using rational_bound 8 9
  · have hx : x ≠ 0 := by
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      exact div_ne_zero hnz (by norm_num [grid])
    have hw : x⁻¹ ∈ enclosureInterval (enclose grid n) := by
      simpa only [x, gridPoint, inv_div] using rational_bound grid n h0
    have p := sub_enclosed (mul_enclosed (rational_bound 16 15) hw)
      (mul_enclosed (rational_bound 8 3) (pow_enclosed hw 3))
    have h₁ : (1 : ℝ) ∈ enclosureInterval (enclose 1 1) := by simpa using rational_bound 1 1
    have q := mul_enclosed (mul_enclosed he (pow_enclosed (add_enclosed hw h₁) 2))
      (pow_enclosed hw 4)
    have h₄ : (4 : ℝ) ∈ enclosureInterval (enclose 4 1) := by simpa using rational_bound 4 1
    have hr := add_enclosed p
      (mul_enclosed h₄ (add_enclosed (sub_enclosed (pow_enclosed hw 4) (pow_enclosed hw 6)) q))
    simp only [Int.cast_ofNat] at hr
    rw [← rpow_inv_formula x hx] at hr
    simpa only [realTerms, ite_eq_right h0, e, a] using And.intro he hr

/-- The frequency branch encloses the two trigonometric values and both axis terms. -/
theorem frequencyTerms_encloses (n : ℤ) (hn : n ∈ Set.Icc (768 : ℤ) 4096) :
    let t := gridPoint n
    Real.cos (2*t) ∈ enclosureInterval (frequencyTerms n).1 ∧
    Real.sin (2*t) ∈ enclosureInterval (frequencyTerms n).2.1 ∧
    V 0 t ∈ enclosureInterval (frequencyTerms n).2.2.1 ∧
    (deriv Gc ((t : ℂ) * Complex.I)).re ∈ enclosureInterval (frequencyTerms n).2.2.2 := by
  let t := gridPoint n
  have hlo : (768 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hhi : (n : ℝ) ≤ 4096 := by exact_mod_cast hn.2
  let a := enclose n (16*grid)
  have ha : t/16 ∈ enclosureInterval a := by
    have harg : (n : ℝ) / ((16*grid : ℤ) : ℝ) = t/16 := by
      simp [t, gridPoint, grid]
      ring
    rw [← harg]
    exact rational_bound n (16*grid)
  have hsmall : |t/16| ≤ 1 := by
    rw [abs_le]
    dsimp [t, gridPoint, grid]
    norm_num
    constructor <;> linarith
  have h := trig_taylor_encloses a _ ha hsmall
  let small := (plus (polynomial (power a 2) (trigCoefficients 0)) taylorError,
    plus (times a (polynomial (power a 2) (trigCoefficients 1))) taylorError)
  let full := (List.range 4).foldl (fun pair _ => doubleAngle pair) small
  have hfull : Real.cos t ∈ enclosureInterval full.1 ∧ Real.sin t ∈ enclosureInterval full.2 := by
    simpa only [full, List.length_range, show (2 : ℝ)^4 * (t/16) = t by ring] using
      trig_double_fold_encloses (List.range 4) small _ h.1 h.2
  have hc2 : Real.cos (2*t) ∈ enclosureInterval (doubleAngle full).1 := by
    rw [two_mul, Real.cos_add]
    exact (doubleAngle_encloses full.1 full.2 _ _ hfull.1 hfull.2).1
  have hs2 : Real.sin (2*t) ∈ enclosureInterval (doubleAngle full).2 := by
    rw [Real.sin_two_mul, mul_assoc, mul_comm (Real.sin t) (Real.cos t)]
    exact (doubleAngle_encloses full.1 full.2 _ _ hfull.1 hfull.2).2
  have hnz : n ≠ 0 := by
    have hnlo := hn.1
    omega
  have ht : t ≠ 0 := div_ne_zero (by exact_mod_cast hnz) (by norm_num [grid])
  have hw : t⁻¹ ∈ enclosureInterval (enclose grid n) := by simpa only [t, gridPoint, inv_div] using rational_bound grid n hnz
  have htEncl : t ∈ enclosureInterval (enclose n grid) := rational_bound n grid
  have h₈ : (8 : ℝ) ∈ enclosureInterval (enclose 8 1) := by simpa using rational_bound 8 1
  have hg₀ := mul_enclosed h₈ (mul_enclosed
    (pow_enclosed (sub_enclosed hfull.2 (mul_enclosed htEncl hfull.1)) 2) (pow_enclosed hw 6))
  rw [← V_zero_inverse t ht] at hg₀
  have h₁ : (1 : ℝ) ∈ enclosureInterval (enclose 1 1) := by simpa using rational_bound 1 1
  have h₃ : (3 : ℝ) ∈ enclosureInterval (enclose 3 1) := by simpa using rational_bound 3 1
  have h₄ : (4 : ℝ) ∈ enclosureInterval (enclose 4 1) := by simpa using rational_bound 4 1
  have h₆ : (6 : ℝ) ∈ enclosureInterval (enclose 6 1) := by simpa using rational_bound 6 1
  have p := mul_enclosed hc2 (sub_enclosed h₁ (mul_enclosed h₆ (pow_enclosed hw 2)))
  have q := mul_enclosed hs2 (sub_enclosed (mul_enclosed h₃ (pow_enclosed hw 3)) (mul_enclosed h₄ hw))
  have hd := add_enclosed (mul_enclosed (rational_bound 16 15) (pow_enclosed hw 2))
    (mul_enclosed (mul_enclosed h₈ (pow_enclosed hw 4)) (sub_enclosed h₁ (add_enclosed p q)))
  simp only [Int.cast_ofNat] at hd
  rw [← derivative_axis_formula t ht] at hd
  exact ⟨hc2, hs2, hg₀, hd⟩

/-- The complex numbers enclosed by the two coordinate intervals. -/
private noncomputable abbrev complexEnclosure (p : Enclosure × Enclosure) : Set ℂ :=
  {z | z.re ∈ enclosureInterval p.1 ∧ z.im ∈ enclosureInterval p.2}

private theorem complex_mul_enclosed {a b : Enclosure × Enclosure} {x y : ℂ}
    (ha : x ∈ complexEnclosure a) (hb : y ∈ complexEnclosure b) : x*y ∈ complexEnclosure (complexTimes a b) := by
  simpa only [complexEnclosure, enclosureInterval, Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im] using
    complexTimes_encloses a b (x.re, x.im) (y.re, y.im) ha.1 ha.2 hb.1 hb.2

private theorem inv_grid_encloses (n m : ℤ) (hm : m ∈ Set.Icc (768 : ℤ) 4096) :
    let z : ℂ := (gridPoint n : ℂ) + (gridPoint m : ℂ) * Complex.I
    let d := n*n + m*m
    z⁻¹ ∈ complexEnclosure (enclose (n*grid) d, enclose (-m*grid) d) := by
  have hm₀ : 0 < (m : ℝ) := by
    have h := hm.1
    exact_mod_cast (show 0 < m by omega)
  have hd' : (n : ℝ)*(n : ℝ) + (m : ℝ)*(m : ℝ) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hm₀ hm₀))
  have hd : n*n + m*m ≠ 0 := by exact_mod_cast hd'
  have hden : gridPoint n * gridPoint n + gridPoint m * gridPoint m =
      ((n : ℝ)*(n : ℝ) + (m : ℝ)*(m : ℝ)) / (grid : ℝ)^2 := by
    unfold gridPoint
    ring
  have hg : (grid : ℝ) ≠ 0 := by norm_num [grid]
  have hzRe : ((gridPoint n : ℂ) + (gridPoint m : ℂ)*Complex.I).re = gridPoint n := by simp
  have hzIm : ((gridPoint n : ℂ) + (gridPoint m : ℂ)*Complex.I).im = gridPoint m := by simp
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re, Complex.normSq_apply, hzRe, hzIm, hden]
    have hq : gridPoint n / (((n : ℝ)*(n : ℝ) + (m : ℝ)*(m : ℝ)) / (grid : ℝ)^2) =
        ((n*grid : ℤ) : ℝ) / ((n*n+m*m : ℤ) : ℝ) := by
      unfold gridPoint
      push_cast
      field_simp [hd', hg]
    rw [hq]
    exact rational_bound (n*grid) (n*n+m*m) hd
  · rw [Complex.inv_im, Complex.normSq_apply, hzRe, hzIm, hden]
    have hq : -gridPoint m / (((n : ℝ)*(n : ℝ) + (m : ℝ)*(m : ℝ)) / (grid : ℝ)^2) =
        ((-m*grid : ℤ) : ℝ) / ((n*n+m*m : ℤ) : ℝ) := by
      unfold gridPoint
      push_cast
      field_simp [hd', hg]
    rw [hq]
    exact rational_bound (-m*grid) (n*n+m*m) hd

/-- The checked fixed-point interval encloses the regularized transform at every grid corner. -/
theorem cornerEnclosure_sound (n m : ℤ) (hn : n ∈ Set.Icc (-640 : ℤ) 6656)
    (hm : m ∈ Set.Icc (768 : ℤ) 4096) :
    deflatedTransform (gridPoint n) (gridPoint m) ∈ enclosureInterval (cornerEnclosure n m) := by
  let x := gridPoint n
  let t := gridPoint m
  let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨hc, hs, h0, hd⟩ := frequencyTerms_encloses m hm
  by_cases h : n = 0
  · subst n
    have hr := add_enclosed (mul_enclosed (rational_bound 8 9) hd)
      (mul_enclosed (rational_bound 16 35) h0)
    change deflatedTransform (gridPoint 0) t ∈ enclosureInterval
      (plus (times (enclose 8 9) (frequencyTerms m).2.2.2) (times (enclose 16 35) (frequencyTerms m).2.2.1))
    rw [show gridPoint 0 = 0 by simp [gridPoint], deflatedTransform_zero]
    simpa only [Int.cast_ofNat] using hr
  · have hx : x ≠ 0 := div_ne_zero (by exact_mod_cast h) (by norm_num [grid])
    have hz : z ≠ 0 := by
      intro hz
      apply hx
      simpa [z] using congrArg Complex.re hz
    obtain ⟨he, hg⟩ := realTerms_encloses n hn
    have hv : z⁻¹ ∈ complexEnclosure (enclose (n*grid) (n*n+m*m), enclose (-m*grid) (n*n+m*m)) :=
      inv_grid_encloses n m hm
    have hv2 := complex_mul_enclosed hv hv
    rw [← pow_two z⁻¹] at hv2
    have hv3 := complex_mul_enclosed hv2 hv
    rw [← pow_succ z⁻¹ 2] at hv3
    have hv4 := complex_mul_enclosed hv2 hv2
    rw [← pow_add z⁻¹ 2 2] at hv4
    have hv6 := complex_mul_enclosed hv3 hv3
    rw [← pow_add z⁻¹ 3 3] at hv6
    have h₁ : (1 : ℝ) ∈ enclosureInterval (enclose 1 1) := by simpa using rational_bound 1 1
    have shift := add_enclosed h₁ hv.1
    have shift' : (1 : ℂ)+z⁻¹ ∈ complexEnclosure
      (plus (enclose 1 1) (enclose (n*grid) (n*n+m*m)), enclose (-m*grid) (n*n+m*m)) := by
      exact ⟨by simpa only [Complex.add_re, Complex.one_re] using shift,
        by simpa only [Complex.add_im, Complex.one_im, zero_add] using hv.2⟩
    have trig : (Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I ∈ complexEnclosure
      ((frequencyTerms m).1, (-(frequencyTerms m).2.1.2, -(frequencyTerms m).2.1.1)) := by
      exact ⟨by simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, sub_zero] using hc,
        by simpa only [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
          zero_sub] using neg_enclosed hs⟩
    have hsquare := complex_mul_enclosed shift' shift'
    rw [← pow_two ((1 : ℂ)+z⁻¹)] at hsquare
    have osc := complex_mul_enclosed trig (complex_mul_enclosed hsquare hv4)
    have h₄ : (4 : ℝ) ∈ enclosureInterval (enclose 4 1) := by simpa using rational_bound 4 1
    have hlead := sub_enclosed (mul_enclosed (rational_bound 16 15) hv.1)
      (mul_enclosed (rational_bound 8 3) hv3.1)
    have htail := add_enclosed (sub_enclosed hv4.1 hv6.1) (mul_enclosed he osc.1)
    have hV := add_enclosed hlead (mul_enclosed h₄ htail)
    have hRe : V x t = (16/15) * (z⁻¹).re - (8/3) * ((z⁻¹)^3).re +
      4 * (((z⁻¹)^4).re - ((z⁻¹)^6).re + Real.exp (-2*x) *
        (((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I) * ((1+z⁻¹)^2 * (z⁻¹)^4)).re) := by
      change (Gc z).re = _
      rw [zpow_inv_formula z hz]
      have heq : Complex.exp (-2*z) =
          (Real.exp (-2*x) : ℂ) * ((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I) :=
        complex_exp_grid x t
      rw [heq, show ((Real.exp (-2*x) : ℝ) : ℂ) *
          ((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I) * (1+z⁻¹)^2 * (z⁻¹)^4 =
          (Real.exp (-2*x) : ℂ) *
            (((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ)*Complex.I) * ((1+z⁻¹)^2 * (z⁻¹)^4)) by ring]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Int.cast_ofNat, Nat.reduceAdd] at hV
    rw [← hRe] at hV
    have hr := sub_enclosed (mul_enclosed (rational_bound 8 9) hV) (mul_enclosed hg h0)
    simp only [Int.cast_ofNat] at hr
    rw [← mul_deflatedTransform x t] at hr
    have hInv : x⁻¹ ∈ enclosureInterval (enclose grid n) := by simpa only [x, gridPoint, inv_div] using rational_bound grid n h
    have hAnswer := mul_enclosed hr hInv
    have heq : (x * deflatedTransform x t) * x⁻¹ = deflatedTransform x t := by
      rw [mul_comm x, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    simpa only [cornerEnclosure, ite_eq_right h, heq] using hAnswer

end LeanLab.Pintz2018.MiddleFrequency853
