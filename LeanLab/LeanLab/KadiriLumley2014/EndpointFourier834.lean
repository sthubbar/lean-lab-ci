/-
P0059 arXiv 1407.7902v1, page 5 displays 2.21 and 2.24,
page 10 after Lemma 3.1.
The differential equation for the polynomial in the smoothing transform.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.LegendreIntervals796
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace LeanLab.KadiriLumley2014.Task834

open Polynomial

/-- Page 10 after Lemma 3.1. The shifted Legendre polynomial satisfies
the differential equation in Rodrigues coordinates. -/
private theorem shifted_legendre_ode (m : ℕ) :
    let P := (shiftedLegendre m).map (Int.castRingHom ℝ)
    X * (1 - X) * derivative (derivative P) +
      (1 - 2 * X) * derivative P + C ((m : ℝ) * (m + 1)) * P = 0 := by
  let P := (shiftedLegendre m).map (Int.castRingHom ℝ)
  have hcoeff (k : ℕ) : P.coeff k =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((m + k).choose m : ℝ) := by
    simp [P, coeff_map, coeff_shiftedLegendre]
  have hRec (k : ℕ) :
      ((k : ℝ) + 1) ^ 2 * P.coeff (k + 1) + ((m : ℝ) - k) * (m + k + 1) * P.coeff k = 0 := by
    by_cases hk : k < m
    · have h₁ : ((m.choose (k + 1) : ℝ) * (k + 1)) =
          (m.choose k : ℝ) * ((m : ℝ) - k) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m k)
        push_cast [Nat.cast_sub hk.le] at h
        exact h
      have h₂ : (((m + (k + 1)).choose m : ℝ) * (k + 1)) =
          ((m + k).choose m : ℝ) * (m + k + 1) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq (m + k) m)
        rw [show m + k + 1 - m = k + 1 by omega, Nat.add_assoc] at h
        push_cast at h
        linarith only [h]
      rw [hcoeff, hcoeff, pow_succ]
      linear_combination -(-1 : ℝ) ^ k *
        ((((m + (k + 1)).choose m : ℝ) * (k + 1)) * h₁ +
          ((m.choose k : ℝ) * ((m : ℝ) - k)) * h₂)
    · have h0 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcoeff, hcoeff, h0]
      rcases eq_or_lt_of_le (le_of_not_gt hk) with h | h
      · subst k
        ring
      · rw [Nat.choose_eq_zero_of_lt h]
        ring
  change X * (1 - X) * derivative (derivative P) +
      (1 - 2 * X) * derivative P + C ((m : ℝ) * (m + 1)) * P = 0
  ext k
  have hex :
      X * (1 - X) * derivative (derivative P) + (1 - 2 * X) * derivative P =
        X * derivative (derivative P) - X * (X * derivative (derivative P)) +
          derivative P - C 2 * (X * derivative P) := by
    simp only [map_ofNat]
    ring
  rw [hex]
  rcases k with _ | (_ | k)
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_zero, coeff_derivative]
    have h := hRec 0
    norm_num at h ⊢
    exact h
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul_zero,
      coeff_X_mul, coeff_derivative, Nat.cast_succ, Nat.cast_zero] at *
    have h := hRec 1
    norm_num at h ⊢
    linear_combination h
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul,
      coeff_derivative, Nat.cast_succ]
    have h := hRec (k + 2)
    push_cast at h
    linear_combination h

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The centered exponential at frequency v and coordinate t. -/
private noncomputable abbrev phase (v t : ℝ) : ℂ :=
  Complex.exp ((v : ℂ) * (2 * (t : ℂ) - 1) * I)

/-- The centered Fourier integral of a function on the unit interval. -/
private noncomputable abbrev unitFourier (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, phase v t * f t

/-- Page 5 display 2.24. The centered exponential in the polynomial
transform has norm one at every real argument. -/
private theorem phase_norm (v t : ℝ) : ‖phase v t‖ = 1 := by
  have h : (v : ℂ) * (2 * (t : ℂ) - 1) * I = ((v * (2 * t - 1) : ℝ) : ℂ) * I := by push_cast; ring
  simp [phase, h]

/-- Page 5 display 2.24. Differentiating the centered Fourier integral
multiplies its integrand by the centered coordinate times the imaginary unit. -/
private theorem unit_fourier_hasDerivAt {f : ℝ → ℂ} (hf : Continuous f) (v : ℝ) :
    HasDerivAt (unitFourier f)
      (unitFourier (fun t => ((2 * (t : ℂ) - 1) * I) * f t) v) v := by
  let a (t : ℝ) : ℂ := (2 * (t : ℂ) - 1) * I
  let F (u t : ℝ) := phase u t * f t
  let D (u t : ℝ) := phase u t * (a t * f t)
  have hF (u : ℝ) : Continuous (F u) := by
    dsimp [F]
    fun_prop
  have hD (u : ℝ) : Continuous (D u) := by
    dsimp [D, a]
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := v) (s := univ) (μ := volume)
    (bound := fun t => ‖a t * f t‖) univ_mem
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    ((hF v).intervalIntegrable _ _) (hD v).aestronglyMeasurable ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t _ u _ => by simp [D, phase_norm]
  · exact (show Continuous (fun t => ‖a t * f t‖) by dsimp [a]; fun_prop).intervalIntegrable _ _
  · apply Eventually.of_forall
    intro t _ u _
    have he : HasDerivAt (fun x : ℝ => (x : ℂ) * a t) (a t) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (a t)
    have h := he.cexp.mul_const (f t)
    convert h using 1 <;> simp [F, D, phase, a, mul_assoc]

/-- Page 5 display 2.24. At real frequency v, integrating the
centered exponential once by parts gives the two boundary values. -/
private theorem unit_fourier_parts (p : ℂ[X]) (v : ℝ) :
    (2 * (v : ℂ) * I) * unitFourier (fun t => p.eval t) v =
      p.eval 1 * phase v 1 - p.eval 0 * phase v 0 -
        unitFourier (fun t => p.derivative.eval t) v := by
  let c : ℂ := 2 * (v : ℂ) * I
  let f (t : ℝ) := p.eval (t : ℂ)
  let f' (t : ℝ) := p.derivative.eval (t : ℂ)
  let g (t : ℝ) := phase v t
  let g' (t : ℝ) := c * g t
  have hf : Continuous f := p.continuous.comp Complex.continuous_ofReal
  have hf' : Continuous f' := p.derivative.continuous.comp Complex.continuous_ofReal
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg' : Continuous g' := continuous_const.mul hg
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    simpa [f, f'] using (p.hasDerivAt (t : ℂ)).comp_ofReal
  have hgDeriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).sub_const ((v : ℂ) * I)
    have he := h.cexp
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at he
    have eq : (fun t : ℝ => c * (t : ℂ) - (v : ℂ) * I) =
        fun t : ℝ => (v : ℂ) * (2 * (t : ℂ) - 1) * I := by ext t; ring
    change HasDerivAt (fun t : ℝ => Complex.exp ((fun x : ℝ => c * (x : ℂ) - (v : ℂ) * I) t)) _ t at he
    rw [eq] at he
    rw [show c * (t : ℂ) - (v : ℂ) * I = (v : ℂ) * (2 * (t : ℂ) - 1) * I from congrFun eq t] at he
    simpa only [g, g', mul_comm (phase v t) c] using he
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.continuousOn hg.continuousOn (fun t _ => hd t) (fun t _ => hgDeriv t)
    (hf'.intervalIntegrable 0 1) (hg'.intervalIntegrable 0 1)
  have hmain : (∫ t in (0 : ℝ)..1, f t * g' t) = c * unitFourier f v := by
    simp only [g', g, ← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring
  rw [hmain] at hp
  simpa [f, f', g, c, mul_comm] using hp


/-- Integration against the centered exponential is linear in the polynomial. -/
private noncomputable def unitFourierPoly (v : ℝ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := unitFourier (fun t => p.eval (t : ℂ)) v
  map_add' p q := by
    simp only [unitFourier, eval_add, mul_add]
    rw [intervalIntegral.integral_add] <;>
      exact (by fun_prop : Continuous (fun t : ℝ => phase v t * _)).intervalIntegrable _ _
  map_smul' c p := by
    simp only [unitFourier, smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring

/-- The shifted Legendre polynomial viewed over the complex numbers. -/
private noncomputable abbrev complexLegendre (m : ℕ) : ℂ[X] :=
  Polynomial.map (Int.castRingHom ℂ) (shiftedLegendre m)
/-- The affine coordinate taking the unit interval to the symmetric interval. -/
private noncomputable abbrev centeredCoordinate : ℂ[X] := 2 * X - 1
/-- The polynomial multiplying the derivative in the shifted Legendre equation. -/
private noncomputable abbrev legendreFactor : ℂ[X] := X * (1 - X)

/-- Page 5 display 2.24. The centered Fourier transform and its first
two derivatives satisfy the spherical Bessel equation before normalization. -/
private theorem legendre_fourier_equation (m : ℕ) (v : ℝ) :
    (v : ℂ) ^ 2 * (unitFourierPoly v (complexLegendre m) - unitFourierPoly v (centeredCoordinate ^ 2 * complexLegendre m)) +
      2 * (v : ℂ) * I * unitFourierPoly v (centeredCoordinate * complexLegendre m) =
        (m : ℂ) * (m + 1) * unitFourierPoly v (complexLegendre m) := by
  let p : ℂ[X] := complexLegendre m
  let F := unitFourierPoly v
  let c : ℂ := 2 * (v : ℂ) * I
  have hEq :
      legendreFactor * p.derivative.derivative - centeredCoordinate * p.derivative + C ((m : ℂ) * (m + 1)) * p = 0 := by
    have h := congrArg (Polynomial.map Complex.ofRealHom) (shifted_legendre_ode m)
    have hcast : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_zero,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_map,
      Polynomial.derivative_map, Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, hcast] at h
    dsimp [p]
    simp only [Polynomial.derivative_map]
    convert h using 1
    ring
  have hA : Polynomial.derivative legendreFactor = -centeredCoordinate := by simp [Polynomial.derivative_mul]; ring
  have hOne : 4 * legendreFactor = 1 - centeredCoordinate ^ 2 := by ring
  have hDeriv : (legendreFactor * p.derivative).derivative = -(C ((m : ℂ) * (m + 1)) * p) := by
    rw [Polynomial.derivative_mul, hA]
    linear_combination hEq
  have hDeriv' : (legendreFactor * p).derivative = legendreFactor * p.derivative - centeredCoordinate * p := by
    rw [Polynomial.derivative_mul, hA]
    ring
  have hparts (b : ℂ[X]) : c * F (legendreFactor * b) = -F ((legendreFactor * b).derivative) := by
    have h := unit_fourier_parts (legendreFactor * b) v
    simpa [c, F, unitFourierPoly, eval_mul, eval_sub] using h
  have h1 := hparts p.derivative
  rw [hDeriv, map_neg, neg_neg, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h1
  have h2 := hparts p
  rw [hDeriv', map_sub] at h2
  have h3 : 4 * F (legendreFactor * p) = F p - F (centeredCoordinate ^ 2 * p) := by
    have hscale : (4 : ℂ) • (legendreFactor * p) = (1 - centeredCoordinate ^ 2) * p := by
      rw [smul_eq_C_mul, ← mul_assoc]
      change (4 * legendreFactor) * p = _
      rw [hOne]
    rw [← smul_eq_mul, ← map_smul, hscale, sub_mul, one_mul, map_sub]
  change (v : ℂ) ^ 2 * (F p - F (centeredCoordinate ^ 2 * p)) +
      2 * (v : ℂ) * I * F (centeredCoordinate * p) = (m : ℂ) * (m + 1) * F p
  rw [← h3]
  change (v : ℂ) ^ 2 * (4 * F (legendreFactor * p)) + c * F (centeredCoordinate * p) = _
  have hc : c * c = -4 * (v : ℂ) ^ 2 := by
    calc
      _ = (4 * (v : ℂ) ^ 2) * (I * I) := by dsimp [c]; ring
      _ = _ := by rw [I_mul_I]; ring
  linear_combination h1 - c * h2 + (F (legendreFactor * p)) * hc


/-- Page 5 display 2.24. Differentiate the polynomial integral
in its frequency by multiplying the polynomial by the centered linear term. -/
private theorem unit_fourier_poly_hasDerivAt (p : ℂ[X]) (v : ℝ) :
    HasDerivAt (fun w => unitFourierPoly w p) (I * unitFourierPoly v (centeredCoordinate * p)) v := by
  have he : I * unitFourierPoly v (centeredCoordinate * p) =
      unitFourier (fun t => ((2 * (t : ℂ) - 1) * I) * p.eval (t : ℂ)) v := by
    change I * (∫ t in (0 : ℝ)..1, phase v t * (centeredCoordinate * p).eval (t : ℂ)) = _
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
    ring
  rw [he]
  exact unit_fourier_hasDerivAt (p.continuous.comp Complex.continuous_ofReal) v

/-- Page 5 display 2.24. The polynomial Fourier integral tends to zero
at positive infinity by one integration by parts. -/
private theorem unit_fourier_poly_tendsto_zero (p : ℂ[X]) :
    Tendsto (fun v => unitFourierPoly v p) atTop (𝓝 0) := by
  let M := ‖p.eval 1‖ + ‖p.eval 0‖ + (∫ t in (0 : ℝ)..1, ‖p.derivative.eval (t : ℂ)‖)
  have hm (v : ℝ) : ‖unitFourierPoly v p.derivative‖ ≤
      ∫ t in (0 : ℝ)..1, ‖p.derivative.eval (t : ℂ)‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun t : ℝ => phase v t * p.derivative.eval (t : ℂ))
      (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [unitFourierPoly, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, phase_norm, one_mul] using h
  apply squeeze_zero_norm' (a := fun v : ℝ => (M / 2) * v⁻¹) ?_
    (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (M / 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have hn : ‖(2 * (v : ℂ) * I) * unitFourierPoly v p‖ ≤ M := by
    change ‖(2 * (v : ℂ) * I) * unitFourier (fun t => p.eval t) v‖ ≤ M
    rw [unit_fourier_parts]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hm v))
    simpa only [norm_mul, phase_norm, mul_one] using
      (norm_sub_le (p.eval 1 * phase v 1) (p.eval 0 * phase v 0))
  simp only [norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv, norm_I, mul_one] at hn
  rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity : 0 < 2 * v)]
  norm_num at hn
  nlinarith

/-- The shifted Legendre Fourier integral multiplied by the frequency. -/
private noncomputable abbrev scaledFourier (m : ℕ) (v : ℝ) : ℂ :=
  (v : ℂ) * unitFourierPoly v (complexLegendre m)
/-- The first derivative of the frequency-scaled Fourier integral. -/
private noncomputable abbrev scaledFourierDeriv (m : ℕ) (v : ℝ) : ℂ :=
  unitFourierPoly v (complexLegendre m) + (v : ℂ) * I * unitFourierPoly v (centeredCoordinate * complexLegendre m)

/-- Page 5 display 2.24. The first derivative of the Fourier integral
after multiplication by the frequency. -/
private theorem scaled_fourier_hasDerivAt (m : ℕ) (v : ℝ) :
    HasDerivAt (scaledFourier m) (scaledFourierDeriv m v) v := by
  have hv : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 v := by
    change HasDerivAt Complex.ofRealCLM _ v
    convert Complex.ofRealCLM.hasDerivAt (x := v) using 1
    simp
  have h := hv.mul (unit_fourier_poly_hasDerivAt (complexLegendre m) v)
  change HasDerivAt (scaledFourier m) _ v at h
  convert h using 1
  simp only [one_mul]
  ring

/-- Page 5 display 2.24. The second derivative of the Fourier integral
after multiplication by the frequency has no first derivative term. -/
private theorem scaled_fourier_hasDerivAt_deriv (m : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (scaledFourierDeriv m)
      (-((1 : ℝ) - (m : ℝ) * (m + 1) / v ^ 2) • scaledFourier m v) v := by
  have hx : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 v := by
    change HasDerivAt Complex.ofRealCLM _ v
    convert Complex.ofRealCLM.hasDerivAt (x := v) using 1
    simp
  have h := (unit_fourier_poly_hasDerivAt (complexLegendre m) v).add
    ((hx.mul_const I).mul (unit_fourier_poly_hasDerivAt (centeredCoordinate * complexLegendre m) v))
  change HasDerivAt (scaledFourierDeriv m) _ v at h
  convert h using 1
  simp only [one_mul, Complex.real_smul, ofReal_neg, ofReal_sub, ofReal_div, ofReal_pow,
    ofReal_one, ofReal_mul, ofReal_natCast, ofReal_add]
  have he := legendre_fourier_equation m v
  rw [show centeredCoordinate * (centeredCoordinate * complexLegendre m) = centeredCoordinate ^ 2 * complexLegendre m by ring]
  have hvC : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  field_simp
  linear_combination -he -
    (v : ℂ) ^ 2 * unitFourierPoly v (centeredCoordinate ^ 2 * complexLegendre m) * Complex.I_mul_I


/-- Page 5 display 2.24. For a polynomial the frequency times its
centered Fourier integral is its explicit boundary term plus a vanishing remainder. -/
private theorem scaled_poly_fourier_eq (p : ℂ[X]) (v : ℝ) :
    (v : ℂ) * unitFourierPoly v p =
      (-I / 2) * (p.eval 1 * phase v 1 - p.eval 0 * phase v 0 - unitFourierPoly v p.derivative) := by
  have h : (2 * (v : ℂ) * I) * unitFourierPoly v p =
      p.eval 1 * phase v 1 - p.eval 0 * phase v 0 - unitFourierPoly v p.derivative :=
    unit_fourier_parts p v
  linear_combination ((-I / 2) * h) + (v : ℂ) * unitFourierPoly v p * I_mul_I

/-- The real coefficient of the second-order Fourier equation. -/
private noncomputable abbrev oscillatorCoeff (m : ℕ) (v : ℝ) : ℝ :=
  1 - (m : ℝ) * (m + 1) / v ^ 2
/-- The sum of squared derivative norm and weighted squared amplitude. -/
private noncomputable abbrev oscillatorEnergy (m : ℕ) (v : ℝ) : ℝ :=
  ‖scaledFourierDeriv m v‖ ^ 2 + oscillatorCoeff m v * ‖scaledFourier m v‖ ^ 2

/-- Page 5 display 2.24. The derivative of the Fourier energy is
the derivative of the oscillator coefficient times the squared amplitude. -/
private theorem fourier_energy_hasDerivAt (m : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (oscillatorEnergy m)
      ((2 * (m : ℝ) * (m + 1) / v ^ 3) * ‖scaledFourier m v‖ ^ 2) v := by
  have dQ' := ((hasDerivAt_const v (1 : ℝ)).sub
    ((hasDerivAt_const v ((m : ℝ) * (m + 1))).div ((hasDerivAt_id v).pow 2) (pow_ne_zero _ hv.ne')))
  change HasDerivAt (oscillatorCoeff m) _ v at dQ'
  have dQ : HasDerivAt (oscillatorCoeff m) (2 * (m : ℝ) * (m + 1) / v ^ 3) v := by
    convert dQ' using 1
    simp only [id_eq, Pi.pow_apply, zero_mul, zero_sub, mul_one]
    field_simp
    ring
  have h := (scaled_fourier_hasDerivAt_deriv m hv).norm_sq.add
    (dQ.mul (scaled_fourier_hasDerivAt m v).norm_sq)
  change HasDerivAt (oscillatorEnergy m) _ v at h
  convert h using 1
  simp only [real_inner_smul_right, real_inner_comm (scaledFourierDeriv m v) (scaledFourier m v)]
  ring

/-- Page 5 display 2.24. The differential equation makes the Fourier
energy nondecreasing at positive frequencies. -/
private theorem fourier_energy_monotone (m : ℕ) :
    MonotoneOn (oscillatorEnergy m) (Ioi (0 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun v hv => (fourier_energy_hasDerivAt m hv).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun v hv => (fourier_energy_hasDerivAt m hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro v hv
    rw [(fourier_energy_hasDerivAt m hv).deriv]
    have hV : 0 < v := hv
    positivity


set_option maxHeartbeats 1600000 in
/-- Page 5 display 2.24 and page 10 after Lemma 3.1. The energy of
the scaled shifted Legendre Fourier integral is at most one. -/
private theorem legendre_fourier_energy_le_one (m : ℕ) {v : ℝ} (hv : 0 < v) :
    oscillatorEnergy m v ≤ 1 := by
  let p : ℂ[X] := complexLegendre m
  have h0 : p.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simp [p, coeff_shiftedLegendre]
  have h1 : p.eval 1 = (-1 : ℂ) ^ m := by
    have ha : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    have h := shiftedLegendre_eval_symm m (1 : ℂ)
    rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, ha, sub_self] at h
    change p.eval 1 = (-1 : ℂ) ^ m * p.eval 0 at h
    simpa [h0] using h
  let L (w : ℝ) := p.eval 1 * phase w 1
  let R (w : ℝ) := p.eval 0 * phase w 0
  let U₀ (w : ℝ) := (-I / 2) * (L w - R w)
  let D₀ (w : ℝ) := (1 / 2 : ℂ) * (L w + R w)
  let Ue (w : ℝ) := (I / 2) * unitFourierPoly w p.derivative
  let De (w : ℝ) := unitFourierPoly w p - (1 / 2 : ℂ) * unitFourierPoly w (centeredCoordinate * p).derivative
  have hU (w : ℝ) : scaledFourier m w = U₀ w + Ue w := by
    calc
      _ = _ := scaled_poly_fourier_eq p w
      _ = _ := by dsimp [U₀, Ue, L, R]; ring
  have hD (w : ℝ) : scaledFourierDeriv m w = D₀ w + De w := by
    have he := scaled_poly_fourier_eq (centeredCoordinate * p) w
    have hy0 : (centeredCoordinate : ℂ[X]).eval 0 = -1 := by norm_num
    have hy1 : (centeredCoordinate : ℂ[X]).eval 1 = 1 := by norm_num
    rw [eval_mul, hy1, one_mul, eval_mul, hy0, neg_one_mul, neg_mul] at he
    change (w : ℂ) * unitFourierPoly w (centeredCoordinate * p) =
      (-I / 2) * (L w - -(R w) - unitFourierPoly w (centeredCoordinate * p).derivative) at he
    dsimp [D₀, De]
    change unitFourierPoly w p + (w : ℂ) * I * unitFourierPoly w (centeredCoordinate * p) = _
    linear_combination I * he - (1 / 2 : ℂ) *
      (L w + R w - unitFourierPoly w (centeredCoordinate * p).derivative) * I_mul_I
  have hUt : Tendsto Ue atTop (𝓝 0) := by
    simpa only [Ue, mul_zero] using (unit_fourier_poly_tendsto_zero p.derivative).const_mul (I / 2)
  have hDt : Tendsto De atTop (𝓝 0) := by
    simpa only [De, mul_zero, sub_zero] using (unit_fourier_poly_tendsto_zero p).sub
      ((unit_fourier_poly_tendsto_zero (centeredCoordinate * p).derivative).const_mul (1 / 2))
  have hLn (w : ℝ) : ‖L w‖ = 1 := by
    dsimp only [L]
    rw [norm_mul, h1, norm_pow, norm_neg, norm_one, one_pow, phase_norm, one_mul]
  have hRn (w : ℝ) : ‖R w‖ = 1 := by
    dsimp only [R]
    rw [h0, one_mul, phase_norm]
  have hPair (w : ℝ) : ‖U₀ w‖ ^ 2 + ‖D₀ w‖ ^ 2 = 1 := by
    have h := parallelogram_law_with_norm ℝ (L w) (R w)
    rw [hLn, hRn] at h
    dsimp [U₀, D₀]
    simp only [norm_mul, norm_div, norm_neg, norm_I, norm_one]
    norm_num
    nlinarith only [h]
  have hSq (x e : ℂ) (hx : ‖x‖ ≤ 1) :
      ‖x + e‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ‖e‖ + ‖e‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x e) 2
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg e)]
  let B (w : ℝ) := 1 + 2 * ‖Ue w‖ + ‖Ue w‖ ^ 2 + 2 * ‖De w‖ + ‖De w‖ ^ 2
  have hLim : Tendsto B atTop (𝓝 1) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hUt.norm.const_mul 2)).add
      (hUt.norm.pow 2)).add (hDt.norm.const_mul 2)).add (hDt.norm.pow 2)
    simpa [B] using h
  apply ge_of_tendsto hLim
  filter_upwards [eventually_ge_atTop v] with w hw
  have hw0 : 0 < w := hv.trans_le hw
  have hm := fourier_energy_monotone m hv hw0 hw
  refine hm.trans ?_
  have hCoeff : oscillatorCoeff m w ≤ 1 := by
    exact sub_le_self _ (by positivity)
  have hBase : oscillatorEnergy m w ≤ ‖scaledFourierDeriv m w‖ ^ 2 + ‖scaledFourier m w‖ ^ 2 := by
    exact add_le_add_right (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hCoeff (sq_nonneg ‖scaledFourier m w‖)) _
  have hU0 : ‖U₀ w‖ ≤ 1 := by
    nlinarith [hPair w, sq_nonneg ‖D₀ w‖, norm_nonneg (U₀ w)]
  have hD0 : ‖D₀ w‖ ≤ 1 := by
    nlinarith [hPair w, sq_nonneg ‖U₀ w‖, norm_nonneg (D₀ w)]
  refine hBase.trans ?_
  rw [hU, hD]
  dsimp [B]
  linarith only [hPair w, hSq (U₀ w) (Ue w) hU0, hSq (D₀ w) (De w) hD0]

/-- Page 5 display 2.24 and page 10 after Lemma 3.1. For positive
frequency above the turning point the oscillatory polynomial integral has
norm at most the inverse square root of the frequency squared minus m times m plus one. -/
theorem centered_legendre_fourier_norm_le (m : ℕ) {v : ℝ}
    (hv : 0 < v) (hpos : (m : ℝ) * (m + 1) < v ^ 2) :
    ‖∫ t in (0 : ℝ)..1,
        Complex.exp ((v : ℂ) * (2 * (t : ℂ) - 1) * I) *
          (Task64.shiftedLegendreValue m t : ℂ)‖ ≤
      1 / Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1)) := by
  have hp (t : ℝ) : (complexLegendre m).eval (t : ℂ) = (Task64.shiftedLegendreValue m t : ℂ) := by
    have hcast : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    have he := Polynomial.eval_map_apply (p := (shiftedLegendre m).map (Int.castRingHom ℝ))
      Complex.ofRealHom t
    rw [Polynomial.map_map, hcast] at he
    exact he
  have heq : unitFourierPoly v (complexLegendre m) = ∫ t in (0 : ℝ)..1,
      Complex.exp ((v : ℂ) * (2 * (t : ℂ) - 1) * I) * (Task64.shiftedLegendreValue m t : ℂ) := by
    change (∫ t in (0 : ℝ)..1, phase v t * (complexLegendre m).eval (t : ℂ)) = _
    simp only [hp]
  rw [← heq]
  have h := legendre_fourier_energy_le_one m hv
  have hbound : oscillatorCoeff m v * ‖scaledFourier m v‖ ^ 2 ≤ 1 := by
    exact le_trans (le_add_of_nonneg_left (sq_nonneg ‖scaledFourierDeriv m v‖)) h
  have hnorm : ‖scaledFourier m v‖ = v * ‖unitFourierPoly v (complexLegendre m)‖ := by
    simp [Real.norm_eq_abs, abs_of_pos hv]
  rw [hnorm] at hbound
  have hx : 0 < v ^ 2 - (m : ℝ) * (m + 1) := sub_pos.mpr hpos
  have hh : (v ^ 2 - (m : ℝ) * (m + 1)) * ‖unitFourierPoly v (complexLegendre m)‖ ^ 2 ≤ 1 := by
    convert hbound using 1
    dsimp only [oscillatorCoeff]
    field_simp
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  have hs : Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1)) ^ 2 = v ^ 2 - (m : ℝ) * (m + 1) := Real.sq_sqrt hx.le
  have hb : 0 ≤ ‖unitFourierPoly v (complexLegendre m)‖ * Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1)) := by positivity
  have hc : (‖unitFourierPoly v (complexLegendre m)‖ * Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1))) ^ 2 ≤ 1 := by
    rw [mul_pow, hs, mul_comm]
    exact hh
  nlinarith [sq_nonneg (‖unitFourierPoly v (complexLegendre m)‖ * Real.sqrt (v ^ 2 - (m : ℝ) * (m + 1)) - 1)]

end LeanLab.KadiriLumley2014.Task834
