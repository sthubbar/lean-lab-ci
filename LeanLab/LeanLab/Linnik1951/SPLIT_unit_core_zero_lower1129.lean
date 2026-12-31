/-
Split unit of the leaf unit_core_zero_lower1129 of
FALSE_localArc_core_small_residual_unit1622. The target says the core integral of the
square of the prime Fourier series at the unit modulus and the phase residual zero is at
least c times N over log squared N for all large N.

Route. The phase factor at the residual zero is identically one, so the target integral
is the integral of the square of the prime series alone. On the core of half width one
over N the prime series is modeled by N over log N times 1 over 1 plus 2 pi i N z up to
o of N over log N. The closed form of the integral of the square of the model over minus
one to one is 2 over 1 plus 4 pi squared, and the squared difference integrates to at
most one fiftieth of N over log squared N, while the model contributes at least six over
one hundred twenty five of N over log squared N. The remaining part is positive.

The three leaves below are one phase identity, one pointwise model estimate and one
closed form integral identity. The assembly uses the three leaves and no other open
step, and never the target theorem.
-/
import LeanLab.Linnik1951.FALSE_localArc_core_small_residual_unit1622
import LeanLab.Linnik1951.PROOF_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

open Filter

/-- LEAF. The phase identity step. At the residual zero the exponential phase factor is
identically one at every real point and every integer N, so the target integral equals
the plain integral of the square of the prime Fourier series. It holds for every N,
including zero. -/
theorem unit_core_zero_phase_split1129 (N : ℕ) :
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) =
      ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2 := by
  apply intervalIntegral.integral_congr
  intro z _
  simp

/-- LEAF. The prime number theorem model step. Uniformly on the core of half width one
over N, the damped prime series is N over log N times 1 over 1 plus 2 pi i N z up to
epsilon times N over log N, for every positive epsilon and all N beyond a threshold. This
is the pointwise input of the core lower bound and holds for every positive epsilon. -/
theorem prime_fourier_core_model_split1129 :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ,
      |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N) := by
  exact prime_fourier_core_model_proved1129p3

/-- The model denominator 1 plus i t never vanishes, helper for the closed form leaf. -/
private theorem split1129_den_ne_z4m8p (t : ℝ) : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- LEAF. The closed form identity step. The integral over minus one to one of the square
of 1 over 1 plus 2 pi i u is 2 over 1 plus 4 pi squared. This is the value of the model
integral in rescaled coordinates. -/
theorem core_model_square_integral_split1129 :
    (∫ u in (-1 : ℝ)..1,
        (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) =
      ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ =>
          (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) *
            (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)))
        ((1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) u := by
    intro u _
    have hlinR : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) u := by
      simpa [mul_comm] using (hasDerivAt_id u).const_mul (2 * Real.pi)
    have hlin : HasDerivAt (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ))
        ((2 * Real.pi : ℝ) : ℂ) u := hlinR.ofReal_comp
    have hci : HasDerivAt (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) u := hlin.mul_const Complex.I
    have hbase : HasDerivAt (fun y : ℝ => 1 + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) u := by
      exact hci.const_add 1
    have hne : 1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I ≠ 0 :=
      split1129_den_ne_z4m8p (2 * Real.pi * u)
    have hinv : HasDerivAt
        (fun y : ℝ => (1 + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)⁻¹)
        (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) /
          (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) ^ 2) u := hbase.inv hne
    have hmul := hinv.const_mul (Complex.I / ((2 * Real.pi : ℝ) : ℂ))
    have hval : (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) *
        (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) /
          (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) ^ 2) =
        (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      have hPne : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      rw [one_div]
      field_simp [hPne, hne]
      ring_nf
      simp [Complex.I_sq]
    rw [← hval]
    simpa only [one_div] using hmul
  have hcont : Continuous (fun u : ℝ =>
      (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) := by
    exact (Continuous.div continuous_const (by fun_prop)
      (fun u => split1129_den_ne_z4m8p (2 * Real.pi * u))).pow 2
  have hint : IntervalIntegrable (fun u : ℝ =>
      (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2)
      MeasureTheory.volume (-1 : ℝ) 1 := hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hPne : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have e1 : (1 + ((2 * Real.pi * (1 : ℝ) : ℝ) : ℂ) * Complex.I) =
      1 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : (1 + ((2 * Real.pi * (-1 : ℝ) : ℝ) : ℂ) * Complex.I) =
      1 - ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2]
  have hne1 : 1 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 := by
    simpa using split1129_den_ne_z4m8p (2 * Real.pi)
  have hne2 : 1 - ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 := by
    have := split1129_den_ne_z4m8p (-(2 * Real.pi))
    simpa [sub_eq_add_neg] using this
  field_simp [hPne, hne1, hne2]
  push_cast
  ring_nf
  have ha : (1 + Complex.I * (Real.pi : ℂ) * 2) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hb : (1 - Complex.I * (Real.pi : ℂ) * 2) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  field_simp [ha, hb]
  ring_nf
  have hc : 1 + (Real.pi : ℂ) ^ 2 * 4 ≠ 0 := by
    have hcast : 1 + (Real.pi : ℂ) ^ 2 * 4 = ((1 + 4 * Real.pi ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      push_cast
      ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hc]
  rw [Complex.I_sq]
  ring

/-- The model denominator 1 plus i t never vanishes. -/
private theorem split1129_den_ne (t : ℝ) : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The model denominator 1 plus i t has norm at least one. -/
private theorem split1129_den_norm_ge (t : ℝ) : 1 ≤ ‖(1 + (t : ℂ) * Complex.I)‖ := by
  have h := Complex.abs_re_le_norm (1 + (t : ℂ) * Complex.I)
  have hre : (1 + (t : ℂ) * Complex.I).re = 1 := by simp
  rw [hre, abs_one] at h
  exact h

/-- The target statement assembled from the three leaves: the phase identity turns the
target integral into the plain integral of the square of the prime Fourier series, the
pointwise model estimate bounds that integral within one fiftieth of N over log squared N
of the square of the model, the closed form identity evaluates the model integral to
2 over 1 plus 4 pi squared times N over log squared N, and the remaining margin leaves a
positive constant. -/
theorem unit_core_zero_lower1129_split :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  obtain ⟨N1, hN1⟩ := prime_fourier_core_model_split1129 (1 / 600) (by norm_num)
  refine ⟨1 / 100, by norm_num, max N1 21000, fun N hN => ?_⟩
  rw [unit_core_zero_phase_split1129 N]
  have hNN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNbig : (21000 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNone : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N : ℝ) / Real.log N := ⟨_, rfl⟩
  have hmodel := hN1 N hNN1
  rw [← hAdef] at hmodel
  have hApos : 0 < A := by rw [hAdef]; exact div_pos hNpos hL
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun z : ℝ => primeFourier111 N z ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun u : ℝ =>
      (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun z : ℝ => ((A : ℝ) : ℂ) ^ 2 * g ((N : ℝ) * z) :=
    ⟨_, rfl⟩
  rw [← hf]
  have hB : (∫ u in (-1 : ℝ)..1, g u) = ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [hg]; exact core_model_square_integral_split1129
  -- pointwise comparison
  have hpt : ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) → ‖f z - h z‖ ≤ A ^ 2 * (1 / 100) := by
    intro z hz
    have hM := hmodel z hz
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = primeFourier111 N z := ⟨_, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ M : ℂ, M = ((A : ℝ) : ℂ) /
        (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hS, ← hMdef] at hM
    have hMn : ‖M‖ ≤ A := by
      rw [hMdef, norm_div, Complex.norm_real, Real.norm_of_nonneg hApos.le]
      exact div_le_self hApos.le (split1129_den_norm_ge _)
    have hSn : ‖S‖ ≤ 2 * A := by
      calc ‖S‖ = ‖(S - M) + M‖ := by rw [sub_add_cancel]
        _ ≤ ‖S - M‖ + ‖M‖ := norm_add_le _ _
        _ ≤ 2 * A := by linarith
    have hSM : ‖S + M‖ ≤ 3 * A := (norm_add_le _ _).trans (by linarith)
    have hhz : h z = M ^ 2 := by
      rw [hh, hg, hMdef]
      show ((A : ℝ) : ℂ) ^ 2 *
        (1 / (1 + ((2 * Real.pi * ((N : ℝ) * z) : ℝ) : ℂ) * Complex.I)) ^ 2 = _
      rw [show (2 * Real.pi * ((N : ℝ) * z)) = 2 * Real.pi * N * z by ring]
      ring
    have hfz : f z = S ^ 2 := by rw [hf, hS]
    have hsplit : f z - h z = (S - M) * (S + M) := by
      rw [hhz, hfz]; ring
    rw [hsplit, norm_mul]
    have hstep : ‖S - M‖ * ‖S + M‖ ≤ (1 / 600 * A) * (3 * A) :=
      mul_le_mul hM hSM (norm_nonneg _) (by positivity)
    have hsmall : (1 / 600 * A) * (3 * A) ≤ A ^ 2 * (1 / 100) := by
      nlinarith [sq_nonneg A]
    exact hstep.trans hsmall
  -- continuity
  have hfc : Continuous f := by
    rw [hf]
    exact (continuous_prime_fourier111 N hNone).pow 2
  have hgc : Continuous g := by
    rw [hg]
    exact (Continuous.div continuous_const (by fun_prop)
      (fun u => split1129_den_ne_z4m8p (2 * Real.pi * u))).pow 2
  have hhc : Continuous h := by
    rw [hh]
    exact continuous_const.mul (hgc.comp (continuous_const.mul continuous_id))
  have hsub : (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), f z) -
      (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), h z) =
      ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), (f z - h z) :=
    (intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
      (hhc.intervalIntegrable _ _)).symm
  have hNinv : 0 < 1 / (N : ℝ) := by positivity
  have hbd : ‖∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), (f z - h z)‖ ≤
      A ^ 2 * (1 / 100) * |1 / (N : ℝ) - -(1 / (N : ℝ))| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun z hz => hpt z ?_)
    rw [Set.uIoc_of_le (by linarith)] at hz
    exact abs_le.mpr ⟨hz.1.le, hz.2⟩
  have habs : |1 / (N : ℝ) - -(1 / (N : ℝ))| = 2 / N := by
    rw [abs_of_pos (by linarith)]; ring
  have hint : (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), h z) =
      ((A ^ 2 / N * (2 / (1 + 4 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    rw [hh, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left g hNpos.ne']
    rw [show (N : ℝ) * -(1 / (N : ℝ)) = -1 by field_simp,
      show (N : ℝ) * (1 / (N : ℝ)) = 1 by field_simp, hB, Complex.real_smul]
    push_cast
    ring
  have hπ3 := Real.pi_gt_three
  have hπ315 := Real.pi_lt_d2
  have hκ : (6 / 125 : ℝ) ≤ 2 / (1 + 4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hT : A ^ 2 / N = (N : ℝ) / Real.log N ^ 2 := by
    rw [hAdef]; field_simp
  have hTpos : 0 < A ^ 2 / N := by positivity
  have hnh : ‖∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), h z‖ =
      A ^ 2 / N * (2 / (1 + 4 * Real.pi ^ 2)) := by
    rw [hint, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri := norm_sub_norm_le (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), h z)
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), f z)
  rw [norm_sub_rev, hsub, hnh] at htri
  rw [habs] at hbd
  have hbd' : A ^ 2 * (1 / 100) * (2 / N) = A ^ 2 / N * (1 / 50) := by ring
  rw [hbd'] at hbd
  have hmul := mul_le_mul_of_nonneg_left hκ hTpos.le
  have hgoal : 1 / 100 * (N : ℝ) / Real.log N ^ 2 = A ^ 2 / N * (1 / 100) := by
    rw [hT]; ring
  rw [hgoal]
  nlinarith

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.unit_core_zero_lower1129_split
