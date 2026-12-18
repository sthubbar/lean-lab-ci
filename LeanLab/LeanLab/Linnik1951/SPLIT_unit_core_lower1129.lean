/-
Fable reset burst 2026-11-29, session S17, step unitaudit-unitcorelower11291129-p2.
Split of the LEAF unit_core_lower1129 of AUDIT_local_arc_core_unit1129, P0093 page 160
display 5.5 and page 161 equations 6.1 to 6.3 read on the core of length two over N.

Audit verdict: the leaf is believed true as stated. Its only quantifiers are a positive
constant, a threshold and all N beyond the threshold, so there is no small N edge case.

The leaf is reduced to one cited LEAF, the uniform prime number theorem model of the prime
series on the core, prime_fourier_core_model1129p2. The closed form of the model integral,
core_model_square_integral1129p2, is proved here. The assembly
unit_core_lower_of_model1129p2 takes the model as an explicit hypothesis and is axiom clean.
The twin unit_core_lower_twin1129p2 has the exact statement of the leaf and depends on the
one new LEAF only.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

/-- The model denominator 1 plus i t never vanishes. -/
theorem core_den_ne1129p2 (t : ℝ) : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The model denominator 1 plus i t has modulus at least one. -/
theorem core_den_norm_ge1129p2 (t : ℝ) : 1 ≤ ‖(1 + (t : ℂ) * Complex.I)‖ := by
  have h := Complex.abs_re_le_norm (1 + (t : ℂ) * Complex.I)
  have hre : (1 + (t : ℂ) * Complex.I).re = 1 := by simp
  rw [hre, abs_one] at h
  exact h

/-- PROVED. The closed form of the model integral: the integral over the interval from
minus one to one of 1 over 1 plus 2 pi i u, squared, is 2 over 1 plus 4 pi squared. This is
the constant J at zero of the unit audit notes, the limit constant of P0093 page 161
equation 6.3 on the core. -/
theorem core_model_square_integral1129p2 :
    (∫ u in (-1 : ℝ)..1, (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) =
      ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hder : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.I / ((2 * Real.pi : ℝ) : ℂ) *
          (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)⁻¹)
        ((1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u : ℝ) : ℂ)) ((2 * Real.pi : ℝ) : ℂ) u := by
      have h0 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
      exact h0.ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ => 1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) u := (h1.mul_const Complex.I).const_add 1
    have h3 := (h2.inv (core_den_ne1129p2 (2 * Real.pi * u))).const_mul
      (Complex.I / ((2 * Real.pi : ℝ) : ℂ))
    convert h3 using 1
    have hd := core_den_ne1129p2 (2 * Real.pi * u)
    field_simp
    linear_combination (1 : ℂ) * Complex.I_sq
  have hcont : Continuous (fun u : ℝ =>
      (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2) :=
    (Continuous.div continuous_const (by fun_prop)
      (fun u => core_den_ne1129p2 (2 * Real.pi * u))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have hd1 : (1 + 2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have := core_den_ne1129p2 (2 * Real.pi)
    push_cast at this
    exact this
  have hd2 : (1 + -(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by
    have := core_den_ne1129p2 (-(2 * Real.pi))
    push_cast at this
    simpa using this
  have hd3 : (1 - 2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    rw [sub_eq_add_neg]; exact hd2
  have hk : (1 + 4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + 4 * Real.pi ^ 2 : ℝ) ≠ 0)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  simp only [mul_one, mul_neg, neg_mul]
  have e1 : (1 + 2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      (1 - 2 * (Real.pi : ℂ) * Complex.I) / (1 + 4 * (Real.pi : ℂ) ^ 2) := by
    rw [eq_div_iff hk, inv_mul_eq_iff_eq_mul₀ hd1]
    linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  have e2 : (1 + -(2 * (Real.pi : ℂ) * Complex.I))⁻¹ =
      (1 + 2 * (Real.pi : ℂ) * Complex.I) / (1 + 4 * (Real.pi : ℂ) ^ 2) := by
    rw [eq_div_iff hk, inv_mul_eq_iff_eq_mul₀ hd2]
    linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  have e3 : Complex.I / (2 * (Real.pi : ℂ)) *
        ((1 - 2 * (Real.pi : ℂ) * Complex.I) / (1 + 4 * (Real.pi : ℂ) ^ 2)) -
      Complex.I / (2 * (Real.pi : ℂ)) *
        ((1 + 2 * (Real.pi : ℂ) * Complex.I) / (1 + 4 * (Real.pi : ℂ) ^ 2)) =
      (-2 * Complex.I ^ 2) / (1 + 4 * (Real.pi : ℂ) ^ 2) := by
    field_simp
    ring
  rw [e1, e2, e3, Complex.I_sq]
  norm_num

/-- PROVED assembly, the model as an explicit hypothesis. If the prime series on the core is
N over log N times 1 over 1 plus 2 pi i N z up to o of N over log N, then the core integral
at the residual four is at least N over 100 log squared N for all large N. The phase e of
4 z is within 8 pi over N of one on the core, the square of the series is within a small
multiple of N squared over log squared N of the square of the model, and the model integral
is 2 over 1 plus 4 pi squared times N over log squared N by the proved closed form. P0093
page 161 equations 6.1 to 6.3 on the core. -/
theorem unit_core_lower_of_model1129p2
    (hA : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  obtain ⟨N1, hN1⟩ := hA (1 / 600) (by norm_num)
  refine ⟨1 / 100, by norm_num, max N1 21000, fun N hN => ?_⟩
  have hNN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNbig : (21000 : ℝ) < N := by
    exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNone : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hπ3 := Real.pi_gt_three
  have hπ315 := Real.pi_lt_d2
  have hmodel := hN1 N hNN1
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N : ℝ) / Real.log N := ⟨_, rfl⟩
  rw [← hAdef] at hmodel
  have hApos : 0 < A := by rw [hAdef]; exact div_pos hNpos hL
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun z : ℝ => primeFourier111 N z ^ 2 *
      Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun u : ℝ =>
      (1 / (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun z : ℝ => ((A : ℝ) : ℂ) ^ 2 * g ((N : ℝ) * z) :=
    ⟨_, rfl⟩
  rw [← hf]
  have hB : (∫ u in (-1 : ℝ)..1, g u) = ((2 / (1 + 4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [hg]; exact core_model_square_integral1129p2
  -- pointwise comparison
  have hpt : ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) → ‖f z - h z‖ ≤ A ^ 2 * (1 / 100) := by
    intro z hz
    have hM := hmodel z hz
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = primeFourier111 N z := ⟨_, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ M : ℂ, M = ((A : ℝ) : ℂ) /
        (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℂ, E =
        Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hS, ← hMdef] at hM
    have hMn : ‖M‖ ≤ A := by
      rw [hMdef, norm_div, Complex.norm_real, Real.norm_of_nonneg hApos.le]
      exact div_le_self hApos.le (core_den_norm_ge1129p2 _)
    have hSn : ‖S‖ ≤ 2 * A := by
      calc ‖S‖ = ‖(S - M) + M‖ := by rw [sub_add_cancel]
        _ ≤ ‖S - M‖ + ‖M‖ := norm_add_le _ _
        _ ≤ 2 * A := by linarith
    have hSM : ‖S + M‖ ≤ 3 * A := (norm_add_le _ _).trans (by linarith)
    have hEn : ‖E - 1‖ ≤ 8 * Real.pi / N := by
      rw [hE, mul_comm]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      have : (2 * Real.pi * (((4 : ℤ)) : ℝ) * z) = 8 * Real.pi * z := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi),
        show 8 * Real.pi / (N : ℝ) = 8 * Real.pi * (1 / N) by ring]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hhz : h z = M ^ 2 := by
      rw [hh, hg, hMdef]
      show ((A : ℝ) : ℂ) ^ 2 *
        (1 / (1 + ((2 * Real.pi * ((N : ℝ) * z) : ℝ) : ℂ) * Complex.I)) ^ 2 = _
      rw [show (2 * Real.pi * ((N : ℝ) * z)) = 2 * Real.pi * N * z by ring]
      ring
    have hfz : f z = S ^ 2 * E := by rw [hf, hS, hE]
    have hsplit : f z - h z = S ^ 2 * (E - 1) + (S - M) * (S + M) := by
      rw [hhz, hfz]; ring
    have h32 : 32 * Real.pi / N ≤ 1 / 200 := by
      rw [div_le_iff₀ hNpos]; linarith
    have e2 := mul_le_mul_of_nonneg_left h32 (sq_nonneg A)
    rw [hsplit]
    calc ‖S ^ 2 * (E - 1) + (S - M) * (S + M)‖
        ≤ ‖S ^ 2 * (E - 1)‖ + ‖(S - M) * (S + M)‖ := norm_add_le _ _
      _ = ‖S‖ ^ 2 * ‖E - 1‖ + ‖S - M‖ * ‖S + M‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ (2 * A) ^ 2 * (8 * Real.pi / N) + (1 / 600 * A) * (3 * A) := by
          have ha : ‖S‖ ^ 2 * ‖E - 1‖ ≤ (2 * A) ^ 2 * (8 * Real.pi / N) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hSn 2) hEn (norm_nonneg _)
              (by positivity)
          have hb : ‖S - M‖ * ‖S + M‖ ≤ (1 / 600 * A) * (3 * A) :=
            mul_le_mul hM hSM (norm_nonneg _) (by positivity)
          linarith
      _ = A ^ 2 * (32 * Real.pi / N) + A ^ 2 * (1 / 200) := by ring
      _ ≤ A ^ 2 * (1 / 100) := by linarith
  -- continuity
  have hfc : Continuous f := by
    rw [hf]
    exact ((continuous_prime_fourier111 N hNone).pow 2).mul (by fun_prop)
  have hgc : Continuous g := by
    rw [hg]
    exact (Continuous.div continuous_const (by fun_prop)
      (fun u => core_den_ne1129p2 (2 * Real.pi * u))).pow 2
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

/-- LEAF: the core integral at the unit modulus and the residual four has the true order N
over log squared N. By the prime number theorem and partial summation the prime series on
the interval of length two over N around the origin is N over log N times 1 over
1 plus 2 pi i N z, up to o of N over log N, so the integral of its square is 2 over
1 plus 4 pi squared times N over log squared N, up to o of that. P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 read on the core in place of the whole arc. No GRH is
needed. Class HARD. -/
theorem unit_core_lower1129 :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      c * (N : ℝ) / Real.log N ^ 2 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
            primeFourier111 N z ^ 2 *
              Complex.exp (((2 * Real.pi * (((4 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ := by
  exact unit_core_lower_of_model1129p2 prime_fourier_core_model1129p2

/-- Twin of the leaf unit_core_lower1129 with its exact statement, read by type_of%. It
depends on the one new LEAF prime_fourier_core_model1129p2 and on nothing else open. -/
theorem unit_core_lower_twin1129p2 : type_of% @unit_core_lower1129 :=
  unit_core_lower_of_model1129p2 prime_fourier_core_model1129p2

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.core_den_ne1129p2
#print axioms LeanLab.Linnik1951.core_den_norm_ge1129p2
#print axioms LeanLab.Linnik1951.core_model_square_integral1129p2
#print axioms LeanLab.Linnik1951.unit_core_lower_of_model1129p2
#print axioms LeanLab.Linnik1951.prime_fourier_core_model1129p2
#print axioms LeanLab.Linnik1951.unit_core_lower_twin1129p2
