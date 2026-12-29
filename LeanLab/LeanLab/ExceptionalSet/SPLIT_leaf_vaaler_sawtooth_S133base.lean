import LeanLab.ExceptionalSet.Feed1122p3_S133_vaaler

/-!
Split of `leaf_vaaler_sawtooth_S133base` into its coefficient norm bound, the identification
of the finite Fourier sum with the explicit trigonometric approximation, the Fejer kernel
identity, and the pointwise majorant estimate for that explicit approximation.
The assembly theorem has the same statement as the target statement.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)

/-- LEAF: the explicit Fourier coefficients of the trigonometric approximation have norm at
most one.  The nonzero coefficients are
`i/(2(H+1)) * (1 - |m|/(H+1)) * cot(pi m/(H+1)) + i sgn(m)/(2 pi (H+1))`, and the coefficient
at zero is zero. -/
theorem leaf_vaaler_coeff_bound (H : ℕ) (hH : 1 ≤ H) (m : ℤ) :
    ‖(if m = 0 then (0 : ℂ)
      else if |(m : ℝ)| ≤ (H : ℝ) then
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ))‖ ≤ 1 := by

  classical
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hm : |(m : ℝ)| ≤ (H : ℝ)
  · rw [ite_eq_right hm0, ite_eq_left hm]
    let D : ℝ := (H : ℝ) + 1
    let x : ℝ := π * (m : ℝ) / D
    let u : ℝ := |(m : ℝ)| / D
    change ‖(Complex.I / (2 * ((H : ℂ) + 1))) *
        (((1 - u) * (Real.cos x / Real.sin x) : ℝ) : ℂ) +
        (if (0 : ℤ) < m then (Complex.I : ℂ) else -Complex.I) /
          (2 * (π : ℂ) * ((H : ℂ) + 1))‖ ≤ 1
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hD2 : 2 ≤ D := by dsimp [D]; linarith
    have hD : 0 < D := by linarith
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hNat : 1 ≤ m.natAbs := Nat.one_le_iff_ne_zero.mpr
        (fun h => hm0 (Int.natAbs_eq_zero.mp h))
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hNat
    have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hD.le
    have hu1 : u ≤ 1 := (div_le_one hD).2 (by dsimp [D]; linarith)
    have hlo : 1 / D ≤ u := div_le_div_of_nonneg_right hm1 hD.le
    have hhi : 1 / D ≤ 1 - u := by
      rw [le_sub_iff_add_le]
      change 1 / D + |(m : ℝ)| / D ≤ 1
      rw [← add_div, div_le_one hD]
      dsimp [D]; linarith
    have hx : |x| = π * u := by
      dsimp [x, u]
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hD]
      ring
    have hsin : 2 / D ≤ |Real.sin x| := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hx]; nlinarith [pi_pos]), hx]
      rcases le_total u (1 / 2) with hu | hu
      · have hs := Real.mul_le_sin (x := π * u) (mul_nonneg pi_pos.le hu0)
          (by nlinarith [pi_pos])
        rw [show 2 / π * (π * u) = 2 * u by field_simp] at hs
        calc
          _ = 2 * (1 / D) := by ring
          _ ≤ 2 * u := mul_le_mul_of_nonneg_left hlo (by norm_num)
          _ ≤ _ := hs
      · have hs := Real.mul_le_sin (x := π * (1 - u))
          (mul_nonneg pi_pos.le (sub_nonneg.mpr hu1)) (by nlinarith [pi_pos])
        rw [show 2 / π * (π * (1 - u)) = 2 * (1 - u) by field_simp,
          show π * (1 - u) = π - π * u by ring, Real.sin_pi_sub] at hs
        calc
          _ = 2 * (1 / D) := by ring
          _ ≤ 2 * (1 - u) := mul_le_mul_of_nonneg_left hhi (by norm_num)
          _ ≤ _ := hs
    have hcot : |Real.cos x / Real.sin x| ≤ D / 2 := by
      have hp : 0 < |Real.sin x| := (div_pos (by norm_num) hD).trans_le hsin
      rw [abs_div, div_le_iff₀ hp]
      calc
        _ ≤ 1 := Real.abs_cos_le_one _
        _ = (D / 2) * (2 / D) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity)
    have hweight : |(1 - u) * (Real.cos x / Real.sin x)| ≤ D / 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu1)]
      calc
        _ ≤ 1 * |Real.cos x / Real.sin x| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ _ := by simpa using hcot
    have hfirst : ‖(Complex.I / (2 * ((H : ℂ) + 1))) *
        (((1 - u) * (Real.cos x / Real.sin x) : ℝ) : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_div, Complex.norm_I,
        show (2 * ((H : ℂ) + 1)) = ((2 * D : ℝ) : ℂ) by dsimp [D]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * D),
        Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 1 / (2 * D) * (D / 2) := mul_le_mul_of_nonneg_left hweight (by positivity)
        _ = _ := by field_simp; ring
    have hsecond :
        ‖(if (0 : ℤ) < m then (Complex.I : ℂ) else -Complex.I) /
          (2 * (π : ℂ) * ((H : ℂ) + 1))‖ ≤ 1 / 4 := by
      have hsgn : ‖(if (0 : ℤ) < m then (Complex.I : ℂ) else -Complex.I)‖ = 1 := by
        split_ifs <;> simp
      rw [norm_div, hsgn,
        show (2 * (π : ℂ) * ((H : ℂ) + 1)) = ((2 * π * D : ℝ) : ℂ) by
          dsimp [D]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π * D),
        div_le_iff₀ (by positivity : 0 < 2 * π * D)]
      nlinarith [Real.two_le_pi, mul_nonneg (show 0 ≤ π - 2 by linarith [Real.two_le_pi])
        (show 0 ≤ D - 2 by linarith)]
    exact (norm_add_le _ _).trans (by linarith only [hfirst, hsecond])
  · simp [hm0, hm]

/-- LEAF: the finite Fourier sum with those explicit coefficients equals the trigonometric
approximation written as a Fejer convolution plus the two sine terms. -/
theorem leaf_vaaler_poly_eq_explicit (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ)
         else if |(m : ℝ)| ≤ (H : ℝ) then
           (Complex.I / (2 * ((H : ℂ) + 1))) *
               (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                   (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                    Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
             + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
                 (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
         else (0 : ℂ)) * eC ((m : ℝ) * t)
      = (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  sorry

/-- LEAF: the Fejer kernel identity, expressing the real cosine majorant as a scaled squared
norm of the geometric partial sum `sum_{k=0}^H e(k t)`. -/
theorem leaf_vaaler_fejer_identity (H : ℕ) (t : ℝ) :
    1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H,
        (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * (j : ℝ) * t)
      = (1 / ((H : ℝ) + 1)) *
        ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2 := by

  have hre (v : ℝ) : (eC v).re = Real.cos (2 * π * v) := by
    unfold eC
    rw [show (2 * (π : ℂ) * Complex.I * (v : ℂ)) = ((2 * π * v : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hconj (v : ℝ) : (starRingEnd ℂ) (eC v) = eC (-v) := by
    unfold eC
    rw [← Complex.exp_conj]
    congr 1
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.conj_ofReal]
    simp [Complex.conj_ofReal, htwo]
  have hnorm_add (a b : ℂ) :
      ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * (starRingEnd ℂ) a).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross (J : ℕ) :
      (eC (((J + 1 : ℕ) : ℝ) * t) *
        (starRingEnd ℂ) (∑ k ∈ range (J + 1), eC ((k : ℝ) * t))).re =
          ∑ j ∈ Icc 1 (J + 1), Real.cos (2 * π * (j : ℝ) * t) := by
    simp only [map_sum, mul_sum, Complex.re_sum]
    refine sum_bij (fun k _ => J + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      rw [mem_Icc]
      omega
    · intro k hk l hl heq
      rw [mem_range] at hk hl
      omega
    · intro j hj
      rw [mem_Icc] at hj
      refine ⟨J + 1 - j, mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [mem_range] at hk
      rw [hconj, ← Feed1122p2S133base.eC_add, hre, Nat.cast_sub hk.le]
      congr 1
      ring
  have hsum_sq (J : ℕ) :
      (J : ℝ) + 1 + 2 * ∑ j ∈ Icc 1 J, ((J : ℝ) + 1 - j) * Real.cos (2 * π * j * t) =
        ‖∑ k ∈ range (J + 1), eC ((k : ℝ) * t)‖ ^ 2 := by
    induction J with
    | zero => simp [eC]
    | succ J ih =>
        have hsplit :
            (∑ j ∈ Icc 1 (J + 1), ((J : ℝ) + 1 + 1 - j) * Real.cos (2 * π * j * t)) =
              (∑ j ∈ Icc 1 J, ((J : ℝ) + 1 - j) * Real.cos (2 * π * j * t)) +
                ∑ j ∈ Icc 1 (J + 1), Real.cos (2 * π * j * t) := by
          rw [sum_Icc_succ_top (by omega),
            sum_Icc_succ_top (f := fun j : ℕ => Real.cos (2 * π * j * t)) (by omega)]
          push_cast
          simp_rw [show ∀ j : ℕ, ((J : ℝ) + 1 + 1 - j) * Real.cos (2 * π * j * t) =
              ((J : ℝ) + 1 - j) * Real.cos (2 * π * j * t) +
                Real.cos (2 * π * j * t) by intro j; ring]
          rw [sum_add_distrib]
          ring
        rw [sum_range_succ, hnorm_add, Feed1122p2S133base.norm_eC,
          one_pow, hcross, ← ih]
        push_cast
        rw [hsplit]
        ring
  have hrange : Icc 0 H = range (H + 1) := by
    ext k
    simp only [mem_Icc, zero_le, true_and, mem_range]
    omega
  have hD : (H : ℝ) + 1 ≠ 0 := by positivity
  have hweighted :
      (∑ j ∈ Icc 1 H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) =
        1 / ((H : ℝ) + 1) *
          ∑ j ∈ Icc 1 H, ((H : ℝ) + 1 - j) * Real.cos (2 * π * j * t) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    field_simp
  rw [hrange, ← hsum_sq, hweighted]
  field_simp
  apply congrArg (fun z : ℝ => (H : ℝ) + 1 + 2 * z)
  apply sum_congr rfl
  intro j _
  rw [show 2 * (j : ℝ) * π * t = 2 * π * t * (j : ℝ) by ring]

/-- LEAF: the pointwise majorant estimate for the explicit sawtooth approximation.  The real
sawtooth differs from the explicit Fejer convolution expression by at most half the Fejer
kernel divided by `H + 1`, written here via the squared geometric sum. -/
theorem leaf_vaaler_error_bound (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) -
        (((1 / ((H : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) H,
              ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) *
                (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * (t - (k : ℝ) / ((H : ℝ) + 1)))).re
          + 1 / (2 * Real.pi * ((H : ℝ) + 1)) *
              Real.sin (2 * Real.pi * ((H : ℝ) + 1) * t)
          - 1 / (2 * Real.pi) *
              (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
                  ((1 - |(m : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) *
                    eC ((m : ℝ) * t)).re *
                Real.sin (2 * Real.pi * t) : ℝ) : ℂ)‖
      ≤ 1 / (2 * ((H : ℝ) + 1)) *
          (1 / ((H : ℝ) + 1) *
            ‖∑ k ∈ Finset.Icc (0 : ℕ) H, eC ((k : ℝ) * t)‖ ^ 2) := by
  sorry

/-- Assembly: the split theorem has the target statement verbatim and follows from the four
leaves above without using the target theorem. -/
theorem leaf_vaaler_sawtooth_S133base_split : ∀ H : ℕ, 1 ≤ H →
    ∃ v : ℤ → ℂ, (∀ m, ‖v m‖ ≤ 1) ∧ ∀ t : ℝ,
      ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - ∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)‖ ≤
        1 / (2 * ((H : ℝ) + 1)) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * π * j * t)) := by
  intro H hH
  refine ⟨fun m => if m = 0 then (0 : ℂ)
      else if |(m : ℝ)| ≤ (H : ℝ) then
        (Complex.I / (2 * ((H : ℂ) + 1))) *
            (((1 - |(m : ℝ)| / ((H : ℝ) + 1)) *
                (Real.cos (Real.pi * (m : ℝ) / ((H : ℝ) + 1)) /
                 Real.sin (Real.pi * (m : ℝ) / ((H : ℝ) + 1))) : ℝ) : ℂ)
          + (if (0 : ℤ) < m then (Complex.I : ℂ) else (-Complex.I : ℂ)) /
              (2 * (Real.pi : ℂ) * ((H : ℂ) + 1))
      else (0 : ℂ), ?_, ?_⟩
  · intro m
    exact leaf_vaaler_coeff_bound H hH m
  · intro t
    rw [leaf_vaaler_poly_eq_explicit H hH t]
    rw [leaf_vaaler_fejer_identity H t]
    exact leaf_vaaler_error_bound H hH t

/-- Vaaler page 192 display 2.28 and page 210 Theorem 18.
The adjacent absolute value formula has the same coefficient bound. -/
theorem vaaler_coeff_bound_natAbs940 (H : ℕ) (hH : 1 ≤ H) :
    ∀ m ∈ Finset.Icc (-(H : ℤ)) H,
      ‖(if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))‖ ≤ 1 := by

  intro m hm
  have hb : |(m : ℝ)| ≤ (H : ℝ) := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have h := leaf_vaaler_coeff_bound H hH m
  by_cases hz : m = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_left hb] at h
  rw [ite_eq_right hz, Nat.cast_natAbs, Int.cast_abs]
  have hHr : (H : ℝ) + 1 ≠ 0 := by positivity
  have hHc : (H : ℂ) + 1 ≠ 0 := by exact_mod_cast hHr
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hshift :
      ((m + 1).natAbs : ℝ) - ((m - 1).natAbs : ℝ) = if (0 : ℤ) < m then 2 else -2 := by
    simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_sub, Int.cast_one]
    by_cases hmpos : (0 : ℤ) < m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      rw [ite_eq_left hmpos, abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) + 1),
        abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - 1)]
      ring
    · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [ite_eq_right hmpos, abs_of_nonpos (by linarith : (m : ℝ) + 1 ≤ 0),
        abs_of_nonpos (by linarith : (m : ℝ) - 1 ≤ 0)]
      ring


  push_cast at h ⊢
  by_cases hmpos : (0 : ℤ) < m <;> simp only [hmpos, ite_true, ite_false] at h hshift
  all_goals
    have hshiftC := congrArg Complex.ofReal hshift
    push_cast at hshiftC
    rw [hshiftC]
    generalize Complex.cos ((π : ℂ) * (m : ℂ) / ((H : ℂ) + 1)) /
      Complex.sin ((π : ℂ) * (m : ℂ) / ((H : ℂ) + 1)) = cotangent at h ⊢
    convert h using 2
    field_simp [hHc, hπc]
    ring

end LeanLab.ExceptionalSet.Decomp553b
