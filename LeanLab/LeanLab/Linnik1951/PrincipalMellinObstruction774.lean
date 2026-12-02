/-
P0093 page 156 equation 4.1 and page 159 equation 5.1.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Burst1122GrhTransfer519
import LeanLab.Linnik1951.MellinUniqueness774
import LeanLab.Linnik1951.PrincipalLogObstruction774

namespace LeanLab.Linnik1951.Task519

open Filter MeasureTheory Set
open scoped Topology

/-- In the nonprincipal calculation of P0093 display 5.1, the normalized
holomorphic logarithm yields the prime sum and the terms with exponents at least two. -/
theorem characterPrime_sub_mellin_holomorphic774 (N : ℕ) (hN : 2 ≤ N) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (G : ℂ → ℂ)
    (hGd : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGs : ∀ s : ℂ, 1 < s.re → G s = ∑' p : Nat.Primes, ∑' k : ℕ,
      (χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1) / ((k : ℂ) + 1))
    (B : ℝ) (hGb : ∀ s : ℂ, 1 / 2 + 1 / Real.log N ≤ s.re → s.re ≤ 2 →
      ‖G s‖ ≤ B * Real.log ((N : ℝ) * (|s.im| + 2)) ^ 3)
    (α : ℝ) :
    characterPrime519 χ N α - mellinU519 N (fun t => G (mellinLine519 N t)) α
      = -∑' p : Nat.Primes, ∑' k : ℕ,
        (((k : ℂ) + 2)⁻¹ * χ ((p : ℕ) ^ (k + 2)) *
          (Real.exp (-(((p : ℕ) : ℝ) ^ (k + 2) / (N : ℝ))) : ℂ) *
            Complex.exp
              ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (k + 2))) : ℝ) * Complex.I)) := by
  rw [mellin_line_shift_b1122 N hN G hGd B hGb α,
    cahen_mellin_line_two_b1122 N (by omega) q χ G hGs α,
    exponent_one_split_b1122 N (by omega) χ α, sub_add_cancel_left]

/-- A negative real part segment on a fixed Mellin line, with opposite imaginary
signs at the endpoints, forces the principal logarithm transfer to fail arbitrarily
close to phase zero under GRH. The only size requirement on N is that it be at least three. -/
theorem mellin_log_expansion519_fails_of_line_segment774 (hGRH : LeanLab.DERZ1997.GRH)
    (N : ℕ) (hN3 : 3 ≤ N)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a b : ℝ} (hab : a ≤ b)
    (hNre : ∀ t ∈ Icc a b, (DirichletCharacter.LFunction χ (mellinLine519 N t)).re < 0)
    (hNa : (DirichletCharacter.LFunction χ (mellinLine519 N a)).im < 0)
    (hNb : 0 < (DirichletCharacter.LFunction χ (mellinLine519 N b)).im) :
    ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, |α| < ε ∧
      characterPrime519 χ N α -
          mellinU519 N (fun t : ℝ => Complex.log
            (DirichletCharacter.LFunction χ (mellinLine519 N t))) α
        ≠ -∑' p : Nat.Primes, ∑' k : ℕ,
          (((k : ℂ) + 2)⁻¹ * χ ((p : ℕ) ^ (k + 2)) *
            (Real.exp (-(((p : ℕ) : ℝ) ^ (k + 2) / (N : ℝ))) : ℂ) *
              Complex.exp
                ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (k + 2))) : ℝ) * Complex.I)) := by
  obtain ⟨G, hGd, hGs⟩ := holomorphic_log_L_b1122 hGRH q χ hχ
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNp : (0 : ℝ) < N := by linarith
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hlog : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le hNp).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogpos : 0 < Real.log N := by linarith
  let K := ∑' p : Nat.Primes, (3 / 2 : ℝ) * ((p : ℕ) : ℝ) ^ (-2 : ℝ)
  have hK : 0 ≤ K := tsum_nonneg fun p => by positivity
  let A := Real.log (6 * (q : ℝ)) + K + 2
  have hA1 : 1 ≤ A := by
    have hqlog := Real.log_nonneg (show 1 ≤ 6 * (q : ℝ) by linarith)
    dsimp [A]
    linarith
  let B := K + 8 * Real.log N * A
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg hK (mul_nonneg (by positivity) (by linarith))
  have hGbound (s : ℂ) (hslo : 1 / 2 + 1 / Real.log N ≤ s.re) (hshi : s.re ≤ 2) :
      ‖G s‖ ≤ B * Real.log ((N : ℝ) * (|s.im| + 2)) ^ 3 := by
    let X := Real.log ((N : ℝ) * (|s.im| + 2))
    have hX : 1 ≤ X := hlog.trans (Real.log_le_log hNp (by
      nlinarith [mul_nonneg hNp.le (abs_nonneg s.im)]))
    have hXpow : X ≤ X ^ 3 := le_self_pow₀ hX (by norm_num)
    have hlt : Real.log (2 * q * (|s.im| + 6)) ≤ Real.log (6 * (q : ℝ)) + X := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      have h₁ : 2 * (|s.im| + 6) ≤ 6 * ((N : ℝ) * (|s.im| + 2)) := by
        have h₂ : |s.im| + 2 ≤ (N : ℝ) * (|s.im| + 2) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        linarith [abs_nonneg s.im]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q)]
    have hAl : Real.log (6 * (q : ℝ)) + X + K + 1 ≤ A * X := by
      have hprod := mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hX)
      dsimp [A] at hprod ⊢
      nlinarith
    have h := G_strip_bound_b1122x χ hχ G hGd hGs (Real.log N) hlog s hslo hshi
    change ‖G s‖ ≤ K + 8 * Real.log N * (Real.log (2 * q * (|s.im| + 6)) + K + 1) at h
    change ‖G s‖ ≤ B * X ^ 3
    calc
      _ ≤ K + 8 * Real.log N * (Real.log (2 * q * (|s.im| + 6)) + K + 1) := h
      _ ≤ K + 8 * Real.log N * (A * X) := by
        gcongr
        linarith
      _ ≤ K * X ^ 3 + 8 * Real.log N * (A * X ^ 3) := by
        apply add_le_add
        · simpa using mul_le_mul_of_nonneg_left (le_trans hX hXpow) hK
        · gcongr
      _ = _ := by dsimp [B]; ring
  have hσre (t : ℝ) : (mellinLine519 N t).re = 1 / 2 + 1 / Real.log N := by
    simp only [mellinLine519, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hσim (t : ℝ) : (mellinLine519 N t).im = t := by
    simp only [mellinLine519, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hσlo (t : ℝ) : 1 / 2 < (mellinLine519 N t).re := by
    rw [hσre]
    linarith [one_div_pos.mpr hlogpos]
  have hσhi (t : ℝ) : (mellinLine519 N t).re ≤ 2 := by
    rw [hσre]
    have h : 1 / Real.log N ≤ (3 : ℝ) / 2 := (div_le_iff₀ hlogpos).mpr (by linarith)
    linarith
  let M : ℝ → ℂ := fun t => G (mellinLine519 N t)
  let f : ℝ → ℂ := fun t => DirichletCharacter.LFunction χ (mellinLine519 N t)
  let P : ℝ → ℂ := fun t => Complex.log (f t)
  have hline : Continuous (mellinLine519 N) := by unfold mellinLine519; fun_prop
  have hf : Continuous f := (DirichletCharacter.differentiable_LFunction hχ).continuous.comp hline
  have hMc : Continuous M := hGd.continuousOn.comp_continuous hline hσlo
  have hExp (t : ℝ) : Complex.exp (M t) = f t :=
    exp_G_eq_LFunction_b1122x χ hχ G hGd hGs (mellinLine519 N t) (hσlo t)
  have hMeas : Measurable P := Complex.measurable_log.comp hf.measurable
  let C := B * (Real.log N + 1) ^ 3
  have hMpoly (t : ℝ) : ‖M t‖ ≤ C * (1 + |t|) ^ 3 := by
    have h := hGbound (mellinLine519 N t) (hσre t).ge (hσhi t)
    rw [hσim] at h
    obtain ⟨hl0, hl1⟩ := log_poly_b1122x N hN2 t
    calc
      _ ≤ B * Real.log ((N : ℝ) * (|t| + 2)) ^ 3 := h
      _ ≤ B * ((Real.log N + 1) * (1 + |t|)) ^ 3 := by gcongr
      _ = _ := by dsimp [C]; ring
  have hPpoly (t : ℝ) : ‖P t‖ ≤ (C + Real.pi) * (1 + |t|) ^ 3 := by
    calc
      _ ≤ |(Complex.log (f t)).re| + |(Complex.log (f t)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ‖M t‖ + Real.pi := by
        rw [Complex.log_re, Complex.log_im, ← hExp t, Complex.norm_exp, Real.log_exp]
        exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_arg_le_pi _)
      _ ≤ C * (1 + |t|) ^ 3 + Real.pi := add_le_add_left (hMpoly t) _
      _ ≤ _ := by
        rw [add_mul]
        have h : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
        linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hMoment := (gamma_mellin_exponential_moment774 N hN2 hMc.measurable hMpoly).add
    (gamma_mellin_exponential_moment774 N hN2 hMeas hPpoly)
  intro ε hε
  by_contra! heq
  have hTransforms : ∀ᶠ α : ℝ in 𝓝 0, mellinU519 N M α = mellinU519 N P α := by
    have hnear : ∀ᶠ α : ℝ in 𝓝 0, |α| < ε := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt
          continuousAt_const (show |(0 : ℝ)| < ε by simpa using hε)
    filter_upwards [hnear] with α hα
    have h := characterPrime_sub_mellin_holomorphic774 N hN2 χ G hGd hGs B hGbound α
    have hp := heq α hα
    change characterPrime519 χ N α - mellinU519 N P α = _ at hp
    change characterPrime519 χ N α - mellinU519 N M α = _ at h
    linear_combination hp - h
  have hSame (t : ℝ) (ht : (f t).im ≠ 0) : M t = P t := by
    refine mellin_agrees_at_continuity774 N hN2 hMc.measurable hMeas
      (by positivity : 0 < Real.pi / 4) ?_ hTransforms hMc.continuousAt ?_
    · refine hMoment.congr (ae_of_all _ fun u => ?_)
      simp only [Pi.add_apply, mul_add]
    · exact hf.continuousAt.clog (Complex.mem_slitPlane_iff.mpr (Or.inr ht))
  exact (log_disagrees_at_endpoint774 hab hNre hNa hNb hMc.continuousOn
    (fun t _ => hExp t)).elim (fun h => h (hSame a hNa.ne))
      (fun h => h (hSame b hNb.ne'))

/-- Strict critical line signs give a failure in every neighborhood of phase
zero for all sufficiently large N under GRH. -/
theorem mellin_log_expansion519_fails_of_critical_segment774 (hGRH : LeanLab.DERZ1997.GRH)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a b : ℝ} (hab : a ≤ b)
    (hre : ∀ t ∈ Icc a b,
      (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re < 0)
    (ha : (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (a : ℂ) * Complex.I)).im < 0)
    (hb : 0 < (DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)).im) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, |α| < ε ∧
      characterPrime519 χ N α -
          mellinU519 N (fun t : ℝ => Complex.log
            (DirichletCharacter.LFunction χ (mellinLine519 N t))) α
        ≠ -∑' p : Nat.Primes, ∑' k : ℕ,
          (((k : ℂ) + 2)⁻¹ * χ ((p : ℕ) ^ (k + 2)) *
            (Real.exp (-(((p : ℕ) : ℝ) ^ (k + 2) / (N : ℝ))) : ℂ) *
              Complex.exp
                ((-(2 * Real.pi * α * (((p : ℕ) : ℝ) ^ (k + 2))) : ℝ) * Complex.I)) := by
  have hL := (DirichletCharacter.differentiable_LFunction hχ).continuous
  filter_upwards [negative_segment_eventually_mellin774 hL hre ha hb,
    eventually_ge_atTop (3 : ℕ)] with N hsign hN
  exact mellin_log_expansion519_fails_of_line_segment774 hGRH N hN q χ hχ hab
    hsign.1 hsign.2.1 hsign.2.2

end LeanLab.Linnik1951.Task519
