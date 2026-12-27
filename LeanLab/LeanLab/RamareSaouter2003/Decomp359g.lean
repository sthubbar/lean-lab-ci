import LeanLab.RamareSaouter2003.Decomp290b
import LeanLab.RamareSaouter2003.HelpersMain_k7q2
import LeanLab.RamareSaouter2003.Decomp419bAuxC_r8m4

/-!
Rosser 1941 pp. 223 and 224, Theorem 19 and its written proof.
The cited argument is Backlund pp. 354 to 375, especially displays 44 to 50.
The gamma argument is represented by the integral of the logarithmic derivative
along the vertical line with real part one quarter, starting at height zero.
This fixes the continuous argument used by Rosser, rather than a principal value.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RamareSaouter2003.Decomp359g

open Real

/-- Rosser p. 224, the symmetrized N-th power used in Theorem 19. -/
noncomputable def poweredZeta (T : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  (riemannZeta (z + 5 / 4 + T * Complex.I) ^ N +
    riemannZeta (z + 5 / 4 - T * Complex.I) ^ N) / 2

/-- Rosser p. 224, S of T. The gamma argument is continuously normalized
by integrating Gamma prime divided by Gamma from the positive real axis. -/
noncomputable def gammaRemainder (T : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..(T / 2),
    (deriv Complex.Gamma (1 / 4 + y * Complex.I) /
      Complex.Gamma (1 / 4 + y * Complex.I)).re) -
    T / 2 * Real.log (T / 2) + T / 2 + π / 8

/-- Rosser pp. 223 and 224, the displayed powered Jensen functional
without the constant k divided by N. Here r = 1.32 and q = log of 4r/3. -/
noncomputable def jensenFunctional (T : ℝ) (N : ℕ) : ℝ :=
  (∫ φ in (0 : ℝ)..π,
    Real.log ‖poweredZeta T N ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) /
      (2 * π * Real.log (4 * 1.32 / 3) * N) +
    1 / 2 + 4 / (π * T) -
    Real.log ‖poweredZeta T N 0‖ / (2 * Real.log (4 * 1.32 / 3) * N) +
    |gammaRemainder T| / π


/-! ### Private helper lemmas for the powered Jensen estimate (tag _k7q2). -/

open Complex MeasureTheory

private theorem phase_return_k7q2 (θ : ℝ) (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, L < N ∧ |Real.cos ((N : ℝ) * θ) - 1| < ε := by
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hpi)
  let ξ := ((L + 1 : ℕ) : ℝ) * θ / (2 * Real.pi)
  obtain ⟨k, hk, _, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le ξ
    (by omega : 0 < n + 1)
  let N := k * (L + 1)
  let j : ℤ := round ((k : ℝ) * ξ)
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    nlinarith
  · have hsmall : 1 / ((n + 1 : ℕ) + 1 : ℝ) < ε / (2 * Real.pi) := by
      apply lt_of_le_of_lt _ hn
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    have hid : (N : ℝ) * θ - (j : ℝ) * (2 * Real.pi) =
        (2 * Real.pi) * ((k : ℝ) * ξ - (j : ℝ)) := by
      dsimp [N, ξ]
      push_cast
      field_simp
    have hdist : |(N : ℝ) * θ - (j : ℝ) * (2 * Real.pi)| < ε := by
      rw [hid, abs_mul, abs_of_pos hpi]
      have hb := mul_lt_mul_of_pos_left (happrox.trans_lt hsmall) hpi
      have hc : (2 * Real.pi) * (ε / (2 * Real.pi)) = ε := by field_simp
      rwa [hc] at hb
    have hcos := Real.abs_cos_sub_cos_le ((N : ℝ) * θ - (j : ℝ) * (2 * Real.pi)) 0
    simp only [Real.cos_sub_int_mul_two_pi, Real.cos_zero, sub_zero] at hcos
    exact hcos.trans_lt hdist

private theorem normalized_power_return_k7q2 (z : ℂ) (hz : z ≠ 0) (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, L < N ∧ |(z ^ N).re / ‖z‖ ^ N - 1| < ε := by
  obtain ⟨N, hN, hcos⟩ := phase_return_k7q2 z.arg L ε hε
  refine ⟨N, hN, ?_⟩
  have hp : z ^ N = ((‖z‖ ^ N : ℝ) : ℂ) *
      Complex.exp ((((N : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
    calc
      z ^ N = ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) ^ N := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
        congr 2
        push_cast
        ring
  have hre : (z ^ N).re = ‖z‖ ^ N * Real.cos ((N : ℝ) * z.arg) := by
    rw [hp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hn : ‖z‖ ^ N ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hratio : (z ^ N).re / ‖z‖ ^ N = Real.cos ((N : ℝ) * z.arg) := by
    rw [hre]
    field_simp
  rwa [hratio]

private theorem powered_center_eq_k7q2 (T : ℝ) (N : ℕ) :
    poweredZeta T N 0 =
      (((riemannZeta (5 / 4 + T * Complex.I) ^ N).re : ℝ) : ℂ) := by
  have hc : (5 / 4 - T * Complex.I : ℂ) =
      starRingEnd ℂ (5 / 4 + T * Complex.I) := by
    have hq : (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by norm_num
    simp only [hq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]
  unfold poweredZeta
  simp only [zero_add, hc, riemannZeta_conj]
  rw [← map_pow, Complex.add_conj]
  push_cast
  ring

private theorem powered_center_return_k7q2 (T : ℝ) (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, L < N ∧ poweredZeta T N 0 ≠ 0 ∧
      |(poweredZeta T N 0).re /
        ‖riemannZeta (5 / 4 + T * Complex.I)‖ ^ N - 1| < ε := by
  let z := riemannZeta (5 / 4 + T * Complex.I)
  have hz : z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  obtain ⟨N, hN, hret⟩ := normalized_power_return_k7q2 z hz L (min ε (1 / 2)) (by positivity)
  have hden : 0 < ‖z‖ ^ N := pow_pos (norm_pos_iff.mpr hz) _
  have hlo := (abs_lt.mp hret).1
  have hmin : min ε (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hratio : 0 < (z ^ N).re / ‖z‖ ^ N := by linarith
  have hpos : 0 < (z ^ N).re := by
    have h := mul_pos hratio hden
    rwa [div_mul_cancel₀ _ hden.ne'] at h
  refine ⟨N, hN, ?_, ?_⟩
  · rw [powered_center_eq_k7q2]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  · rw [powered_center_eq_k7q2, Complex.ofReal_re]
    exact hret.trans_le (min_le_left _ _)


private theorem powered_log_integrable_k7q2 (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) :
    IntervalIntegrable (fun φ : ℝ =>
      Real.log ‖poweredZeta T N ((1.32 : ℂ) * Complex.exp (φ * I))‖) volume 0 π := by
  have hanalytic : AnalyticOnNhd ℂ (poweredZeta T N)
      (Metric.sphere 0 |(1.32 : ℝ)|) := by
    intro z hz
    have hn : ‖z‖ = (1.32 : ℝ) := by simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos (by norm_num : (0 : ℝ) < 1.32)] using hz
    have hplus : z + 5 / 4 + T * I ≠ 1 := by
      intro hh
      have he := congrArg Complex.im hh
      have hab := Complex.abs_im_le_norm z
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div,
        add_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, Complex.one_im] at he
      have hm : |z.im| = T := by rw [show z.im = -T by linarith, abs_neg, abs_of_nonneg (by linarith)]
      rw [hm, hn] at hab
      linarith
    have hminus : z + 5 / 4 - T * I ≠ 1 := by
      intro hh
      have he := congrArg Complex.im hh
      have hab := Complex.abs_im_le_norm z
      simp only [Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat,
        zero_div, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, Complex.one_im] at he
      have hm : |z.im| = T := by rw [show z.im = T by linarith, abs_of_nonneg (by linarith)]
      rw [hm, hn] at hab
      linarith
    have hp : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 5 / 4 + T * I)) z := by
      exact (analyticOn_riemannZeta _ hplus).comp (f := fun w : ℂ => w + 5 / 4 + T * I) (x := z)
        ((analyticAt_id.add analyticAt_const).add analyticAt_const)
    have hm : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 5 / 4 - T * I)) z := by
      exact (analyticOn_riemannZeta _ hminus).comp (f := fun w : ℂ => w + 5 / 4 - T * I) (x := z)
        ((analyticAt_id.add analyticAt_const).sub analyticAt_const)
    exact (hp.pow N |>.add (hm.pow N)).div_const
  have hfull := hanalytic.meromorphicOn.circleIntegrable_log_norm
  have hhalf := hfull.mono_set (show Set.uIcc (0 : ℝ) π ⊆ Set.uIcc 0 (2 * π) by
    simp only [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * π by positivity)]
    exact Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
  simpa only [circleMap, zero_add, add_zero, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofScientific] using hhalf


private theorem center_log_lower_k7q2 (T : ℝ) (N : ℕ)
    (hret : |(poweredZeta T N 0).re /
      ‖riemannZeta (5 / 4 + T * Complex.I)‖ ^ N - 1| < (1 / 2 : ℝ)) :
    (N : ℝ) * Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ - Real.log 2 ≤
      Real.log ‖poweredZeta T N 0‖ := by
  let z := riemannZeta (5 / 4 + T * Complex.I)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hden : 0 < ‖z‖ ^ N := pow_pos hzp _
  have hhalf : (1 / 2 : ℝ) < (poweredZeta T N 0).re / ‖z‖ ^ N := by
    have hh := (abs_lt.mp hret).1
    dsimp only [z] at hden ⊢
    linarith
  have hnorm : ‖z‖ ^ N / 2 ≤ ‖poweredZeta T N 0‖ := by
    have hh := (lt_div_iff₀ hden).mp hhalf
    have hr := Complex.re_le_norm (poweredZeta T N 0)
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < ‖z‖ ^ N / 2) hnorm
  rw [Real.log_div (by positivity : ‖z‖ ^ N ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_pow] at hlog
  exact hlog



private theorem far_right_k7q2 : ∀ (s : ℂ), 5 / 4 ≤ s.re → ‖riemannZeta s‖ ≤ max 1 ‖riemannZeta (s.re : ℂ)‖ :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.far_right_k7q2
private theorem correction_pos_k7q2 : ∀ (t : ℝ), 50 ≤ t → 0 < t ^ 2 - 4 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.correction_pos_k7q2
private theorem correction_antitone_k7q2 : ∀ (a b : ℝ), 50 ≤ a → a ≤ b → b ^ 2 / (b ^ 2 - 4) ≤ a ^ 2 / (a ^ 2 - 4) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.correction_antitone_k7q2
private theorem right54_error_budget_k7q2 : ∀ (t : ℝ), 50 ≤ t → -Real.log 3 + Real.eulerMascheroniConstant + 4 / t + 3 / (4 * t) * Real.sqrt (1 + 9 / (4 * t ^ 2)) + (3 / 8) * Real.sqrt ((1 + 9 / (4 * t ^ 2)) * (1 + 25 / (4 * t ^ 2))) ≤ (-0.048 : ℝ) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.right54_error_budget_k7q2
private theorem zeta_norm_le_three_k7q2 : ∀ (σ t : ℝ), (3 / 2 : ℝ) ≤ σ → ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ 3 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.zeta_norm_le_three_k7q2
private theorem right54_log_room_k7q2 : ∀ (t : ℝ), 50 ≤ t → (3 : ℝ) ≤ Real.log t - 0.048 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.right54_log_room_k7q2
private theorem sqrt_height_scale_k7q2 : ∀ (t a : ℝ), 0 < t → 0 ≤ a → Real.sqrt (t ^ 2 + a / 4) = t * Real.sqrt (1 + a / (4 * t ^ 2)) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.sqrt_height_scale_k7q2
private theorem sqrt_height_product_k7q2 : ∀ (t : ℝ), 0 < t → Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) = t ^ 2 * Real.sqrt ((1 + 9 / (4 * t ^ 2)) * (1 + 25 / (4 * t ^ 2))) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.sqrt_height_product_k7q2
private theorem euler_cutoff_bounds_k7q2 : ∀ (t : ℝ), 50 ≤ t → 1 ≤ Nat.floor (t / 3) + 1 ∧ t / 3 < ((Nat.floor (t / 3) + 1 : ℕ) : ℝ) ∧ ((Nat.floor (t / 3) + 1 : ℕ) : ℝ) ≤ t / 3 + 1 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.euler_cutoff_bounds_k7q2
private theorem euler_cutoff_log_k7q2 : ∀ (t n : ℝ), 50 ≤ t → 0 < n → n ≤ t / 3 + 1 → Real.log n ≤ Real.log t - Real.log 3 + 3 / t :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.euler_cutoff_log_k7q2
private theorem euler_cutoff_inverse_k7q2 : ∀ (t n : ℝ), 0 < t → 0 < n → t / 3 ≤ n → 1 / n ^ 2 ≤ 9 / t ^ 2 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.euler_cutoff_inverse_k7q2
private theorem boundary73_k7q2 : ∀ (σ : ℝ), σ ∈ Set.Icc (1 / 2 : ℝ) 1 → ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤ 0.9964 * ((25 : ℝ) / π) ^ ((1 - σ) / 2) * Real.log 50 :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.boundary73_k7q2 (fun σ : ℝ => (∑ n ∈ Finset.Icc (1 : ℕ) 9, (1 : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 50 * I)) + 1 / (2 * (10 : ℂ) ^ ((σ : ℂ) + 50 * I))) (by intro σ; rfl)
private theorem euler8_bernoulli_bound_k7q2 : ∀ (n : ℕ), 1 ≤ n → ∀ (σ t : ℝ), σ ∈ Set.Icc (1 : ℝ) (3 / 2) → 50 ≤ t → ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ (harmonic (n - 1) : ℝ) + 1 / (2 * (n : ℝ)) + 1 / t + Real.sqrt (t ^ 2 + 9 / 4) / (12 * (n : ℝ) ^ 2) + Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / (24 * (n : ℝ) ^ 2) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.euler8_bernoulli_bound_k7q2
private theorem euler8_from_bernoulli_k7q2 : ∀ (n : ℕ), 1 ≤ n → ∀ (σ t : ℝ), σ ∈ Set.Icc (1 : ℝ) (3 / 2) → 50 ≤ t → ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / t + Real.sqrt (t ^ 2 + 9 / 4) / (12 * (n : ℝ) ^ 2) + Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / (24 * (n : ℝ) ^ 2) :=
  LeanLab.RamareSaouter2003.Helpers537a_k7q2.euler8_from_bernoulli_k7q2
private theorem euler8_truncation_bound_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (n : ℕ) (hn : 1 ≤ n) (σ t : ℝ)
    (hσ : σ ∈ Set.Icc (1 : ℝ) (3 / 2)) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / t +
        Real.sqrt (t ^ 2 + 9 / 4) / (12 * (n : ℝ) ^ 2) +
        Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / (24 * (n : ℝ) ^ 2) := by
  exact euler8_from_bernoulli_k7q2 n hn σ t hσ ht
private theorem right54_from_euler8_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ t : ℝ)
    (hσ : σ ∈ Set.Icc (1 : ℝ) (3 / 2)) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.log t - 0.048 := by
  set n : ℕ := Nat.floor (t / 3) + 1
  obtain ⟨hn, hlo, hhi⟩ := euler_cutoff_bounds_k7q2 t ht
  have hn' : 1 ≤ n := hn
  have htpos : 0 < t := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := euler_cutoff_log_k7q2 t n ht hnpos hhi
  have hinv := euler_cutoff_inverse_k7q2 t n htpos hnpos hlo.le
  have ha := sqrt_height_scale_k7q2 t 9 htpos (by norm_num)
  have hb := sqrt_height_product_k7q2 t htpos
  have hterm1 : Real.sqrt (t ^ 2 + 9 / 4) / (12 * (n : ℝ) ^ 2) ≤
      3 / (4 * t) * Real.sqrt (1 + 9 / (4 * t ^ 2)) := by
    calc
      _ = Real.sqrt (t ^ 2 + 9 / 4) / 12 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ Real.sqrt (t ^ 2 + 9 / 4) / 12 * (9 / t ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by
        rw [ha]
        field_simp [htpos.ne']
        <;> ring
  have hterm2 : Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / (24 * (n : ℝ) ^ 2) ≤
      (3 / 8) * Real.sqrt ((1 + 9 / (4 * t ^ 2)) * (1 + 25 / (4 * t ^ 2))) := by
    calc
      _ = Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / 24 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) / 24 * (9 / t ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by
        rw [hb]
        field_simp [htpos.ne']
        <;> ring
  have hz := (euler8_truncation_bound_k7q2 logEnv hlogEnv) n hn' σ t hσ ht
  have he := right54_error_budget_k7q2 t ht
  have hsum : 3 / t + 1 / t = (4 : ℝ) / t := by ring
  linarith
private theorem backlund54_from_euler8_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ t : ℝ) (hσ : 1 ≤ σ) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.log t - 0.048 := by
  by_cases hhi : σ ≤ 3 / 2
  · exact (right54_from_euler8_k7q2 logEnv hlogEnv) σ t ⟨hσ, hhi⟩ ht
  · exact (zeta_norm_le_three_k7q2 σ t (le_of_not_ge hhi)).trans (right54_log_room_k7q2 t ht)
private theorem backlund54_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ t : ℝ) (hσ : 1 ≤ σ) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.log t - 0.048 := by
  exact (backlund54_from_euler8_k7q2 logEnv hlogEnv) σ t hσ ht
private theorem boundary54_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ : ℝ) (hσ : 1 ≤ σ) :
    ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤ Real.log 50 - 0.048 :=
  (backlund54_k7q2 logEnv hlogEnv) σ 50 hσ (by norm_num)
private theorem strip56_of_boundary_k7q2
    (h54 : ∀ σ t : ℝ, 1 ≤ σ → 50 ≤ t →
      ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.log t - 0.048)
    (h50 : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤
        0.9964 * ((25 : ℝ) / π) ^ ((1 - σ) / 2) * Real.log 50)
    (σ t : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      t ^ 2 / (t ^ 2 - 4) * (t / (2 * π)) ^ ((1 - σ) / 2) * Real.log t := by
  exact LeanLab.RamareSaouter2003.Decomp563c.strip56_of_boundary h54 h50 σ t hσ ht
private theorem backlund56_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ t : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      t ^ 2 / (t ^ 2 - 4) * (t / (2 * π)) ^ ((1 - σ) / 2) * Real.log t :=
  strip56_of_boundary_k7q2 (backlund54_k7q2 logEnv hlogEnv) boundary73_k7q2 σ t hσ ht
private theorem boundary56_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤
      (625 / 624 : ℝ) * (25 / π) ^ ((1 - σ) / 2) * Real.log 50 := by
  have h := (backlund56_k7q2 logEnv hlogEnv) σ 50 hσ (by norm_num)
  have hb : (50 : ℝ) / (2 * π) = 25 / π := by ring
  norm_num [hb] at h ⊢
  exact h
private theorem norm_zeta_I_mul_sqrt_k7q2 (t : ℝ) (ht : 0 < t) :
    ‖riemannZeta ((t : ℂ) * I)‖ * Real.sqrt (2 * π / t) ≤
      ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
  have hsne : ∀ n : ℕ, ((t : ℂ) * I) ≠ -(n : ℂ) := by
    intro n h
    have h2 := congr_arg Complex.im h
    simp at h2
    linarith
  have hsne1 : ((t : ℂ) * I) ≠ 1 := by
    intro h
    have h2 := congr_arg Complex.im h
    simp at h2
    linarith
  have hfe := riemannZeta_one_sub (s := (t : ℂ) * I) hsne hsne1
  have hC : ‖Complex.cos (π * ((t : ℂ) * I) / 2)‖ = Real.cosh (π * t / 2) := by
    have he : π * ((t : ℂ) * I) / 2 = (((π * t / 2 : ℝ)) : ℂ) * I := by push_cast; ring
    rw [he, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)]
  have hG : ‖Complex.Gamma ((t : ℂ) * I)‖ ^ 2 = π / (t * Real.sinh (π * t)) := by
    have hne0 : ((t : ℂ) * I) ≠ 0 := by
      intro h
      have h2 := congr_arg Complex.im h
      simp at h2
      linarith
    have h1 : Complex.Gamma (1 + (t : ℂ) * I) =
        ((t : ℂ) * I) * Complex.Gamma ((t : ℂ) * I) := by
      rw [add_comm (1 : ℂ) ((t : ℂ) * I)]
      exact Complex.Gamma_add_one _ hne0
    have h2 := LeanLab.PNTPort.ZetaZeros.normSq_Gamma_one t (ne_of_gt ht)
    rw [h1, norm_mul, show ‖((t : ℂ) * I)‖ = t by
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht], mul_pow] at h2
    have hsh : 0 < Real.sinh (π * t) := Real.sinh_pos_iff.mpr (by positivity)
    have hshne : Real.sinh (π * t) ≠ 0 := ne_of_gt hsh
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp at h2
    rw [eq_div_iff (by positivity : t * Real.sinh (π * t) ≠ 0)]
    rw [show Real.sinh (π * t) = Real.sinh (t * π) by rw [mul_comm]]
    linear_combination h2
  have hprod : ‖riemannZeta (1 - (t : ℂ) * I)‖
      = 2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2)
        * ‖riemannZeta ((t : ℂ) * I)‖ := by
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul]
    have hbase : ‖(2 * (π : ℂ)) ^ (-((t : ℂ) * I))‖ = 1 := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hre : (-((t : ℂ) * I)).re = 0 := by simp
      rw [hre, Real.rpow_zero]
    rw [hbase, hC, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hconj : ‖riemannZeta (1 - (t : ℂ) * I)‖ = ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
    have h : (1 : ℂ) - (t : ℂ) * I = starRingEnd ℂ (1 + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [h, riemannZeta_conj, Complex.norm_conj]
  have hch : Real.sinh (π * t) ≤ 2 * Real.cosh (π * t / 2) ^ 2 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (π * t / 2) * Real.exp (π * t / 2) = Real.exp (π * t) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(π * t / 2)) * Real.exp (-(π * t / 2)) = Real.exp (-(π * t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [← h1, ← h2]
    have hx : (0:ℝ) < Real.exp (π * t / 2) := Real.exp_pos _
    have hy : (0:ℝ) < Real.exp (-(π * t / 2)) := Real.exp_pos _
    have hx1 : (1:ℝ) ≤ Real.exp (π * t / 2) := Real.one_le_exp (by positivity)
    nlinarith [hx, hy, hx1, mul_pos hx hy]
  have hbnd : Real.sqrt (2 * π / t) ≤
      2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hshpos : 0 < Real.sinh (π * t) := Real.sinh_pos_iff.mpr (by positivity)
    have hexp : (2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2)) ^ 2
        = 4 * (π / (t * Real.sinh (π * t))) * Real.cosh (π * t / 2) ^ 2 := by
      rw [mul_pow, mul_pow, hG]; ring
    rw [hexp]
    have hkey : 2 * π * Real.sinh (π * t) ≤ 2 * π * (2 * Real.cosh (π * t / 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hch (by positivity)
    have htne : t ≠ 0 := ne_of_gt ht
    have hshne : Real.sinh (π * t) ≠ 0 := ne_of_gt hshpos
    field_simp
    nlinarith [hkey]
  calc ‖riemannZeta ((t : ℂ) * I)‖ * Real.sqrt (2 * π / t)
      ≤ ‖riemannZeta ((t : ℂ) * I)‖ *
          (2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2)) :=
        mul_le_mul_of_nonneg_left hbnd (norm_nonneg _)
    _ = ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
        have e : ‖riemannZeta ((t : ℂ) * I)‖ *
              (2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2))
            = 2 * ‖Complex.Gamma ((t : ℂ) * I)‖ * Real.cosh (π * t / 2)
              * ‖riemannZeta ((t : ℂ) * I)‖ := by ring
        rw [e, ← hprod, hconj]
private theorem norm_zeta_at_zero_re_k7q2 (t : ℝ) (ht : 50 ≤ t) :
    ‖riemannZeta ((t : ℂ) * I)‖ ≤
      (t / (2 * π)) ^ (1 / 2 : ℝ) * (1 + 1 / (2 * t ^ 2)) *
        ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
  have htpos : 0 < t := by linarith
  have h := norm_zeta_I_mul_sqrt_k7q2 t htpos
  set r : ℝ := Real.sqrt (t / (2 * π)) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * π / t) = r⁻¹ := by
    rw [hr, ← Real.sqrt_inv]
    congr 1
    field_simp
  rw [hsq] at h
  have h2 : ‖riemannZeta ((t : ℂ) * I)‖ ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ * r := by
    have hm := mul_le_mul_of_nonneg_right h hrpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hrpos.ne', mul_one] at hm
  have hfac : r ≤ r * (1 + 1 / (2 * t ^ 2)) := by
    have hp : (1 : ℝ) ≤ 1 + 1 / (2 * t ^ 2) := by
      have h0 : (0 : ℝ) < 1 / (2 * t ^ 2) := by positivity
      linarith
    exact le_mul_of_one_le_right hrpos.le hp
  calc ‖riemannZeta ((t : ℂ) * I)‖ ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ * r := h2
    _ ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ * (r * (1 + 1 / (2 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ = (t / (2 * π)) ^ (1 / 2 : ℝ) * (1 + 1 / (2 * t ^ 2)) *
          ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
        rw [hr, Real.sqrt_eq_rpow]; ring
private theorem norm_zeta_at_zero_re_log_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (t : ℝ) (ht : 50 ≤ t) :
    ‖riemannZeta ((t : ℂ) * I)‖ ≤ (t / (2 * π)) ^ (1 / 2 : ℝ) * Real.log t := by
  have htpos : 0 < t := by linarith
  have h1 := norm_zeta_at_zero_re_k7q2 t ht
  have h2 := (backlund54_k7q2 logEnv hlogEnv) 1 t le_rfl ht
  have h3 : (1 + 1 / (2 * t ^ 2)) * (Real.log t - 0.048) ≤ Real.log t := by
    have hL : Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos htpos
      linarith
    have hlt : Real.log t / (2 * t ^ 2) ≤ 0.048 := by
      have h4 : Real.log t / (2 * t ^ 2) ≤ t / (2 * t ^ 2) :=
        div_le_div_of_nonneg_right hL (by positivity)
      have he : t / (2 * t ^ 2) = 1 / (2 * t) := by
        field_simp
      rw [he] at h4
      have h5 : 1 / (2 * t) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have key : (1 + 1 / (2 * t ^ 2)) * (Real.log t - 0.048)
        = Real.log t + (Real.log t / (2 * t ^ 2) - 0.048 - 0.048 / (2 * t ^ 2)) := by
      field_simp
      ring
    rw [key]
    have h7 : Real.log t / (2 * t ^ 2) - 0.048 ≤ 0 := by linarith
    have h8 : (0 : ℝ) < 0.048 / (2 * t ^ 2) := by positivity
    linarith
  calc ‖riemannZeta ((t : ℂ) * I)‖
      ≤ (t / (2 * π)) ^ (1 / 2 : ℝ) * (1 + 1 / (2 * t ^ 2)) *
          ‖riemannZeta (1 + (t : ℂ) * I)‖ := h1
    _ ≤ (t / (2 * π)) ^ (1 / 2 : ℝ) * (1 + 1 / (2 * t ^ 2)) *
          (Real.log t - 0.048) := by
        apply mul_le_mul_of_nonneg_left h2
        positivity
    _ ≤ (t / (2 * π)) ^ (1 / 2 : ℝ) * Real.log t := by
        have hb : (0 : ℝ) ≤ (t / (2 * π)) ^ (1 / 2 : ℝ) := by positivity
        nlinarith [h3, hb]
private theorem reflection76_k7q2 (σ t : ℝ) (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 0) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * π)) ^ (1 / 2 - σ) * (1 + 1 / (2 * t ^ 2)) *
        ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ := by
  exact LeanLab.RamareSaouter2003.Decomp563b.reflection76 σ t hσ ht
private theorem saving_absorbs_k7q2 (t : ℝ) (ht : 50 ≤ t) :
    (1 + 1 / (2 * t ^ 2)) * (Real.log t - 0.048) ≤ Real.log t := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < 2 * t ^ 2 := by positivity
  have hl := Real.log_le_sub_one_of_pos ht0
  have he : Real.log t - 0.048 ≤ 0.048 * (2 * t ^ 2) := by nlinarith
  have hdiv := (div_le_iff₀ hd).mpr he
  calc
    _ = Real.log t - 0.048 + (Real.log t - 0.048) / (2 * t ^ 2) := by ring
    _ ≤ Real.log t := by linarith
private theorem backlund77_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ t : ℝ) (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 0) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * π)) ^ (1 / 2 - σ) * Real.log t := by
  have hz := (backlund54_k7q2 logEnv hlogEnv) (1 - σ) t (by linarith [hσ.2]) ht
  have hp : 0 ≤ (t / (2 * π)) ^ (1 / 2 - σ) := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ _ := reflection76_k7q2 σ t hσ ht
    _ ≤ (t / (2 * π)) ^ (1 / 2 - σ) * (1 + 1 / (2 * t ^ 2)) *
        (Real.log t - 0.048) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (t / (2 * π)) ^ (1 / 2 - σ) *
        ((1 + 1 / (2 * t ^ 2)) * (Real.log t - 0.048)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (saving_absorbs_k7q2 t ht) hp
private theorem boundary77_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ : ℝ) (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 0) :
    ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤
      (25 / π : ℝ) ^ (1 / 2 - σ) * Real.log 50 := by
  have h := (backlund77_k7q2 logEnv hlogEnv) σ 50 hσ (by norm_num)
  have hb : (50 : ℝ) / (2 * π) = 25 / π := by ring
  simpa [hb] using h
private theorem norm_zeta_abs_height_k7q2 (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ =
      ‖riemannZeta ((σ : ℂ) + |t| * I)‖ := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · have hc : ((σ : ℂ) + |t| * I) = starRingEnd ℂ ((σ : ℂ) + t * I) := by
      simp [abs_of_neg (lt_of_not_ge ht), map_add, map_mul] <;> ring
    rw [hc, riemannZeta_conj, Complex.norm_conj]
private theorem circle_real_range_k7q2 (φ : ℝ) :
    5 / 4 + 1.32 * Real.cos φ ∈ Set.Icc (-0.07 : ℝ) 2.57 := by
  constructor <;> nlinarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
private theorem circle_height_range_k7q2 (T φ : ℝ) (hT : 1400 ≤ T) :
    (|1.32 * Real.sin φ + T| ∈ Set.Icc (T - 1.32) (T + 1.32)) ∧
    (|1.32 * Real.sin φ - T| ∈ Set.Icc (T - 1.32) (T + 1.32)) := by
  have hsinlo := Real.neg_one_le_sin φ
  have hsinhi := Real.sin_le_one φ
  rw [abs_of_nonneg (show 0 ≤ 1.32 * Real.sin φ + T by nlinarith),
    abs_of_nonpos (show 1.32 * Real.sin φ - T ≤ 0 by nlinarith)]
  constructor <;> constructor <;> nlinarith
private theorem critical_majorant_enlarge_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T t σ : ℝ) (hT : 1400 ≤ T)
    (ht : t ∈ Set.Icc (T - 1.32) (T + 1.32)) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    t ^ 2 / (t ^ 2 - 4) * (t / (2 * π)) ^ ((1 - σ) / 2) * Real.log t ≤
      (T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4) *
        ((T + 1.32) / (2 * π)) ^ ((1 - σ) / 2) * Real.log (T + 1.32) := by
  have ha : 50 ≤ T - 1.32 := by linarith
  have ht50 : 50 ≤ t := ha.trans ht.1
  have hdmin : 0 < (T - 1.32) ^ 2 - 4 := correction_pos_k7q2 (T - 1.32) ha
  have hcor := correction_antitone_k7q2 (T - 1.32) t ha ht.1
  have hpow : (t / (2 * π)) ^ ((1 - σ) / 2) ≤
      ((T + 1.32) / (2 * π)) ^ ((1 - σ) / 2) := by
    apply Real.rpow_le_rpow (by positivity)
    · exact div_le_div_of_nonneg_right ht.2 (by positivity)
    · linarith [hσ.2]
  have hlog : Real.log t ≤ Real.log (T + 1.32) :=
    Real.log_le_log (by linarith) ht.2
  exact mul_le_mul (mul_le_mul hcor hpow (by positivity) (by positivity)) hlog
    (Real.log_nonneg (by linarith)) (by positivity)
private theorem left_majorant_enlarge_k7q2 (T t σ : ℝ) (hT : 1400 ≤ T)
    (ht : t ∈ Set.Icc (T - 1.32) (T + 1.32)) (hσ : σ ≤ 0) :
    (t / (2 * π)) ^ (1 / 2 - σ) * Real.log t ≤
      ((T + 1.32) / (2 * π)) ^ (1 / 2 - σ) * Real.log (T + 1.32) := by
  have ht50 : 50 ≤ t := by linarith [ht.1]
  apply mul_le_mul
  · apply Real.rpow_le_rpow (by positivity)
    · exact div_le_div_of_nonneg_right ht.2 (by positivity)
    · linarith
  · exact Real.log_le_log (by linarith) ht.2
  · exact Real.log_nonneg (by linarith)
  · positivity
private theorem point_bound_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T φ t : ℝ) (hT : 1400 ≤ T)
    (ht : |t| ∈ Set.Icc (T - 1.32) (T + 1.32)) :
    ‖riemannZeta (((5 / 4 + 1.32 * Real.cos φ : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp (logEnv T φ) := by
  rw [norm_zeta_abs_height_k7q2]
  set σ : ℝ := 5 / 4 + 1.32 * Real.cos φ with hσdef
  have hlow : 50 ≤ |t| := by linarith [ht.1]
  have hlogpos : 0 < Real.log (T + 1.32) := Real.log_pos (by linarith)
  have hbase : 0 < (T + 1.32) / (2 * π) := by positivity
  rw [hlogEnv]
  change _ ≤ Real.exp (if 5 / 4 ≤ σ then
      Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
    else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
    else if 0 ≤ σ then
      Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
        (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
    else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))
  split_ifs with hright hmid hcrit
  · rw [max_eq_right hright, Real.exp_log (by positivity)]
    simpa using far_right_k7q2 ((σ : ℂ) + |t| * I) (by simpa using hright)
  · rw [Real.exp_log hlogpos]
    have hz := (backlund54_k7q2 logEnv hlogEnv) σ |t| hmid hlow
    have hl := Real.log_le_log (by linarith : 0 < |t|) ht.2
    linarith
  · have hcpos : 0 < (T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4) := by
      exact div_pos (by nlinarith) (correction_pos_k7q2 (T - 1.32) (by linarith))
    have hp : Real.exp ((1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π))) =
        ((T + 1.32) / (2 * π)) ^ ((1 - σ) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hbase]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hcpos, hp, Real.exp_log hlogpos]
    have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨hcrit, le_of_not_ge hmid⟩
    exact ((backlund56_k7q2 logEnv hlogEnv) σ |t| hσ hlow).trans ((critical_majorant_enlarge_k7q2 logEnv hlogEnv) T |t| σ hT ht hσ)
  · have hp : Real.exp ((1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π))) =
        ((T + 1.32) / (2 * π)) ^ (1 / 2 - σ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hbase]
    rw [Real.exp_add, hp, Real.exp_log hlogpos]
    have hrange := circle_real_range_k7q2 φ
    have hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
      change -1 / 2 ≤ σ ∧ σ ≤ 0
      constructor
      · dsimp [σ]; linarith [hrange.1]
      · exact le_of_not_ge hcrit
    exact ((backlund77_k7q2 logEnv hlogEnv) σ |t| hσ hlow).trans (left_majorant_enlarge_k7q2 T |t| σ hT ht hσ.2)
private theorem circle_bound_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T φ : ℝ) (hT : 1400 ≤ T) :
    ‖riemannZeta ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 + T * I)‖ ≤
      Real.exp (logEnv T φ) ∧
    ‖riemannZeta ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 - T * I)‖ ≤
      Real.exp (logEnv T φ) := by
  have hre : ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4).re =
      5 / 4 + 1.32 * Real.cos φ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    ring
  have him : ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4).im =
      1.32 * Real.sin φ := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  have hp : ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 + T * I) =
      (((5 / 4 + 1.32 * Real.cos φ : ℝ) : ℂ) + ((1.32 * Real.sin φ + T : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, sub_self, add_zero]
      exact hre
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      exact congrArg (fun x : ℝ => x + T) him
  have hm : ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 - T * I) =
      (((5 / 4 + 1.32 * Real.cos φ : ℝ) : ℂ) + ((1.32 * Real.sin φ - T : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        sub_self, add_zero]
      exact hre
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
        add_zero, zero_add]
      exact congrArg (fun x : ℝ => x - T) him
  rw [hp, hm]
  obtain ⟨htp, htm⟩ := circle_height_range_k7q2 T φ hT
  exact ⟨(point_bound_k7q2 logEnv hlogEnv) T φ _ hT htp, (point_bound_k7q2 logEnv hlogEnv) T φ _ hT htm⟩
private theorem circle_bound_bundle_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ =
      (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    (∀ (T φ : ℝ), 1400 ≤ T → φ ∈ Set.Icc (0 : ℝ) π →
      ‖riemannZeta ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 + T * I)‖ ≤
        Real.exp (logEnv T φ) ∧
      ‖riemannZeta ((1.32 : ℂ) * Complex.exp (φ * I) + 5 / 4 - T * I)‖ ≤
        Real.exp (logEnv T φ)) := by
  intro T φ hT hφ
  exact circle_bound_k7q2 logEnv hlogEnv T φ hT


private theorem circle_gamma_bound_k7q2 (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) (N : ℕ) (hN : 0 < N) :
    (∫ φ in (0 : ℝ)..π,
      Real.log ‖poweredZeta T N ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) /
        (2 * π * Real.log (4 * 1.32 / 3) * N) +
      1 / 2 + 4 / (π * T) + |gammaRemainder T| / π ≤
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 + Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ /
            (2 * Real.log (4 * 1.32 / 3)) := by
  have ht : 1400 ≤ T := hA.trans hT
  have hq : 0 < Real.log (4 * 1.32 / 3) := Real.log_pos (by norm_num)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < 2 * π * Real.log (4 * 1.32 / 3) := by positivity
  let logEnv : ℝ → ℝ → ℝ := fun T φ =>
    (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))
  have hlogEnv : ∀ (T φ : ℝ), logEnv T φ =
    (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))) := by
    intro T φ
    rfl
  obtain ⟨hlog_average_pow_le, hcenter_euler_lower, hlogEnvelope_nonneg,
    hlogEnvelope_integrable, henvelope_budget⟩ :=
    LeanLab.RamareSaouter2003.HelpersEnvC_k7q2.envC_bundle_k7q2 logEnv hlogEnv
  have hzeta_circle :=
    circle_bound_bundle_k7q2 logEnv hlogEnv
  have hgamma :=
    LeanLab.RamareSaouter2003.HelpersGamma_k7q2.gamma_remainder_bound_k7q2 T ht
  have hgamma' : |gammaRemainder T| ≤ 25 / (48 * T) := by
    simpa [gammaRemainder] using hgamma
  have hi := intervalIntegral.integral_mono_on Real.pi_pos.le
    (powered_log_integrable_k7q2 T ht N) ((hlogEnvelope_integrable T).const_mul (N : ℝ))
    (fun φ hφ => by
      obtain ⟨hp, hm⟩ := hzeta_circle T φ ht hφ
      exact hlog_average_pow_le _ _ N _ (hlogEnvelope_nonneg T φ ht) hp hm)
  rw [intervalIntegral.integral_const_mul] at hi
  have hdiv := div_le_div_of_nonneg_right hi (mul_pos hden hNR).le
  have hcancel : ((N : ℝ) * ∫ φ in (0 : ℝ)..π, logEnv T φ) /
      (2 * π * Real.log (4 * 1.32 / 3) * N) =
      (∫ φ in (0 : ℝ)..π, logEnv T φ) /
        (2 * π * Real.log (4 * 1.32 / 3)) := by field_simp
  rw [hcancel] at hdiv
  have hc := hcenter_euler_lower (5 / 4) T (by norm_num)
  norm_num only [show (2 : ℝ) * (5 / 4) = 5 / 2 by norm_num,
    Complex.ofReal_div, Complex.ofReal_ofNat] at hc
  have hcz : 0 < ‖riemannZeta (5 / 2) / riemannZeta (5 / 4)‖ := by
    apply norm_pos_iff.mpr
    exact div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log hcz hc) (by positivity : 0 ≤ 2 * Real.log (4 * 1.32 / 3))
  have hg := div_le_div_of_nonneg_right hgamma' Real.pi_pos.le
  have hid : 4 / (π * T) + (25 / (48 * T)) / π = 217 / (48 * π * T) := by ring
  have hb := henvelope_budget T ht
  rw [← hid] at hb
  linarith

private theorem powered_jensen_estimate_aux_k7q2 (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ K ≤ (N : ℝ) * ε ∧ poweredZeta T N 0 ≠ 0 ∧
      jensenFunctional T N ≤
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 + ε := by
  let q := Real.log (4 * 1.32 / 3)
  have hq : 0 < q := Real.log_pos (by norm_num)
  obtain ⟨L, hL⟩ := exists_nat_gt (max (K / ε) (Real.log 2 / (2 * q * ε)))
  obtain ⟨N, hN, hG, hret⟩ := powered_center_return_k7q2 T L (1 / 2) (by norm_num)
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hLN : (L : ℝ) < N := by exact_mod_cast hN
  have hKN : K ≤ (N : ℝ) * ε := by
    have hk := (le_max_left (K / ε) (Real.log 2 / (2 * q * ε))).trans hL.le
    have hh := (div_le_iff₀ hε).mp hk
    nlinarith
  have hsmall : Real.log 2 / (2 * q * N) ≤ ε := by
    have hk := (le_max_right (K / ε) (Real.log 2 / (2 * q * ε))).trans hL.le
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * q * ε)).mp hk
    apply (div_le_iff₀ (by positivity : 0 < 2 * q * N)).mpr
    have hm := mul_le_mul_of_nonneg_right hLN.le (by positivity : 0 ≤ 2 * q * ε)
    calc _ ≤ (L : ℝ) * (2 * q * ε) := hh
         _ ≤ (N : ℝ) * (2 * q * ε) := hm
         _ = _ := by ring
  have hcenter := center_log_lower_k7q2 T N hret
  have hcircle := circle_gamma_bound_k7q2 A T hA hFA hT N hN0
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hcenter)
    (by positivity : 0 ≤ 2 * q * N)
  have hcancel : (-(N : ℝ) * Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ + Real.log 2) /
        (2 * q * N) =
      -Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ / (2 * q) +
        Real.log 2 / (2 * q * N) := by
    field_simp [hq.ne', hNR.ne']
  refine ⟨N, hN0, hKN, hG, ?_⟩
  unfold jensenFunctional
  dsimp only [q] at hq hsmall hdiv hcancel
  rw [show -((N : ℝ) * Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ - Real.log 2) =
    -(N : ℝ) * Real.log ‖riemannZeta (5 / 4 + T * Complex.I)‖ + Real.log 2 by ring,
    hcancel] at hdiv
  simp only [neg_div] at hdiv
  linarith


/-! ### Cutoff transition helpers (tag _m9x4). -/

private theorem cutoff_root_exists_m9x4 :
    ∃ A : ℝ, 1400 ≤ A ∧ A ≤ 1500 ∧
      (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041 := by
  let F : ℝ → ℝ := fun T => T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8
  have hp : 0 < 2 * π := by positivity
  have he55 : (230 : ℝ) ≤ Real.exp 5.5 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5.5) 12
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have he5 : Real.exp 5 ≤ 150 := by
    calc
      Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) he1 _
      _ ≤ 150 := by norm_num
  have he02 : Real.exp 0.2 ≤ 1.25 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.2)
      (by norm_num : (0.2 : ℝ) < 1)
    norm_num at h ⊢
    exact h
  have he54 : Real.exp 5.4 ≤ 234.375 := by
    calc
      Real.exp 5.4 = Real.exp 5 * (Real.exp 0.2) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      _ ≤ 150 * (1.25 : ℝ) ^ 2 :=
        mul_le_mul he5 (pow_le_pow_left₀ (Real.exp_nonneg _) he02 _) (by positivity) (by norm_num)
      _ = 234.375 := by norm_num
  have hlq : (1400 : ℝ) / (2 * π) ≤ 224 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.pi_gt_d2]
  have hhq : (238 : ℝ) ≤ 1500 / (2 * π) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [Real.pi_lt_d2]
  have hll : Real.log ((1400 : ℝ) / (2 * π)) ≤ 5.5 :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (hlq.trans (by linarith))
  have hhl : 5.4 ≤ Real.log ((1500 : ℝ) / (2 * π)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (he54.trans (by linarith))
  have hlo : F 1400 ≤ 1041 := by
    dsimp only [F]
    have hm := mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ 1400 / (2 * π))
    nlinarith
  have hhi : 1041 ≤ F 1500 := by
    dsimp only [F]
    have hm := mul_le_mul_of_nonneg_left hhl (by positivity : (0 : ℝ) ≤ 1500 / (2 * π))
    nlinarith
  have hc : ContinuousOn F (Set.Icc 1400 1500) := by
    apply ContinuousOn.add_const
    apply ContinuousOn.sub
    · apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.log (by fun_prop)
      intro T hT
      exact (div_pos (by linarith [hT.1] : 0 < T) hp).ne'
    · fun_prop
  obtain ⟨A, hA, hFA⟩ := intermediate_value_Icc (by norm_num : (1400 : ℝ) ≤ 1500)
    hc (show (1041 : ℝ) ∈ Set.Icc (F 1400) (F 1500) from ⟨hlo, hhi⟩)
  exact ⟨A, hA.1, hA.2, hFA⟩

private theorem powered_count_three_m9x4 (T : ℝ) (hT : 1400 ≤ T) :
    ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
        jensenFunctional T N + 3 / N := by
  intro N hN hG
  have hG' : (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ^ N +
      riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * Complex.I) ^ N) / 2 ≠ 0 := by
    have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
    have hEq : poweredZeta T N 0 =
        (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ^ N +
          riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * Complex.I) ^ N) / 2 := by
      unfold poweredZeta
      simp only [zero_add, h54]
    rw [hEq] at hG
    exact hG
  have hbound :=
    LeanLab.RamareSaouter2003.HelpersStage4.powered_count_bound_all_r8m4 T hT N hN hG'
  simpa only [jensenFunctional, poweredZeta, gammaRemainder,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, zero_add] using hbound

private theorem cutoff_transition_of_jensen_bound_m9x4
    (A : ℝ) (hA1400 : 1400 ≤ A) (hA1500 : A ≤ 1500)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hJ : ∀ T : ℝ, 1400 ≤ T → T ≤ A →
      ∃ N : ℕ, 0 < N ∧ poweredZeta T N 0 ≠ 0 ∧ jensenFunctional T N + 3 / N ≤ 2) :
    ∃ A : ℝ, 1400 ≤ A ∧
      (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041 ∧
      ∀ T : ℝ, 1400 ≤ T → T ≤ A →
        |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤ 2 := by
  refine ⟨A, hA1400, hFA, fun T hT hTA => ?_⟩
  obtain ⟨N, hN, hG, hJN⟩ := hJ T hT hTA
  have hb := powered_count_three_m9x4 T hT N hN hG
  linarith

/-- LEAF. Rosser p. 223, Theorem 18 and the definition of A.
Only the finite transition from 1400 to the cutoff is included.
The source has A about 1467.47747 and M of A equal to 1041. -/
theorem cutoff_transition : ∃ A : ℝ, 1400 ≤ A ∧
    (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041 ∧
    ∀ T : ℝ, 1400 ≤ T → T ≤ A →
      |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤ 2 := by
  sorry

/-- LEAF. Rosser pp. 223 and 224, the displayed inequality in Theorem 19.
Backlund pp. 354 to 361, displays 44 to 50, supplies the argument principle
and Jensen step applied to powers of zeta. The contour estimate is not assumed. -/
theorem powered_jensen_count (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
        jensenFunctional T N + k / N := by
  refine ⟨3, by norm_num, ?_⟩
  intro N hN hG
  have hT1400 : 1400 ≤ T := le_trans hA hT
  have hG' : (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ^ N +
      riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * Complex.I) ^ N) / 2 ≠ 0 := by
    have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
    have hEq : poweredZeta T N 0 =
        (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ^ N +
          riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * Complex.I) ^ N) / 2 := by
      unfold poweredZeta
      simp only [zero_add, h54]
    rw [hEq] at hG
    exact hG
  have hbound :=
    LeanLab.RamareSaouter2003.HelpersStage4.powered_count_bound_all_r8m4 T hT1400 N hN hG'
  simpa only [jensenFunctional, poweredZeta, gammaRemainder,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, zero_add] using hbound

/-- LEAF. Rosser p. 224, bounds on the circle and the limiting choice of N.
Backlund pp. 361 to 375 gives the circle growth estimates.
This leaf bounds only the explicit Jensen functional. No zero count occurs.
The free K forces arbitrarily large powers and absorbs Rosser's k divided by N. -/
theorem powered_jensen_estimate (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ K ≤ (N : ℝ) * ε ∧ poweredZeta T N 0 ≠ 0 ∧
      jensenFunctional T N ≤
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 + ε := by
  exact powered_jensen_estimate_aux_k7q2 A T hA hFA hT K ε hK hε

/-- The exact high_count target of Decomp290b.
Rosser pp. 223 and 224, Theorem 19. CONDITIONAL ON the three source leaves. -/
theorem high_count (T : ℝ) (hT : 1400 ≤ T) :
    |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 := by
  obtain ⟨A, hA, hFA, hbase⟩ := cutoff_transition
  by_cases hTA : T ≤ A
  · have h := hbase T hT hTA
    have hlog : 6.9074 ≤ Real.log T := VerifyU1333.log_thousand_ge.trans
      (Real.log_le_log (by norm_num) (by linarith : (1000 : ℝ) ≤ T))
    have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
    linarith
  · obtain ⟨k, hk, hcount⟩ := powered_jensen_count A T hA hFA (le_of_lt (lt_of_not_ge hTA))
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN, hkN, hG, hJ⟩ := powered_jensen_estimate A T hA hFA
      (le_of_lt (lt_of_not_ge hTA)) k (ε / 2) hk (by positivity)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hkdiv : k / (N : ℝ) ≤ ε / 2 := (div_le_iff₀ hNR).mpr (by nlinarith)
    have hc := hcount N hN hG
    linarith

end LeanLab.RamareSaouter2003.Decomp359g

#print axioms LeanLab.RamareSaouter2003.Decomp359g.poweredZeta
#print axioms LeanLab.RamareSaouter2003.Decomp359g.gammaRemainder
#print axioms LeanLab.RamareSaouter2003.Decomp359g.jensenFunctional
#print axioms LeanLab.RamareSaouter2003.Decomp359g.cutoff_transition
#print axioms LeanLab.RamareSaouter2003.Decomp359g.powered_jensen_count
#print axioms LeanLab.RamareSaouter2003.Decomp359g.powered_jensen_estimate
#print axioms LeanLab.RamareSaouter2003.Decomp359g.high_count
