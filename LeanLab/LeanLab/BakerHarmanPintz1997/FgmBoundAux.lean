import LeanLab.BakerHarmanPintz1997.Decomp90

namespace LeanLab.BakerHarmanPintz1997.DecompJ883
open Finset Real MeasureTheory intervalIntegral
attribute [local instance] Classical.propDecidable

lemma hasDerivAt_phase_gen_aux {μ t : ℝ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => μ * y + t * Real.log y) (μ + t / y) y := by
  have h1 : HasDerivAt (fun y : ℝ => μ * y) μ y := by
    simpa using (hasDerivAt_id y).const_mul μ
  have h2 : HasDerivAt (fun y : ℝ => t * Real.log y) (t * y⁻¹) y :=
    (Real.hasDerivAt_log hy.ne').const_mul t
  have h := h1.add h2
  rw [show μ + t * y⁻¹ = μ + t / y from by rw [div_eq_mul_inv]] at h
  exact h

lemma hasDerivAt_phase'_gen_aux {μ t : ℝ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => μ + t / y) (-(t / y ^ 2)) y := by
  have h : HasDerivAt (fun y : ℝ => t / y) (-(t / y ^ 2)) y := by
    have h' := ((hasDerivAt_id y).inv hy.ne').const_mul t
    simpa [div_eq_mul_inv, mul_neg, mul_comm, mul_left_comm, mul_assoc] using h'
  have h2 : HasDerivAt (fun y : ℝ => μ) (0:ℝ) y := hasDerivAt_const y μ
  have h3 := h2.add h
  have h4 : ((fun y : ℝ => μ) + fun y : ℝ => t / y) = fun y : ℝ => μ + t / y := rfl
  rw [h4] at h3
  simpa using h3

lemma hasDerivAt_v_gen_aux {μ t : ℝ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
        * (Complex.I * ((μ + t / y : ℝ) : ℂ))) y := by
  have hφ := hasDerivAt_phase_gen_aux (μ := μ) (t := t) hy
  have h1 : HasDerivAt (fun y : ℝ => Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
      (Complex.I * ((μ + t / y : ℝ) : ℂ)) y := hφ.ofReal_comp.const_mul Complex.I
  exact h1.cexp

lemma hasDerivAt_psi_gen_aux {μ t : ℝ} {y : ℝ} (hy : 0 < y) (hq : μ + t / y ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ (-2 : ℝ) / (μ + t / y))
      (((-(2) * y ^ (-3 : ℝ)) * (μ + t / y) - y ^ (-2 : ℝ) * (-(t / y ^ 2)))
        / (μ + t / y) ^ 2) y := by
  have hA : HasDerivAt (fun y : ℝ => y ^ (-2 : ℝ)) ((-(2)) * y ^ (-3 : ℝ)) y := by
    have h := Real.hasDerivAt_rpow_const (x := y) (p := (-2 : ℝ)) (Or.inl hy.ne')
    have hexp : (-2 - 1 : ℝ) = -3 := by norm_num
    rw [hexp] at h
    simpa only [neg_div] using h
  have hq' := hasDerivAt_phase'_gen_aux (μ := μ) (t := t) hy
  exact hA.div hq' hq

lemma psi'_val_aux {μ t y : ℝ} (hy : 0 < y) (hq : μ + t / y ≠ 0) :
    (((-(2) * y ^ (-3 : ℝ)) * (μ + t / y) - y ^ (-2 : ℝ) * (-(t / y ^ 2)))
        / (μ + t / y) ^ 2)
      = -(2) * y ^ (-3 : ℝ) / (μ + t / y)
        - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 := by
  field_simp

lemma rpow_neg52_mul_inv_aux {a : ℝ} (ha : 0 < a) :
    a ^ (-2 : ℝ) * a⁻¹ = a ^ (-3 : ℝ) := by
  have h : a ^ (-2 : ℝ) * a ^ (-1 : ℝ) = a ^ (-3 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rwa [Real.rpow_neg_one] at h

lemma rpow_inv_mul_neg52_aux {a : ℝ} (ha : 0 < a) :
    a⁻¹ * a ^ (-2 : ℝ) = a ^ (-3 : ℝ) := by
  rw [mul_comm]
  exact rpow_neg52_mul_inv_aux ha

lemma rpow_neg72_mul_aux {a : ℝ} (ha : 0 < a) :
    a ^ (-3 : ℝ) * a = a ^ (-2 : ℝ) := by
  have h : a ^ (-3 : ℝ) * a ^ (1 : ℝ) = a ^ (-2 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rwa [Real.rpow_one] at h

lemma continuousOn_log_Icc_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => Real.log y) (Set.uIcc a b) := by
  refine Real.continuousOn_log.mono ?_
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact ne_of_gt (lt_of_lt_of_le ha hy.1)

lemma continuousOn_phase_cont_aux {μ t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => μ * y + t * Real.log y) (Set.uIcc a b) :=
  ((continuous_const.mul continuous_id).continuousOn).add
    (continuousOn_const.mul (continuousOn_log_Icc_aux ha hab))

lemma continuousOn_phase'_cont_aux {μ t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => μ + t / y) (Set.uIcc a b) := by
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact (hasDerivAt_phase'_gen_aux (μ := μ) (t := t)
    (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

lemma continuousOn_rpow_neg_aux {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => y ^ p) (Set.uIcc a b) := by
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact (Real.continuousAt_rpow_const y p
    (Or.inl (ne_of_gt (lt_of_lt_of_le ha hy.1)))).continuousWithinAt


lemma exp_two_pi_I_fract_aux (n : ℤ) (y : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) := by
  have hfloor : ((Int.fract y : ℝ) + ((⌊y⌋ : ℤ) : ℝ)) = y := Int.fract_add_floor y
  have hy : (y : ℂ) = ((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) := by
    calc (y : ℂ) = (((Int.fract y : ℝ) + ((⌊y⌋ : ℤ) : ℝ) : ℝ) : ℂ) := by rw [hfloor]
      _ = ((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) := by push_cast; ring
  rw [hy]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
        * (((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ)
        + ((n * ⌊y⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma B2_fourier_tsum_aux (y : ℝ) :
    (∑' n : ℤ, (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)))
      = 2 * (Real.pi : ℂ) ^ 2 * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) := by
  have hx : Int.fract y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) (by norm_num) hx
  have hval : (-(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ))
        * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)
      = 2 * (Real.pi : ℂ) ^ 2 * ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) := by
    have h2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
    have hsq : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
      linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_mul_I
    rw [h2, hsq]
    ring
  rw [← hval, ← h.tsum_eq]
  refine tsum_congr (fun n => ?_)
  have hf : fourier n ((Int.fract y : ℝ) : UnitAddCircle)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((Int.fract y : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    norm_num
  rw [hf, exp_two_pi_I_fract_aux]

/-! ## Term-by-term integration of the `B₂` Fourier series against `f''` -/

lemma norm_one_div_sq_intCast_aux (n : ℤ) :
    ‖(1 / (n : ℂ) ^ 2)‖ = (1 / (n : ℝ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [norm_div, norm_one, norm_pow, Complex.norm_intCast]
    norm_num

lemma summable_one_div_sq_int_aux : Summable fun n : ℤ => (1 / (n : ℝ) ^ 2) := by
  simpa using (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)


lemma int_tsum_inv_sq_le_four_aux : (∑' n : ℤ, (1 / (n : ℝ) ^ 2)) ≤ 4 := by
  have hsumm : Summable fun n : ℤ => (1 / (n : ℝ) ^ 2) := summable_one_div_sq_int_aux
  have heven : Function.Even fun n : ℤ => (1 / (n : ℝ) ^ 2) := by
    intro n
    simp
  have hmain := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsumm
  have hsucc : HasSum (fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    refine (hasSum_nat_add_iff (f := fun k : ℕ => (1 / (k : ℝ) ^ 2)) 1).2 ?_
    simpa using hasSum_zeta_two
  have hpnat : (∑' n : ℕ+, (1 / (((n : ℕ)) : ℝ) ^ 2)) = Real.pi ^ 2 / 6 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ => (1 / (k : ℝ) ^ 2))]
    exact hsucc.tsum_eq
  have hcast : (∑' n : ℕ+, (1 / ((((n : ℤ)) : ℝ)) ^ 2))
      = (∑' n : ℕ+, (1 / (((n : ℕ)) : ℝ) ^ 2)) :=
    tsum_congr (fun n => by push_cast; ring)
  rw [hmain, hcast, hpnat, nsmul_eq_mul]
  have h0 : (1 / (((0 : ℤ)) : ℝ) ^ 2) = 0 := by norm_num
  rw [h0, zero_add]
  have hp2 : Real.pi ^ 2 < 10 := by
    have h := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  nlinarith

/-! ### 4. The complex constants -/

lemma norm_two_pi_sq_complex_aux : ‖(2 : ℂ) * (Real.pi : ℂ) ^ 2‖ = 2 * Real.pi ^ 2 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

lemma norm_one_div_two_pi_sq_aux :
    ‖(1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2)‖ = 1 / (2 * Real.pi ^ 2) := by
  rw [norm_div, norm_one, norm_two_pi_sq_complex_aux]

/-! ### 5. The Bernoulli-weighted integral, bounded by `4 * M` -/


lemma ls_e_eq_eK (x : ℝ) :
    LeanLab.PNTPort.LargeSieve.e x = PortedVanDerCorput.eK x := by
  unfold LeanLab.PNTPort.LargeSieve.e PortedVanDerCorput.eK
  congr 1
  push_cast
  ring

lemma stdAddChar_mul_eq_eK {q : ℕ} [NeZero q] (n : ℤ) (c : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (c : ZMod q)) =
      PortedVanDerCorput.eK (n * (c / q)) := by
  rw [LeanLab.PNTPort.LargeSieve.stdAddChar_mul_natCast]
  exact ls_e_eq_eK _

lemma norm_cpow_it (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have h : (-(t : ℂ) * Complex.I).re = 0 := by simp
  rw [h, Real.rpow_zero]

lemma continuousOn_cpow_real (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.uIcc a b) := by
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have hsp : (y : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy0
  have hcomp : ContinuousAt (fun y : ℝ => (y : ℂ) ^ c) y :=
    ContinuousAt.comp (g := fun z : ℂ => z ^ c) (f := fun y : ℝ => (y : ℂ))
      (continuousAt_cpow_const hsp) Complex.continuous_ofReal.continuousAt
  exact hcomp.continuousWithinAt

lemma intervalIntegrable_cpow_real (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ c) volume a b :=
  (continuousOn_cpow_real c ha hab).intervalIntegrable

lemma norm_integral_cpow_it_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ y in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
    (f := fun y : ℝ => (y : ℂ) ^ (-(t : ℂ) * Complex.I)) (C := (1 : ℝ)) (by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hab] at hy
      have hypos : 0 < y := lt_of_lt_of_le ha hy.1.le
      rw [norm_cpow_it t hypos])
  simpa [abs_of_nonneg (by linarith : 0 ≤ b - a)] using h

lemma hasDerivAt_cpow_it (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-(t : ℂ) * Complex.I))
      ((-(t : ℂ) * Complex.I) * (y : ℂ) ^ (-(t : ℂ) * Complex.I - 1)) y := by
  by_cases ht : -(t : ℂ) * Complex.I = 0
  · have ht' : t = 0 := by
      have h := congrArg Complex.im ht
      simp at h
      linarith
    subst ht'
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero]
    simpa using (hasDerivAt_const (x := y) (c := (1 : ℂ)))
  · exact hasDerivAt_ofReal_cpow_const hy.ne' ht

lemma hasDerivAt_cpow_it' (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => (-(t : ℂ) * Complex.I) * (x : ℂ) ^ (-(t : ℂ) * Complex.I - 1))
      ((-(t : ℂ) * Complex.I) * ((-(t : ℂ) * Complex.I - 1) *
        (y : ℂ) ^ (-(t : ℂ) * Complex.I - 1 - 1))) y := by
  have hc : -(t : ℂ) * Complex.I - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h := (hasDerivAt_ofReal_cpow_const hy.ne' hc).const_mul (-(t : ℂ) * Complex.I)
  convert h using 1

lemma log_phase_sd (β T : ℝ) {N : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    (p q : ℤ) (hp : N ≤ (p : ℝ)) (hq : (q : ℝ) ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc p q,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 64 * Real.sqrt T + 32 * N / Real.sqrt T := by
  have hN0 : 0 < N := by linarith
  let lam : ℝ := T / (4 * N) ^ 2
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let g : ℤ → ℝ := fun n => β * (n : ℝ) - T * Real.log (n : ℝ)
  have hdiff : ∀ n ∈ Finset.Ico p q,
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n) ∧
      (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n) ≤ 16 * lam := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
    have hlo : N ≤ 1 * (n : ℝ) + 0 := by push_cast; linarith
    have hhi : 1 * ((n : ℝ) + 2 + ([] : List ℝ).sum) + 0 ≤ 4 * N := by
      simp; push_cast; nlinarith [hq, hnq, hN]
    have hb := LogPhase219.log_phase_second_difference_bounds [] (by simp)
      (show (0 : ℝ) < 1 by norm_num) hT.le hN0 hlo hhi
    simp [PortedVanDerCorput.backwardDifferences] at hb
    have heq : (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n) =
        (T * (-Real.log (((n + 1 + 1 : ℤ) : ℝ))) - T * (-Real.log (((n + 1 : ℤ) : ℝ)))) -
        (T * (-Real.log (((n + 1 : ℤ) : ℝ))) - T * (-Real.log (((n : ℤ) : ℝ)))) := by
      dsimp [g]; push_cast; ring
    rw [heq]
    push_cast
    constructor
    · calc lam = T / (4 * N) ^ 2 := rfl
        _ ≤ -(T * Real.log (↑n + 1 + 1)) + T * Real.log (↑n + 1) -
            (-(T * Real.log (↑n + 1)) + T * Real.log ↑n) := hb.1
        _ = T * -Real.log (↑n + 1 + 1) - T * -Real.log (↑n + 1) -
            (T * -Real.log (↑n + 1) - T * -Real.log ↑n) := by ring
    · have hb2' : T * -Real.log (↑n + 1 + 1) - T * -Real.log (↑n + 1) -
            (T * -Real.log (↑n + 1) - T * -Real.log ↑n) ≤ T / N ^ 2 := by
        have h := hb.2
        push_cast at h ⊢
        linarith [h]
      calc T * -Real.log (↑n + 1 + 1) - T * -Real.log (↑n + 1) -
            (T * -Real.log (↑n + 1) - T * -Real.log ↑n) ≤ T / N ^ 2 := hb2'
        _ = 16 * lam := by dsimp [lam]; field_simp; ring
  by_cases hpq : p ≤ q
  · have hb := DerivativeTest219.second_derivative_int g p q hpq hlam
      (by norm_num : (1 : ℝ) ≤ 16)
      (fun n hn => (hdiff n hn).1) (fun n hn => (hdiff n hn).2)
    have hlen : ((q : ℝ) - p + 1) ≤ 2 * N := by linarith [hp, hq, hN]
    have hsqrt : Real.sqrt lam = Real.sqrt T / (4 * N) := by
      dsimp [lam]
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ T)]
      rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * N)]
    calc
      _ ≤ 8 * (16 * (((q : ℝ) - p + 1)) * Real.sqrt lam + 1 / Real.sqrt lam) := hb
      _ ≤ 8 * (16 * (2 * N) * Real.sqrt lam + 1 / Real.sqrt lam) := by gcongr
      _ = 64 * Real.sqrt T + 32 * N / Real.sqrt T := by
        rw [hsqrt]; field_simp; ring
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
    positivity

lemma log_phase_kl (β T : ℝ) {N : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 2 * T / N ≤ min β (1 - β))
    (p q : ℤ) (hp : N ≤ (p : ℝ)) (hq : (q : ℝ) ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc p q,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 4 / min β (1 - β) := by
  have hN0 : 0 < N := by linarith
  set d : ℝ := min β (1 - β) with hddef
  have hd0 : 0 < d := lt_min hβ0 (by linarith)
  have hd_beta : d ≤ β := min_le_left _ _
  have hd_one : d ≤ 1 - β := min_le_right _ _
  have hd_half : d ≤ 1 / 2 := by linarith
  have hTN : T / N ≤ 1 / 4 := by
    have h' := hd.trans hd_half
    rw [show 2 * T / N = 2 * (T / N) by ring] at h'
    linarith
  let g : ℤ → ℝ := fun n => β * (n : ℝ) - T * Real.log (n : ℝ)
  have hδ0 : 0 < d / 4 := by linarith
  have hδ : d / 4 ≤ 1 / 2 := by linarith
  have hdiff_bounds : ∀ n : ℤ, N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N →
      1 / (4 * N) ≤ PortedVanDerCorput.backwardDifferences ([1] : List ℝ) (fun z => -Real.log z) (n : ℝ) ∧
      PortedVanDerCorput.backwardDifferences ([1] : List ℝ) (fun z => -Real.log z) (n : ℝ) ≤ 1 / N := by
    intro n hnN hnq
    have hM : (n : ℝ) + ([1] : List ℝ).sum ≤ 4 * N := by
      simp; nlinarith
    have hb := LogPhase219.log_backwardDifferences_bounds ([1] : List ℝ) (by simp)
      (k := 0) (by simp) hN0 hnN hM
    simpa [PortedVanDerCorput.backwardDifferences] using hb
  have hback : ∀ n : ℤ, N ≤ (n : ℝ) →
      PortedVanDerCorput.backwardDifferences ([1] : List ℝ) (fun z => -Real.log z) (n : ℝ) =
        Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    intro n hnN
    have hnpos : (0 : ℝ) < (n : ℝ) := hN0.trans_le hnN
    have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      Real.log_div (by linarith : (n : ℝ) + 1 ≠ 0) (ne_of_gt hnpos)
    dsimp [PortedVanDerCorput.backwardDifferences]
    rw [hlog]
    ring
  have hlo : ∀ n ∈ Finset.Icc p q, (0 : ℤ) + d / 4 ≤ g (n + 1) - g n := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hnN : N ≤ (n : ℝ) := hp.trans hnp
    have hn2 : (n : ℝ) ≤ 2 * N := hnq.trans hq
    have hb := hdiff_bounds n hnN hn2
    rw [hback n hnN] at hb
    have heq : g (n + 1) - g n = β - T * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
          Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
        Real.log_div (by linarith : (n : ℝ) + 1 ≠ 0)
          (ne_of_gt (hN0.trans_le hnN))
      dsimp [g]
      push_cast
      rw [hlog]
      ring
    rw [heq]
    push_cast
    have h1 : T * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ T / N := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hb.2 hT.le
    have h2 : T / N ≤ d / 2 := by
      have hh := hd
      rw [show 2 * T / N = 2 * (T / N) by ring] at hh
      linarith
    linarith [hd_beta]
  have hhi : ∀ n ∈ Finset.Icc p q, g (n + 1) - g n ≤ (0 : ℤ) + 1 - d / 4 := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hnN : N ≤ (n : ℝ) := hp.trans hnp
    have hn2 : (n : ℝ) ≤ 2 * N := hnq.trans hq
    have hb := hdiff_bounds n hnN hn2
    rw [hback n hnN] at hb
    have heq : g (n + 1) - g n = β - T * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
          Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
        Real.log_div (by linarith : (n : ℝ) + 1 ≠ 0)
          (ne_of_gt (hN0.trans_le hnN))
      dsimp [g]
      push_cast
      rw [hlog]
      ring
    rw [heq]
    push_cast
    have hlog_nonneg : 0 ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      le_trans (by positivity : (0 : ℝ) ≤ 1 / (4 * N)) hb.1
    have hmul : 0 ≤ T * Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      mul_nonneg hT.le hlog_nonneg
    linarith [hd_one]
  have hmono : ∀ n ∈ Finset.Ico p q, g (n + 1) - g n ≤ g (n + 1 + 1) - g (n + 1) := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hnN : N ≤ (n : ℝ) := hp.trans hnp
    have h1_pos : (0 : ℝ) < (n : ℝ) := hN0.trans_le hnN
    have hle : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1) h1_pos]
      nlinarith
    have hlog : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      Real.log_le_log (by positivity) hle
    have hmul := mul_le_mul_of_nonneg_left hlog hT.le
    have heq1 : g (n + 1) - g n = β - T * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
          Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
        Real.log_div (by linarith : (n : ℝ) + 1 ≠ 0) (ne_of_gt h1_pos)
      dsimp [g]
      push_cast
      rw [hlog]
      ring
    have heq2 : g (n + 1 + 1) - g (n + 1) =
        β - T * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      have hlog : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
          Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) :=
        Real.log_div (by linarith : (n : ℝ) + 2 ≠ 0) (by linarith : (n : ℝ) + 1 ≠ 0)
      dsimp [g]
      push_cast
      rw [hlog]
      ring
    rw [heq1, heq2]
    linarith
  by_cases hpq : p ≤ q
  · have hb := DerivativeTest219.kusmin_landau_int (f := g) (p := p) (q := q) (hpq := hpq)
      (m := 0) (δ := d / 4) hδ0 hδ hlo hhi hmono
    calc _ ≤ 1 / (d / 4) := hb
      _ = 4 / d := by field_simp
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
    positivity




set_option maxHeartbeats 1000000 in
lemma integral_B2_fourier_gen {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℂ)
    (hre : c.re = 0) (hc2 : c - 2 ≠ 0) :
    ∫ y in a..b, ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * (c * (c - 1) * (y : ℂ) ^ (c - 2))
      = (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∑' n : ℤ,
          ∫ y in a..b, (1 / (n : ℂ) ^ 2) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
            (c * (c - 1) * (y : ℂ) ^ (c - 2)) := by
  have key : ∀ {y : ℝ}, y ∈ Set.uIcc a b → a ≤ y := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h
    · exact h.1
    · exact le_of_eq (le_antisymm h.2 (le_trans hab h.1)).symm
  have hcut : ∀ y : ℝ, (0:ℝ) < max y a := fun y => lt_of_lt_of_le ha (le_max_right y a)
  have hcontpow : Continuous fun y : ℝ => (((max y a : ℝ)) : ℂ) ^ (c - 2) := by
    refine continuous_iff_continuousAt.2 (fun y => ?_)
    have hsp : (((max y a : ℝ)) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.ofReal_mem_slitPlane]; exact hcut y
    have hmaxc : ContinuousAt (fun y : ℝ => (((max y a : ℝ)) : ℂ)) y :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_id.max continuous_const).continuousAt)
    exact ContinuousAt.comp (g := fun z : ℂ => z ^ (c - 2))
      (f := fun y : ℝ => (((max y a : ℝ)) : ℂ)) (continuousAt_cpow_const hsp) hmaxc
  have hexp : ∀ n : ℤ, Continuous fun y : ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) := by
    intro n
    refine Complex.continuous_exp.comp ?_
    exact (Complex.continuous_ofReal.const_mul (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)))
  have hcont : ∀ n : ℤ, Continuous fun y : ℝ =>
      (1 / (n : ℂ) ^ 2) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (((max y a : ℝ)) : ℂ) ^ (c - 2)) := by
    intro n
    have h1 : Continuous fun y : ℝ => (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) :=
      continuous_const.mul (hexp n)
    have h2 : Continuous fun y : ℝ => c * (c - 1) * (((max y a : ℝ)) : ℂ) ^ (c - 2) :=
      (continuous_const.mul continuous_const).mul hcontpow
    exact h1.mul h2
  set M : ℝ := ‖c‖ * ‖c - 1‖ * a ^ (-2 : ℝ) with hM
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  -- the pointwise bound on `[a,b]`
  have hpt : ∀ (n : ℤ) (y : ℝ), y ∈ Set.uIcc a b →
      ‖(1 / (n : ℂ) ^ 2) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖ ≤ (1 / (n : ℝ) ^ 2) * M := by
    intro n y hy
    have hy1 : a ≤ y := key hy
    rw [hM, norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp1, mul_one, norm_mul, norm_mul, norm_one_div_sq_intCast_aux]
    have hnormc : ‖(y : ℂ) ^ (c - 2)‖ = y ^ (-2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le ha hy1)]
      rw [show (c - 2).re = -2 by rw [Complex.sub_re, hre]; norm_num]
    rw [hnormc]
    have hle : y ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha hy1 (by norm_num)
    have hstep : ‖c‖ * ‖c - 1‖ * (y ^ (-2 : ℝ)) ≤ ‖c‖ * ‖c - 1‖ * (a ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    calc (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖ * y ^ (-2 : ℝ))
        ≤ (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖ * a ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hstep
          positivity
      _ = (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖ * a ^ (-2 : ℝ)) := rfl
  -- the continuous family, cut off at `a` so that it is continuous on all of `ℝ`
  let G : ℤ → C(ℝ, ℂ) := fun n => ⟨fun y : ℝ => (1 / (n : ℂ) ^ 2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
      (c * (c - 1) * (((max y a : ℝ)) : ℂ) ^ (c - 2)), hcont n⟩
  have hGapply : ∀ (n : ℤ) (y : ℝ), G n y = (1 / (n : ℂ) ^ 2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
      (c * (c - 1) * (((max y a : ℝ)) : ℂ) ^ (c - 2)) := fun n y => rfl
  have hsumm : Summable fun n : ℤ =>
      ‖(G n).restrict ((⟨Set.uIcc a b, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ) : Set ℝ)‖ := by
    have hmaj : ∀ n : ℤ,
        ‖(G n).restrict ((⟨Set.uIcc a b, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ) : Set ℝ)‖
          ≤ (1 / (n : ℝ) ^ 2) * M := by
      intro n
      refine (ContinuousMap.norm_le (f := (G n).restrict
        ((⟨Set.uIcc a b, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ) : Set ℝ))
        (mul_nonneg (by positivity) hMnn)).2 (fun y => ?_)
      have hy : (y : ℝ) ∈ Set.uIcc a b := y.2
      have hmax : max (y : ℝ) a = (y : ℝ) := max_eq_left (key hy)
      show ‖(G n) ((y : ℝ))‖ ≤ (1 / (n : ℝ) ^ 2) * M
      rw [hGapply n (y : ℝ), hmax]
      exact hpt n (y : ℝ) hy
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hmaj
      (summable_one_div_sq_int_aux.mul_right M)
  have htsum := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := a) (b := b) (E := ℂ) (f := G) hsumm
  -- the pointwise sum on `[a,b]`
  have hident : ∀ y ∈ Set.uIcc a b, (∑' n : ℤ, G n y)
      = 2 * (Real.pi : ℂ) ^ 2 * (((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)
          * (c * (c - 1) * (y : ℂ) ^ (c - 2))) := by
    intro y hy
    have hy1 : a ≤ y := key hy
    have hmax : max y a = y := max_eq_left hy1
    have hstep : ∀ n : ℤ, G n y = (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2)) := by
      intro n
      rw [hGapply n y, hmax]
    simp only [hstep]
    rw [show (∑' n : ℤ, (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2)))
      = (∑' n : ℤ, (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ))) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2)) from tsum_mul_right]
    rw [B2_fourier_tsum_aux]
    ring
  have h1 : ∫ y in a..b, (∑' n : ℤ, G n y)
      = 2 * (Real.pi : ℂ) ^ 2 * ∫ y in a..b,
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * (c * (c - 1) * (y : ℂ) ^ (c - 2)) := by
    rw [intervalIntegral.integral_congr hident, intervalIntegral.integral_const_mul]
  have h2 : ∫ y in a..b, ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)
        * (c * (c - 1) * (y : ℂ) ^ (c - 2))
      = (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∫ y in a..b, (∑' n : ℤ, G n y) := by
    have hpi : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 this)
    rw [h1, one_div, inv_mul_cancel_left₀ hpi]
  have hunf : ∀ (n : ℤ) (y : ℝ), y ∈ Set.uIcc a b → G n y
      = (1 / (n : ℂ) ^ 2) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ))
        * (c * (c - 1) * (y : ℂ) ^ (c - 2)) := by
    intro n y hy
    rw [hGapply n y, max_eq_left (key hy)]
  have hsum_eq : (∑' n : ℤ, ∫ y in a..b, (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2)))
      = ∑' n : ℤ, ∫ y in a..b, G n y := by
    refine tsum_congr (fun n => ?_)
    exact intervalIntegral.integral_congr (fun y hy => (hunf n y hy).symm)
  rw [h2, hsum_eq]
  congr 1
  exact htsum.symm

lemma rpow_neg3_mul {a : ℝ} (ha : 0 < a) : a ^ (-3 : ℝ) * a = a ^ (-2 : ℝ) := by
  have h : a ^ (-3 : ℝ) * a ^ (1 : ℝ) = a ^ (-2 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rwa [Real.rpow_one] at h

lemma rpow_inv_mul_neg2 {a : ℝ} (ha : 0 < a) : a⁻¹ * a ^ (-2 : ℝ) = a ^ (-3 : ℝ) := by
  have h : a ^ (-1 : ℝ) * a ^ (-2 : ℝ) = a ^ (-3 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rwa [Real.rpow_neg_one] at h



lemma osc_integral_bound2 {a b μ t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 4 * a)
    (hμ : 5 ≤ |μ|) (ht : |t| ≤ 2 * a) :
    ‖∫ y in a..b, ((y ^ (-2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖
      ≤ 10 * a ^ (-2 : ℝ) := by
  have hφ3 : ∀ y ∈ Set.uIcc a b, (3:ℝ) ≤ |μ + t / y| := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have h1 : |t / y| ≤ 2 := by
      rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
      calc |t| ≤ 2 * a := ht
        _ ≤ 2 * y := by linarith [hy.1]
    have h2 : |μ| ≤ |μ + t / y| + |t / y| := by
      have h3 := abs_add_le (μ + t / y) (-(t / y))
      rwa [add_neg_cancel_right, abs_neg] at h3
    linarith
  have hφne : ∀ y ∈ Set.uIcc a b, μ + t / y ≠ 0 := by
    intro y hy h0
    have h := hφ3 y hy
    rw [h0, abs_zero] at h
    linarith
  have hypos : ∀ y ∈ Set.uIcc a b, 0 < y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact lt_of_lt_of_le ha hy.1
  have hnorm_exp : ∀ y : ℝ,
      ‖Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖ = 1 := by
    intro y
    rw [Complex.norm_exp]
    simp
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => -(Complex.I) * (((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ))
    (v := fun y : ℝ => Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ)))
    (u' := fun y : ℝ => -(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
        - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ))
    (v' := fun y : ℝ => Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
        * (Complex.I * ((μ + t / y : ℝ) : ℂ)))
    (fun y hy => by
      have hp := hasDerivAt_psi_gen_aux (μ := μ) (t := t) (hypos y hy) (hφne y hy)
      rw [psi'_val_aux (hypos y hy) (hφne y hy)] at hp
      exact hp.ofReal_comp.const_mul (-Complex.I))
    (fun y hy => hasDerivAt_v_gen_aux (μ := μ) (t := t) (hypos y hy))
    (by
      -- continuity of u' on the interval
      have h1 : ContinuousOn (fun y : ℝ => -(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2) (Set.uIcc a b) := by
        have h7 := continuousOn_rpow_neg_aux (p := (-3 : ℝ)) ha hab
        have h5 := continuousOn_rpow_neg_aux (p := (-2 : ℝ)) ha hab
        have hq := continuousOn_phase'_cont_aux (μ := μ) (t := t) ha hab
        have hqne : ∀ y ∈ Set.uIcc a b, μ + t / y ≠ 0 := hφne
        have hsq : ContinuousOn (fun y : ℝ => (μ + t / y) ^ 2) (Set.uIcc a b) := hq.pow 2
        have hsqq : ∀ y ∈ Set.uIcc a b, (μ + t / y) ^ 2 ≠ 0 := by
          intro y hy h
          exact hqne y hy (pow_eq_zero_iff'.1 h |>.1)
        have hA : ContinuousOn (fun y : ℝ => -(2) * y ^ (-3 : ℝ)) (Set.uIcc a b) :=
          continuousOn_const.mul h7
        have hB : ContinuousOn (fun y : ℝ => y ^ (-2 : ℝ) * (-(t / y ^ 2))) (Set.uIcc a b) := by
          apply h5.mul
          have hdiv : ContinuousOn (fun y : ℝ => (-t) / y ^ 2) (Set.uIcc a b) :=
            continuousOn_const.div (s := Set.uIcc a b)
              ((continuous_id (X := ℝ)).continuousOn.pow 2) (fun y hy => by
                rw [Set.uIcc_of_le hab] at hy
                exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hy.1)))
          simpa only [neg_div] using hdiv
        exact (hA.div hq hqne).sub (hB.div hsq hsqq)
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).intervalIntegrable)
    (by
      have hq := continuousOn_phase'_cont_aux (μ := μ) (t := t) ha hab
      have h1 : ContinuousOn (fun y : ℝ => Complex.I * ((μ + t / y : ℝ) : ℂ)) (Set.uIcc a b) :=
        continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hq)
      have h2 : ContinuousOn (fun y : ℝ =>
          Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))) (Set.uIcc a b) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_phase_cont_aux (μ := μ) (t := t) ha hab)))
      exact (h2.mul h1).intervalIntegrable)
  have hprod : ∀ y ∈ Set.uIcc a b,
      ((y ^ (-2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
      = (-(Complex.I) * (((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ)) *
        (Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
          * (Complex.I * ((μ + t / y : ℝ) : ℂ))) := by
    intro y hy
    have hne := hφne y hy
    have hcast : ((μ + t / y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    have hdivR : y ^ (-2 : ℝ) / (μ + t / y) * (μ + t / y) = y ^ (-2 : ℝ) :=
      div_mul_cancel₀ _ hne
    have hdiv : ((y ^ (-2 : ℝ) / (μ + t / y) : ℝ) : ℂ) * ((μ + t / y : ℝ) : ℂ)
        = ((y ^ (-2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hdivR]
    have hI : (-(Complex.I)) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I]; ring
    calc ((y ^ (-2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
        = ((-(Complex.I)) * Complex.I) *
            (((y ^ (-2 : ℝ) : ℝ) : ℂ)
              * Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))) := by
          rw [hI]; ring
      _ = ((-(Complex.I)) * Complex.I) *
            ((((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ) * ((μ + t / y : ℝ) : ℂ)
              * Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))) := by
          rw [hdiv]
      _ = (-(Complex.I) * (((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ)) *
          (Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
            * (Complex.I * ((μ + t / y : ℝ) : ℂ))) := by
          ring
  have hmain : ∫ y in a..b, ((y ^ (-2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))
      = (-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ))
        - (-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ))
        - ∫ y in a..b, (-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
            - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ)) := by
    rw [← hIBP]
    exact intervalIntegral.integral_congr hprod
  have hbnd1 : ∀ y ∈ Set.uIcc a b,
      ‖(-(Complex.I) * (((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖ ≤ a ^ (-2 : ℝ) := by
    intro y hy
    have h3 := hφ3 y hy
    have hψ : ‖(-(Complex.I) * (((y ^ (-2 : ℝ) / (μ + t / y) : ℝ)) : ℂ))‖
        = y ^ (-2 : ℝ) / |μ + t / y| := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (Real.rpow_pos_of_pos (hypos y hy) _)]
    rw [norm_mul, hnorm_exp, mul_one, hψ]
    have hle : y ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos ha ?_ (by norm_num)
      rw [Set.uIcc_of_le hab] at hy
      exact hy.1
    have hpos : (0:ℝ) < y ^ (-2 : ℝ) := Real.rpow_pos_of_pos (hypos y hy) _
    have hA : (0:ℝ) < a ^ (-2 : ℝ) := Real.rpow_pos_of_pos ha _
    calc y ^ (-2 : ℝ) / |μ + t / y| ≤ y ^ (-2 : ℝ) / 3 :=
          div_le_div_of_nonneg_left (le_of_lt hpos) (by norm_num) h3
      _ ≤ a ^ (-2 : ℝ) / 3 := div_le_div_of_nonneg_right hle (by norm_num)
      _ ≤ a ^ (-2 : ℝ) := by linarith
  have hbound2 : ∀ y ∈ Set.uIoc a b,
      ‖(-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖
        ≤ (2 : ℝ) * a ^ (-3 : ℝ) := by
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : a ≤ y := hy.1.le
    have hy0 : 0 < y := lt_of_lt_of_le ha hy1
    have hyu : y ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ⟨hy1, hy.2⟩
    have h3 := hφ3 y hyu
    have h3pos : (0:ℝ) < |μ + t / y| := by linarith
    have hnorm : ‖(-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ))‖
        = |-(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2| := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hnorm_exp, mul_one, hnorm]
    have hsplit : |-(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2|
        ≤ |(2) * y ^ (-3 : ℝ) / (μ + t / y)|
          + |y ^ (-2 : ℝ) * (t / y ^ 2) / (μ + t / y) ^ 2| := by
      have h1 : (-(2) * y ^ (-3 : ℝ) / (μ + t / y)
          - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2)
          = (-((2) * y ^ (-3 : ℝ) / (μ + t / y)))
            - (-(y ^ (-2 : ℝ) * (t / y ^ 2) / (μ + t / y) ^ 2)) := by ring
      rw [h1, sub_neg_eq_add]
      have hab := abs_add_le (-((2) * y ^ (-3 : ℝ) / (μ + t / y)))
        (y ^ (-2 : ℝ) * (t / y ^ 2) / (μ + t / y) ^ 2)
      simpa using hab
    have hP : |(2) * y ^ (-3 : ℝ) / (μ + t / y)| ≤ a ^ (-3 : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (2) * y ^ (-3 : ℝ))]
      have hA : y ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ha hy1 (by norm_num)
      have hp : (0:ℝ) < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
      have h1 : (2) * y ^ (-3 : ℝ) ≤ (2) * a ^ (-3 : ℝ) := by linarith
      have h2 : (2) * a ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) * 3 := by nlinarith
      have h3' : a ^ (-3 : ℝ) * 3 ≤ a ^ (-3 : ℝ) * |μ + t / y| :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hp)
      rw [div_le_iff₀ h3pos]
      linarith
    have hQ : |y ^ (-2 : ℝ) * (t / y ^ 2) / (μ + t / y) ^ 2| ≤ a ^ (-3 : ℝ) := by
      have hA : y ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ha hy1 (by norm_num)
      have hApos : (0:ℝ) < y ^ (-2 : ℝ) := Real.rpow_pos_of_pos hy0 _
      have hsq : (9:ℝ) ≤ (μ + t / y) ^ 2 := by
        have hnn : (0:ℝ) ≤ |μ + t / y| := abs_nonneg _
        have h9 : (9:ℝ) ≤ |μ + t / y| ^ 2 := by nlinarith
        rwa [sq_abs] at h9
      have ht2 : |t| / y ^ 2 ≤ 2 * a / a ^ 2 := by
        have hy2 : (0:ℝ) < y ^ 2 := by positivity
        have ha2 : (0:ℝ) < a ^ 2 := by positivity
        have h1 : |t| / y ^ 2 ≤ 2 * a / y ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hy2)
        have h2 : 2 * a / y ^ 2 ≤ 2 * a / a ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) ha2 (by nlinarith)
        linarith
      have hQeq : |y ^ (-2 : ℝ) * (t / y ^ 2) / (μ + t / y) ^ 2|
          = y ^ (-2 : ℝ) * (|t| / y ^ 2) / (μ + t / y) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos hApos, abs_div,
          abs_of_pos (by positivity : (0:ℝ) < y ^ 2),
          abs_of_pos (by positivity : (0:ℝ) < (μ + t / y) ^ 2)]
      rw [hQeq]
      have hstep : a ^ (-2 : ℝ) * (2 * a / a ^ 2) = 2 * a ^ (-3 : ℝ) := by
        have h1 : 2 * a / a ^ 2 = 2 * a⁻¹ := by field_simp
        have key : a ^ (-2 : ℝ) * (2 * a⁻¹) = 2 * (a⁻¹ * a ^ (-2 : ℝ)) := by ring
        have h3 : a⁻¹ * a ^ (-2 : ℝ) = a ^ (-3 : ℝ) := rpow_inv_mul_neg2 ha
        calc a ^ (-2 : ℝ) * (2 * a / a ^ 2) = a ^ (-2 : ℝ) * (2 * a⁻¹) := by rw [h1]
          _ = 2 * (a⁻¹ * a ^ (-2 : ℝ)) := key
          _ = 2 * a ^ (-3 : ℝ) := by rw [h3]
      have hlt : y ^ (-2 : ℝ) * (|t| / y ^ 2) ≤ a ^ (-2 : ℝ) * (2 * a / a ^ 2) :=
        mul_le_mul hA ht2 (by positivity) (by positivity)
      have hnum : y ^ (-2 : ℝ) * (|t| / y ^ 2) ≤ 2 * a ^ (-3 : ℝ) := by
        rw [← hstep]; exact hlt
      have hp : (0:ℝ) < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
      have hpos2 : (0:ℝ) < 2 * a ^ (-3 : ℝ) := by positivity
      calc y ^ (-2 : ℝ) * (|t| / y ^ 2) / (μ + t / y) ^ 2
          ≤ (2 * a ^ (-3 : ℝ)) / (μ + t / y) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * a ^ (-3 : ℝ)) / 9 :=
            div_le_div_of_nonneg_left (le_of_lt hpos2) (by norm_num) hsq
        _ ≤ a ^ (-3 : ℝ) := by
            rw [div_le_iff₀ (by norm_num : (0:ℝ) < 9)]
            linarith
    linarith
  rw [hmain]
  have ht1 : ‖(-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ))‖ ≤ a ^ (-2 : ℝ) :=
    hbnd1 b (by rw [Set.uIcc_of_le hab]; exact ⟨hab, le_rfl⟩)
  have ht2 : ‖(-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ))‖ ≤ a ^ (-2 : ℝ) :=
    hbnd1 a (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
  have ht3 := intervalIntegral.norm_integral_le_of_norm_le_const hbound2
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)] at ht3
  have hA7 : (0:ℝ) < a ^ (-3 : ℝ) := Real.rpow_pos_of_pos ha _
  have step : ‖∫ y in a..b, (-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
        - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖
      ≤ 6 * a ^ (-2 : ℝ) := by
    refine le_trans ht3 ?_
    have h1 : (2:ℝ) * a ^ (-3 : ℝ) * (b - a) ≤ 2 * a ^ (-3 : ℝ) * (3 * a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : 2 * a ^ (-3 : ℝ) * (3 * a) = 6 * a ^ (-2 : ℝ) := by
      have h3 : a ^ (-3 : ℝ) * a = a ^ (-2 : ℝ) := rpow_neg3_mul ha
      calc 2 * a ^ (-3 : ℝ) * (3 * a) = 6 * (a ^ (-3 : ℝ) * a) := by ring
        _ = 6 * a ^ (-2 : ℝ) := by rw [h3]
    linarith [h1, h2]
  calc ‖(-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ))
        - (-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ))
        - ∫ y in a..b, (-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
            - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖
      ≤ ‖(-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
            Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ))‖
        + ‖(-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
            Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ))‖
        + ‖∫ y in a..b, (-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
            - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
          Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ))‖ := by
        have h1 := norm_sub_le
          ((-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
            Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ)))
          ((-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
            Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ)))
        have h2 := norm_sub_le
          ((-(Complex.I) * (((b ^ (-2 : ℝ) / (μ + t / b) : ℝ)) : ℂ)) *
              Complex.exp (Complex.I * ((μ * b + t * Real.log b : ℝ) : ℂ))
            - (-(Complex.I) * (((a ^ (-2 : ℝ) / (μ + t / a) : ℝ)) : ℂ)) *
              Complex.exp (Complex.I * ((μ * a + t * Real.log a : ℝ) : ℂ)))
          (∫ y in a..b, (-(Complex.I) * (((-(2) * y ^ (-3 : ℝ) / (μ + t / y)
            - y ^ (-2 : ℝ) * (-(t / y ^ 2)) / (μ + t / y) ^ 2 : ℝ)) : ℂ)) *
            Complex.exp (Complex.I * ((μ * y + t * Real.log y : ℝ) : ℂ)))
        linarith
    _ ≤ a ^ (-2 : ℝ) + a ^ (-2 : ℝ) + 6 * a ^ (-2 : ℝ) := by linarith
    _ ≤ 10 * a ^ (-2 : ℝ) := by
        have hA5 : (0:ℝ) < a ^ (-2 : ℝ) := Real.rpow_pos_of_pos ha _
        linarith



lemma cpow_sub_two_eq_exp2 (c : ℂ) (t : ℝ) (hre : c.re = 0) (him : c.im = -t)
    {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (c - 2) =
      ((y ^ (-2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (((-t) * Real.log y : ℝ) : ℂ)) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsplit : c - 2 = ((-2 : ℝ) : ℂ) + (((-t : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.sub_re, hre]; norm_num
    · rw [Complex.sub_im, him]; norm_num
  have hlog : Complex.log (y : ℂ) = ((Real.log y : ℝ) : ℂ) :=
    (Complex.ofReal_log hy.le).symm
  have him' : (y : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I)
      = Complex.exp (Complex.I * (((-t) * Real.log y : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hy0, hlog]
    congr 1
    push_cast
    ring
  rw [hsplit, Complex.cpow_add _ _ hy0,
    show (y : ℂ) ^ ((-2 : ℝ) : ℂ) = ((y ^ (-2 : ℝ) : ℝ) : ℂ) from
      (Complex.ofReal_cpow hy.le (-2)).symm, him']

lemma mode_integrand_eq2 (c : ℂ) (t : ℝ) (hre : c.re = 0) (him : c.im = -t)
    {y : ℝ} (hy : 0 < y) (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) * (y : ℂ) ^ (c - 2)
      = ((y ^ (-2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ)) * y + (-t) * Real.log y : ℝ) : ℂ)) := by
  rw [cpow_sub_two_eq_exp2 c t hre him hy]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ))
      = Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ)) * y : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hexp,
    show Complex.I * (((2 * Real.pi * (n : ℝ)) * y + (-t) * Real.log y : ℝ) : ℂ)
        = Complex.I * (((2 * Real.pi * (n : ℝ)) * y : ℝ) : ℂ)
          + Complex.I * (((-t) * Real.log y : ℝ) : ℂ) from by
      push_cast
      ring,
    Complex.exp_add]
  ring

lemma mode_bound2 (c : ℂ) (t : ℝ) (hre : c.re = 0) (him : c.im = -t)
    (K K1 : ℕ) (hK : 1 ≤ K) (hKK1 : K ≤ K1) (hb4 : (K1 : ℝ) ≤ 4 * (K : ℝ))
    (ht2 : |t| ≤ 2 * (K : ℝ)) (n : ℤ) :
    ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖
      ≤ (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖ * (10 * (K : ℝ) ^ (-2 : ℝ))) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK1R : (K : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hKK1
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- pull the constants out
  have hpull : ∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))
      = ((1 / (n : ℂ) ^ 2) * (c * (c - 1))) *
        ∫ y in (K : ℝ)..(K1 : ℝ),
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
            (y : ℂ) ^ (c - 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun y _ => by ring)
  -- the oscillation bound on the pure exponential-power integral
  have hcore : ‖∫ y in (K : ℝ)..(K1 : ℝ),
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (y : ℂ) ^ (c - 2))‖ ≤ 10 * (K : ℝ) ^ (-2 : ℝ) := by
    have hcongr : ∫ y in (K : ℝ)..(K1 : ℝ),
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
          (y : ℂ) ^ (c - 2))
        = ∫ y in (K : ℝ)..(K1 : ℝ), (((y ^ (-2 : ℝ) : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ)) * y + (-t) * Real.log y : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hK1R] at hy
      exact mode_integrand_eq2 c t hre him (by linarith [hy.1]) n
    rw [hcongr]
    refine osc_integral_bound2 hK0 hK1R hb4 ?_ ?_
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn
      have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
      have habs : |2 * Real.pi * (n : ℝ)| = 2 * Real.pi * |(n : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        norm_num
      rw [habs]
      nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
    · simpa using ht2
  rw [hpull, norm_mul]
  have hcoef : ‖(1 / (n : ℂ) ^ 2) * (c * (c - 1))‖ = (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖) := by
    rw [norm_mul, norm_mul, norm_one_div_sq_intCast_aux]
  rw [hcoef]
  have hnn : (0 : ℝ) ≤ (1 / (n : ℝ) ^ 2) * (‖c‖ * ‖c - 1‖) := by
    have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      positivity
    have := norm_nonneg c
    have := norm_nonneg (c - 1)
    positivity
  exact (mul_le_mul_of_nonneg_left hcore hnn).trans (le_of_eq (by ring))

lemma bern_integral_bound2 (c : ℂ) (t : ℝ) (hre : c.re = 0) (him : c.im = -t)
    (hc2 : c - 2 ≠ 0) (K K1 : ℕ) (hK : 1 ≤ K) (hKK1 : K ≤ K1)
    (hb4 : (K1 : ℝ) ≤ 4 * (K : ℝ)) (ht2 : |t| ≤ 2 * (K : ℝ)) :
    ‖∫ y in (K : ℝ)..(K1 : ℝ), ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖
      ≤ 4 * (‖c‖ * ‖c - 1‖ * (10 * (K : ℝ) ^ (-2 : ℝ))) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK1R : (K : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hKK1
  set M : ℝ := ‖c‖ * ‖c - 1‖ * (10 * (K : ℝ) ^ (-2 : ℝ)) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hMsum : Summable fun n : ℤ => (1 / (n : ℝ) ^ 2) * M :=
    summable_one_div_sq_int_aux.mul_right M
  have hper : ∀ n : ℤ,
      ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖ ≤ (1 / (n : ℝ) ^ 2) * M := by
    intro n
    rw [hM]
    exact mode_bound2 c t hre him K K1 hK hKK1 hb4 ht2 n
  have hsummF : Summable fun n : ℤ =>
      ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hper hMsum
  have htsum : (∑' n : ℤ, ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖) ≤ 4 * M := by
    have h1 : (∑' n : ℤ, ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖) ≤ ∑' n : ℤ, (1 / (n : ℝ) ^ 2) * M :=
      Summable.tsum_le_tsum hper hsummF hMsum
    have h2 : (∑' n : ℤ, (1 / (n : ℝ) ^ 2) * M) = (∑' n : ℤ, (1 / (n : ℝ) ^ 2)) * M :=
      tsum_mul_right
    have h3 : (∑' n : ℤ, (1 / (n : ℝ) ^ 2)) ≤ 4 := int_tsum_inv_sq_le_four_aux
    calc (∑' n : ℤ, ‖∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
          (c * (c - 1) * (y : ℂ) ^ (c - 2))‖)
        ≤ ∑' n : ℤ, (1 / (n : ℝ) ^ 2) * M := h1
      _ = (∑' n : ℤ, (1 / (n : ℝ) ^ 2)) * M := h2
      _ ≤ 4 * M := mul_le_mul_of_nonneg_right h3 hM0
  have hid := integral_B2_fourier_gen (c := c) (a := (K : ℝ)) (b := (K1 : ℝ)) hK0 hK1R hre hc2
  rw [hid, norm_mul, norm_one_div_two_pi_sq_aux]
  have hnorm : ‖∑' n : ℤ, ∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖ ≤ 4 * M :=
    (norm_tsum_le_tsum_norm hsummF).trans htsum
  have hcoef : 1 / (2 * Real.pi ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hstep : 1 / (2 * Real.pi ^ 2) * ‖∑' n : ℤ, ∫ y in (K : ℝ)..(K1 : ℝ), (1 / (n : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ)) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2))‖ ≤ 1 * (4 * M) :=
    mul_le_mul hcoef hnorm (norm_nonneg _) (by norm_num)
  rw [hM] at hstep ⊢
  linarith



lemma norm_three_le_a (a b c : ℂ) : ‖a + b + (-c)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h := norm_add_le (a + b) (-c)
  rw [norm_neg] at h
  have h4 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  linarith

lemma rhs_lower_half (t : ℝ) :
    (1 / 2 : ℝ) ≤ Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
  have hs : (1 : ℝ) ≤ Real.sqrt (|t| + 1) :=
    Real.one_le_sqrt.mpr (by linarith [abs_nonneg t])
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
    _ ≤ Real.sqrt (|t| + 1) * Real.log 2 :=
        mul_le_mul hs hl2 (by norm_num) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (|t| + 1) * Real.log (|t| + 2) :=
        mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)

lemma norm_integral_cpow_it_le_abs (t : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖∫ y in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ |b - a| := by
  rcases le_total a b with h | h
  · have hres := norm_integral_cpow_it_le t (by linarith : 0 < a) h
    rwa [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [intervalIntegral.integral_symm]
    have hres := norm_integral_cpow_it_le t (by linarith : 0 < b) h
    rw [norm_neg, show b - a = -(a - b) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hres

lemma bernoulliFun_two_eq_aux (x : ℝ) :
    bernoulliFun 2 x = x ^ 2 - x + 1 / 6 := by
  rw [bernoulliFun_two]
  norm_num

lemma bernoulli_two_fract_norm_le (y : ℝ) :
    ‖((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)‖ ≤ 1 / 6 := by
  rw [Complex.norm_real, Real.norm_eq_abs, bernoulliFun_two_eq_aux (Int.fract y)]
  have hx0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hx1 : (Int.fract y : ℝ) < 1 := Int.fract_lt_one y
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract y - 1 / 2)]

lemma norm_integral_cpow_it_le_twenty (t : ℝ) (ht : 1 ≤ |t|) {a b : ℝ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 3 * a) (ha4 : a ≤ 4 * |t|) :
    ‖∫ y in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 20 := by
  let c : ℂ := -(t : ℂ) * Complex.I
  have hcre : c.re = 0 := by dsimp [c]; simp
  have hcim : c.im = -t := by dsimp [c]; simp
  have hformula : ∫ y in a..b, (y : ℂ) ^ c =
      ((b : ℂ) ^ (c + 1) - (a : ℂ) ^ (c + 1)) / (c + 1) :=
    integral_cpow (a := a) (b := b) (r := c) (Or.inl (by rw [hcre]; norm_num))
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hre1 : (c + 1).re = 1 := by simp [Complex.add_re, hcre]
  have him1 : (c + 1).im = -t := by simp [Complex.add_im, hcim]
  have hnb : ‖(b : ℂ) ^ (c + 1)‖ = b := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb0, hre1, Real.rpow_one]
  have hna : ‖(a : ℂ) ^ (c + 1)‖ = a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha0, hre1, Real.rpow_one]
  have hden : |t| ≤ ‖c + 1‖ := by
    calc |t| = |(c + 1).im| := by rw [him1]; simp
      _ ≤ ‖c + 1‖ := Complex.abs_im_le_norm _
  have hdenpos : 0 < ‖c + 1‖ := lt_of_lt_of_le (by linarith) hden
  have hnum : ‖(b : ℂ) ^ (c + 1) - (a : ℂ) ^ (c + 1)‖ ≤ b + a := by
    calc _ ≤ ‖(b : ℂ) ^ (c + 1)‖ + ‖(a : ℂ) ^ (c + 1)‖ := norm_sub_le _ _
      _ = b + a := by rw [hnb, hna]
  have hrewrite : ‖∫ y in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ =
      ‖(b : ℂ) ^ (c + 1) - (a : ℂ) ^ (c + 1)‖ / ‖c + 1‖ := by
    change ‖∫ y in a..b, (y : ℂ) ^ c‖ = _
    rw [hformula, norm_div]
  rw [hrewrite]
  have hratio : (b + a) / ‖c + 1‖ ≤ 20 := by
    have hba : b + a ≤ 4 * a := by linarith
    have hnum_le : b + a ≤ 16 * |t| := by
      have : 4 * a ≤ 16 * |t| := by linarith
      linarith
    have := div_le_div_of_nonneg_right hnum_le hdenpos.le
    have : (16 * |t|) / ‖c + 1‖ ≤ 16 := by
      rw [div_le_iff₀ hdenpos]
      nlinarith [hden, abs_nonneg t]
    linarith
  calc ‖(b : ℂ) ^ (c + 1) - (a : ℂ) ^ (c + 1)‖ / ‖c + 1‖
      ≤ (b + a) / ‖c + 1‖ := div_le_div_of_nonneg_right hnum hdenpos.le
    _ ≤ 20 := hratio

lemma sum_Ioc_eq_Icc_int (F : ℤ → ℂ) {A B : ℕ} :
    (∑ n ∈ Finset.Ioc A B, F (n : ℤ)) =
      ∑ n ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) ((B : ℕ) : ℤ), F n := by
  apply Finset.sum_bij (fun n (_ : n ∈ Finset.Ioc A B) => (n : ℤ))
  · intro n hn
    simp only [Finset.mem_Icc]
    have h := Finset.mem_Ioc.mp hn
    omega
  · intro n1 _ n2 _ h
    exact_mod_cast h
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨m.toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      have hm0 : 0 ≤ m := by omega
      have hmt : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
      omega
    · have hm0 : 0 ≤ m := by omega
      exact Int.toNat_of_nonneg hm0
  · intro n _; rfl


lemma hasDerivAt_cpow_c_em (c : ℂ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ c) (c * (y : ℂ) ^ (c - 1)) y :=
  hasDerivAt_ofReal_cpow_const hy.ne' hc

lemma continuousOn_cpow_em (c : ℂ) (hc : c ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.uIcc a b) := by
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact (hasDerivAt_cpow_c_em c hc (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

lemma intervalIntegrable_cpow_em (c : ℂ) (hc : c ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ c) volume a b :=
  (continuousOn_cpow_em c hc ha hab).intervalIntegrable

lemma norm_cpow_eq_em {c : ℂ} {y : ℝ} (hy : 0 < y) : ‖(y : ℂ) ^ c‖ = y ^ c.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hy c

/-! ## 2. Combinatorics of `Ico` versus `Ioc` sums -/

lemma sum_Ico_endpoint_em (f : ℕ → ℂ) (a : ℕ) :
    ∀ b, a ≤ b → ∑ n ∈ Finset.Ico a b, f n + f b = ∑ n ∈ Finset.Ioc a b, f n + f a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, Finset.sum_Ioc_succ_top hb]
    linear_combination ih

lemma sum_Ico_shift_em (f : ℕ → ℂ) (a : ℕ) :
    ∀ b, a ≤ b → ∑ n ∈ Finset.Ico a b, f (n + 1) = ∑ n ∈ Finset.Ioc a b, f n := by
  intro b hab
  rw [Finset.sum_Ico_add' f a b 1]
  congr 1
  ext k
  simp only [Finset.mem_Ico, Finset.mem_Ioc]
  omega

lemma sum_Ico_telescope_em (g : ℕ → ℂ) (a : ℕ) :
    ∀ b, a ≤ b → ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring

/-! ## 3. Per-interval Euler–Maclaurin (symmetric form) -/

lemma hasDerivAt_local_weight_em (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ((y - n - 1 / 2 : ℝ) : ℂ)) 1 y := by
  have h1 : HasDerivAt (fun y : ℝ => y - n - 1 / 2 : ℝ → ℝ) 1 y := by
    simpa using ((hasDerivAt_id y).sub_const (n : ℝ)).sub_const (1 / 2)
  simpa using h1.ofReal_comp

/-- First-order Euler–Maclaurin on one unit interval, in trapezoid form. -/
lemma em1_interval_em (f f' : ℝ → ℂ) (n : ℕ)
    (hderiv : ∀ y ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt f (f' y) y)
    (hint : IntervalIntegrable f' volume (n : ℝ) ((n : ℝ) + 1)) :
    ∫ y in (n : ℝ)..((n : ℝ) + 1), ((y - n - 1 / 2 : ℝ) : ℂ) * f' y =
      (f (n : ℝ) + f ((n : ℝ) + 1)) / 2 - ∫ y in (n : ℝ)..((n : ℝ) + 1), f y := by
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => ((y - n - 1 / 2 : ℝ) : ℂ)) (v := f) (u' := fun _ => (1 : ℂ)) (v' := f')
    (fun y _ => hasDerivAt_local_weight_em n y) hderiv intervalIntegrable_const hint
  have h1 : ((n : ℝ) + 1 - n - 1 / 2 : ℝ) = 1 / 2 := by ring
  have h2 : ((n : ℝ) - n - 1 / 2 : ℝ) = -(1 / 2) := by ring
  simp only [h1, h2, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, one_mul] at hb
  rw [hb]
  simp only [one_div]
  push_cast
  ring

/-! ## 4. The Bernoulli function `B₂` -/

lemma bernoulliFun_two_eq_em (x : ℝ) :
    bernoulliFun 2 x = x ^ 2 - x + 1 / 6 := by
  rw [bernoulliFun_two]
  norm_num

lemma hasDerivAt_bernoulliFun_two_em (y : ℝ) :
    HasDerivAt (fun y : ℝ => bernoulliFun 2 y) (2 * y - 1) y := by
  have h := hasDerivAt_bernoulliFun 2 y
  have h2 : ((2 : ℕ) : ℝ) * bernoulliFun (2 - 1) y = 2 * y - 1 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, bernoulliFun_one]
    push_cast
    ring
  rw [h2] at h
  exact h



/-! ## The `saw`-to-`B₂` step on one unit interval, with the explicit polynomial weight -/

lemma hasDerivAt_B2_poly_em (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ)) (((2 : ℝ) * (y - n) - 1 : ℝ)) y := by
  have h1 : HasDerivAt (fun y : ℝ => y - (n : ℝ)) 1 y := by
    simpa using (hasDerivAt_id y).sub_const (n : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => (y - (n : ℝ)) ^ 2 - (y - (n : ℝ)) + 1 / 6)
      (2 * (y - (n : ℝ)) ^ (2 - 1) * 1 - 1) y :=
    ((h1.pow 2).sub h1).add_const (1 / 6)
  have h3 : (2 * (y - (n : ℝ)) ^ (2 - 1) * 1 - 1 : ℝ) = 2 * (y - (n : ℝ)) - 1 := by
    norm_num
  rw [h3] at h2
  exact h2

/-- One integration by parts turning the centred sawtooth against `f'` into the polynomial
`B₂`-weight against `f''`. -/
lemma em2_interval_em (f' f'' : ℝ → ℂ) (n : ℕ)
    (hf' : ∀ y ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hint : IntervalIntegrable f'' volume (n : ℝ) ((n : ℝ) + 1)) :
    ∫ y in (n : ℝ)..((n : ℝ) + 1), ((y - n - 1 / 2 : ℝ) : ℂ) * f' y =
      (f' ((n : ℝ) + 1) - f' (n : ℝ)) / 12 -
        (1 / 2) * ∫ y in (n : ℝ)..((n : ℝ) + 1),
          (((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ) : ℂ) * f'' y := by
  have hB := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => (((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ) : ℂ))
    (v := f')
    (u' := fun y : ℝ => (((2 : ℝ) * (y - n) - 1 : ℝ) : ℂ))
    (v' := f'')
    (fun y _ => (hasDerivAt_B2_poly_em n y).ofReal_comp) hf'
    (by
      have hc : Continuous fun y : ℝ => (((2 : ℝ) * (y - n) - 1 : ℝ) : ℂ) := by fun_prop
      exact hc.intervalIntegrable _ _) hint
  have h1 : ((((n : ℝ) + 1 - n) ^ 2 - ((n : ℝ) + 1 - n) + 1 / 6 : ℝ) : ℂ) = 1 / 6 := by
    norm_num
  have h0 : ((((n : ℝ) - n) ^ 2 - ((n : ℝ) - n) + 1 / 6 : ℝ) : ℂ) = 1 / 6 := by
    norm_num
  rw [h1, h0] at hB
  have hJ : ∫ y in (n : ℝ)..((n : ℝ) + 1), (((2 : ℝ) * (y - n) - 1 : ℝ) : ℂ) * f' y
      = 2 * ∫ y in (n : ℝ)..((n : ℝ) + 1), ((y - n - 1 / 2 : ℝ) : ℂ) * f' y := by
    rw [show (∫ y in (n : ℝ)..((n : ℝ) + 1), (((2 : ℝ) * (y - n) - 1 : ℝ) : ℂ) * f' y)
        = ∫ y in (n : ℝ)..((n : ℝ) + 1),
            (2 : ℂ) * (((y - n - 1 / 2 : ℝ) : ℂ) * f' y) from by
      refine intervalIntegral.integral_congr fun y _ => ?_
      push_cast
      ring]
    exact intervalIntegral.integral_const_mul 2 _
  rw [hJ] at hB
  linear_combination (1 / 2 : ℂ) * hB

/-- On a unit interval the periodic `B₂` agrees with the explicit polynomial a.e. -/
lemma B2_fract_eq_poly_em (f'' : ℝ → ℂ) (n : ℕ) :
    ∫ y in (n : ℝ)..((n : ℝ) + 1), ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y =
      ∫ y in (n : ℝ)..((n : ℝ) + 1),
        (((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ) : ℂ) * f'' y := by
  refine intervalIntegral.integral_congr_ae (μ := volume) ?_
  have hae : ∀ᵐ y : ℝ ∂volume, y ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hae] with y hy hyin
  rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hyin
  obtain ⟨hy1, hy2⟩ := hyin
  have hfl : ⌊y⌋ = (n : ℤ) :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith,
      by have h2 : y < (n : ℝ) + 1 := lt_of_le_of_ne hy2 hy; push_cast; linarith⟩
  have hfr : Int.fract y = y - n := by
    rw [← Int.self_sub_floor y, hfl]
    push_cast
    ring
  rw [hfr, bernoulliFun_two_eq_em]

lemma intervalIntegrable_B2_fract_em (c : ℂ) (hc2 : c - 2 ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    IntervalIntegrable
      (fun y : ℝ => ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * (c * (c - 1) * (y : ℂ) ^ (c - 2)))
      volume (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hcont : ContinuousOn
      (fun y : ℝ => (((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ) : ℂ) *
        (c * (c - 1) * (y : ℂ) ^ (c - 2)))
      (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
    apply ContinuousOn.mul
    · have : Continuous fun y : ℝ => (((y - n) ^ 2 - (y - n) + 1 / 6 : ℝ) : ℂ) := by fun_prop
      exact this.continuousOn
    · intro y hy
      rw [Set.uIcc_of_le hle] at hy
      have hy0 : 0 < y := lt_of_lt_of_le (by linarith : (0:ℝ) < (n:ℝ)) hy.1
      exact (((hasDerivAt_cpow_c_em (c - 2) hc2 hy0).const_mul (c * (c - 1))).continuousAt).continuousWithinAt
  refine hcont.intervalIntegrable.congr_uIoo ?_
  intro y hy
  rw [Set.uIoo_of_le hle] at hy
  have hfl : ⌊y⌋ = (n : ℤ) :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith [hy.1.le],
      by push_cast; linarith [hy.2]⟩
  have hfr : Int.fract y = y - n := by
    rw [← Int.self_sub_floor y, hfl]
    push_cast
    ring
  simp only []
  rw [hfr, bernoulliFun_two_eq_em]

/-! ## Summation plumbing -/

lemma sum_Ico_shift_r_em (f : ℝ → ℂ) (a : ℕ) :
    ∀ b, a ≤ b → ∑ n ∈ Finset.Ico a b, f ((n : ℝ) + 1) = ∑ n ∈ Finset.Ioc a b, f (n : ℝ) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, Finset.sum_Ioc_succ_top hb, ih]
    norm_num

lemma sum_integral_units_em (g : ℝ → ℂ) (K K1 : ℕ) (hKK1 : K ≤ K1)
    (hg : ∀ n ∈ Finset.Ico K K1, IntervalIntegrable g volume (n : ℝ) ((n : ℝ) + 1)) :
    ∑ n ∈ Finset.Ico K K1, ∫ y in (n : ℝ)..((n : ℝ) + 1), g y
      = ∫ y in (K : ℝ)..(K1 : ℝ), g y := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := g)
    (a := fun k : ℕ => (k : ℝ)) hKK1
    (fun k hk => by
      have hk' : k ∈ Finset.Ico K K1 := by
        rw [Finset.mem_Ico]; exact ⟨hk.1, hk.2⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hg k hk')
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-! ## The block form of second-order Euler–Maclaurin -/

lemma em2_block_em (f f' f'' : ℝ → ℂ) (K K1 : ℕ) (hK1 : 1 ≤ K) (hKK1 : K ≤ K1)
    (hf : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt f' (f'' y) y)
    (hf_int : ∀ n ∈ Finset.Ico K K1, IntervalIntegrable f volume (n : ℝ) ((n : ℝ) + 1))
    (hf'_int : ∀ n ∈ Finset.Ico K K1, IntervalIntegrable f' volume (n : ℝ) ((n : ℝ) + 1))
    (hf''_int : ∀ n ∈ Finset.Ico K K1, IntervalIntegrable f'' volume (n : ℝ) ((n : ℝ) + 1))
    (hQ_int : ∀ n ∈ Finset.Ico K K1,
      IntervalIntegrable (fun y => ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
        volume (n : ℝ) ((n : ℝ) + 1)) :
    ∑ n ∈ Finset.Ioc K K1, f (n : ℝ) - ∫ y in (K : ℝ)..(K1 : ℝ), f y =
      (f (K1 : ℝ) - f (K : ℝ)) / 2 + (f' (K1 : ℝ) - f' (K : ℝ)) / 12
        - (1 / 2) * ∫ y in (K : ℝ)..(K1 : ℝ),
            ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y := by
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hstep : ∀ n ∈ Finset.Ico K K1,
      (f (n : ℝ) + f ((n : ℝ) + 1)) / 2 - ∫ y in (n : ℝ)..((n : ℝ) + 1), f y =
      (f' ((n : ℝ) + 1) - f' (n : ℝ)) / 12 -
        (1 / 2) * ∫ y in (n : ℝ)..((n : ℝ) + 1),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y := by
    intro n hn
    have hnK : K ≤ n := (Finset.mem_Ico.1 hn).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have h1 : 1 ≤ n := le_trans hK1 hnK
      exact_mod_cast h1
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hdf : ∀ y ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt f (f' y) y := by
      intro y hy
      rw [Set.uIcc_of_le hle] at hy
      exact hf y (le_trans hn1 hy.1)
    have hdf' : ∀ y ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt f' (f'' y) y := by
      intro y hy
      rw [Set.uIcc_of_le hle] at hy
      exact hf' y (le_trans hn1 hy.1)
    rw [← em1_interval_em f f' n hdf (hf'_int n hn)]
    rw [em2_interval_em f' f'' n hdf' (hf''_int n hn)]
    rw [B2_fract_eq_poly_em f'' n]
  have hsum := Finset.sum_congr rfl hstep
  -- evaluate the four sums
  have hS1 : ∑ n ∈ Finset.Ico K K1, (f (n : ℝ) + f ((n : ℝ) + 1)) / 2
      = ∑ n ∈ Finset.Ioc K K1, f (n : ℝ) + (f (K : ℝ) - f (K1 : ℝ)) / 2 := by
    have hs : ∑ n ∈ Finset.Ico K K1, (f (n : ℝ) + f ((n : ℝ) + 1)) / 2
        = (1 / 2) * ((∑ n ∈ Finset.Ico K K1, f (n : ℝ))
            + ∑ n ∈ Finset.Ico K K1, f ((n : ℝ) + 1)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have hIco : ∑ n ∈ Finset.Ico K K1, f (n : ℝ)
        = ∑ n ∈ Finset.Ioc K K1, f (n : ℝ) + f (K : ℝ) - f (K1 : ℝ) := by
      linear_combination sum_Ico_endpoint_em (fun k : ℕ => f (k : ℝ)) K K1 hKK1
    rw [hs, sum_Ico_shift_r_em f K K1 hKK1, hIco]
    ring
  have hS2 : ∑ n ∈ Finset.Ico K K1, ∫ y in (n : ℝ)..((n : ℝ) + 1), f y
      = ∫ y in (K : ℝ)..(K1 : ℝ), f y := sum_integral_units_em f K K1 hKK1 hf_int
  have hS3 : ∑ n ∈ Finset.Ico K K1, (f' ((n : ℝ) + 1) - f' (n : ℝ)) / 12
      = (f' (K1 : ℝ) - f' (K : ℝ)) / 12 := by
    have hs : ∑ n ∈ Finset.Ico K K1, (f' ((n : ℝ) + 1) - f' (n : ℝ)) / 12
        = (1 / 12) * ∑ n ∈ Finset.Ico K K1, (f' ((n : ℝ) + 1) - f' (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have ht : ∑ n ∈ Finset.Ico K K1, (f' ((n : ℝ) + 1) - f' (n : ℝ))
        = f' (K1 : ℝ) - f' (K : ℝ) := by
      have h := sum_Ico_telescope_em (fun k : ℕ => f' (k : ℝ)) K K1 hKK1
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [hs, ht]
    ring
  have hS4 : ∑ n ∈ Finset.Ico K K1, (1 / 2) * ∫ y in (n : ℝ)..((n : ℝ) + 1),
        ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y
      = (1 / 2) * ∫ y in (K : ℝ)..(K1 : ℝ),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y := by
    rw [← Finset.mul_sum,
      sum_integral_units_em (fun y => ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y) K K1 hKK1 hQ_int]
  simp only [Finset.sum_sub_distrib, hS1, hS2, hS3, hS4] at hsum
  linear_combination hsum


set_option maxHeartbeats 1000000 in
lemma base_discrepancy (t : ℝ) {M V : ℝ} (hM : 1 ≤ M) (hMV : M ≤ V) (hV2 : V ≤ 2 * M) :
    ‖(∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
       ∫ y in M..V, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
  set A : ℕ := ⌊M⌋₊ with hAdef
  set B : ℕ := ⌊V⌋₊ with hBdef
  have hM0 : 0 < M := by linarith
  have hV0 : 0 < V := by linarith
  have hA1 : 1 ≤ A := by
    rw [hAdef]
    exact (Nat.le_floor_iff hM0.le).mpr (by exact_mod_cast hM)
  have hAB : A ≤ B := by rw [hAdef, hBdef]; exact Nat.floor_mono hMV
  have hAR : (A : ℝ) ≤ M := by rw [hAdef]; exact Nat.floor_le hM0.le
  have hBR : (B : ℝ) ≤ V := by rw [hBdef]; exact Nat.floor_le hV0.le
  have hA1R : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hB1R : (1 : ℝ) ≤ B := le_trans hA1R (by exact_mod_cast hAB)
  have hA0R : (0 : ℝ) < A := by linarith
  have hB0R : (0 : ℝ) < B := by linarith
  have hMA : M < (A : ℝ) + 1 := by rw [hAdef]; exact Nat.lt_floor_add_one M
  have hVB : V < (B : ℝ) + 1 := by rw [hBdef]; exact Nat.lt_floor_add_one V
  have hMle2A : M ≤ 2 * (A : ℝ) := by linarith
  have hVle4A : V ≤ 4 * (A : ℝ) := by linarith
  have hBle4A : (B : ℝ) ≤ 4 * (A : ℝ) := le_trans hBR hVle4A
  let c : ℂ := -(t : ℂ) * Complex.I
  have hcre : c.re = 0 := by dsimp [c]; simp
  have hcim : c.im = -t := by dsimp [c]; simp
  have hc2 : c - 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.sub_re, hcre] at hr
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ c
  let f' : ℝ → ℂ := fun y => c * (y : ℂ) ^ (c - 1)
  let f'' : ℝ → ℂ := fun y => c * ((c - 1) * (y : ℂ) ^ (c - 1 - 1))
  have hfderiv : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt f (f' y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    simpa [f, f', c] using hasDerivAt_cpow_it t hy0
  have hf'deriv : ∀ y ∈ Set.Ici (1 : ℝ), HasDerivAt f' (f'' y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    simpa [f', f'', c] using hasDerivAt_cpow_it' t hy0
  have hf_int : ∀ n ∈ Finset.Ico A B, IntervalIntegrable f volume (n : ℝ) ((n : ℝ) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbase := intervalIntegrable_cpow_real (-(t : ℂ) * Complex.I) hpos
      (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    simpa [f, c] using hbase
  have hf'_int : ∀ n ∈ Finset.Ico A B, IntervalIntegrable f' volume (n : ℝ) ((n : ℝ) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbase := (intervalIntegrable_cpow_real (c - 1) hpos
      (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).const_mul c
    simpa [f', c] using hbase
  have hf''_int : ∀ n ∈ Finset.Ico A B, IntervalIntegrable f'' volume (n : ℝ) ((n : ℝ) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbase := ((intervalIntegrable_cpow_real (c - 1 - 1) hpos
      (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).const_mul (c - 1)).const_mul c
    simpa [f'', c] using hbase
  have hQ_int : ∀ n ∈ Finset.Ico A B,
      IntervalIntegrable (fun y : ℝ => ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
        volume (n : ℝ) ((n : ℝ) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hbase := intervalIntegrable_B2_fract_em c hc2 n hn1
    refine hbase.congr_ae ?_
    filter_upwards with y
    dsimp [f'']
    rw [show c - 1 - 1 = c - 2 by ring]
    ring
  have hem2 := em2_block_em f f' f'' A B hA1 hAB hfderiv hf'deriv hf_int hf'_int hf''_int hQ_int
  have hf_norm1 : ∀ y : ℝ, 0 < y → ‖f y‖ = 1 := by
    intro y hy
    dsimp [f, c]
    exact norm_cpow_it t hy
  have hc_norm : ‖c‖ = |t| := by
    dsimp [c]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hf'_norm : ∀ y : ℝ, 0 < y → ‖f' y‖ = |t| / y := by
    intro y hy
    dsimp [f']
    rw [norm_mul, hc_norm, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : (c - 1).re = -1 := by
      rw [Complex.sub_re, hcre]; norm_num
    rw [hre, Real.rpow_neg_one, div_eq_mul_inv]
  have hf''_norm : ∀ y : ℝ, 0 < y → ‖f'' y‖ ≤ |t| * (|t| + 1) / y ^ 2 := by
    intro y hy
    have h2 : ‖c - 1‖ ≤ |t| + 1 := by
      calc ‖c - 1‖ ≤ ‖c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = |t| + 1 := by rw [hc_norm]; norm_num
    have hpown : ‖(y : ℂ) ^ (c - 1 - 1)‖ = y ^ (-2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      have hre : (c - 1 - 1).re = -2 := by
        simp only [Complex.sub_re, hcre, Complex.one_re]
        norm_num
      rw [hre]
    have hy2 : y ^ (-2 : ℝ) = 1 / y ^ 2 := by
      rw [Real.rpow_neg hy.le, Real.rpow_two, one_div]
    have hfdef : f'' y = c * ((c - 1) * (y : ℂ) ^ (c - 1 - 1)) := rfl
    have hnorm : ‖c * ((c - 1) * (y : ℂ) ^ (c - 1 - 1))‖ =
        ‖c‖ * (‖c - 1‖ * ‖(y : ℂ) ^ (c - 1 - 1)‖) := by
      rw [norm_mul c ((c - 1) * (y : ℂ) ^ (c - 1 - 1)),
        norm_mul (c - 1) ((y : ℂ) ^ (c - 1 - 1))]
    rw [hfdef, hnorm, hc_norm, hpown, hy2]
    have h1 : ‖c - 1‖ * (1 / y ^ 2) ≤ (|t| + 1) * (1 / y ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h2' : |t| * (‖c - 1‖ * (1 / y ^ 2)) ≤ |t| * ((|t| + 1) * (1 / y ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
    calc |t| * (‖c - 1‖ * (1 / y ^ 2)) ≤ |t| * ((|t| + 1) * (1 / y ^ 2)) := h2'
      _ = |t| * (|t| + 1) / y ^ 2 := by ring
  have hboundary : ‖(∫ y in ((A : ℕ) : ℝ)..((B : ℕ) : ℝ), f y) - ∫ y in M..V, f y‖ ≤ 2 := by
    have hABint : IntervalIntegrable f volume (A : ℝ) (B : ℝ) := by
      simpa [f] using intervalIntegrable_cpow_real c hA0R (by exact_mod_cast hAB)
    have hMVint : IntervalIntegrable f volume M V := by
      simpa [f] using intervalIntegrable_cpow_real c hM0 hMV
    have hAMint : IntervalIntegrable f volume (A : ℝ) M := by
      simpa [f] using intervalIntegrable_cpow_real c hA0R hAR
    have hcomm := intervalIntegral.integral_interval_sub_interval_comm hABint hMVint hAMint
    rw [hcomm]
    have h1 : ‖∫ y in (A : ℝ)..M, f y‖ ≤ 1 := by
      have hle : ‖∫ y in (A : ℝ)..M, f y‖ ≤ M - (A : ℝ) := by
        simpa [f, c] using norm_integral_cpow_it_le t hA0R hAR
      linarith
    have h2 : ‖∫ y in (B : ℝ)..V, f y‖ ≤ 1 := by
      have hle : ‖∫ y in (B : ℝ)..V, f y‖ ≤ V - (B : ℝ) := by
        simpa [f, c] using norm_integral_cpow_it_le t hB0R hBR
      linarith
    calc ‖(∫ y in (A : ℝ)..M, f y) - (∫ y in (B : ℝ)..V, f y)‖
        ≤ ‖∫ y in (A : ℝ)..M, f y‖ + ‖∫ y in (B : ℝ)..V, f y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hsplit : (∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
        ∫ y in M..V, (y : ℂ) ^ (-(t : ℂ) * Complex.I) =
      ((∑ n ∈ Finset.Ioc A B, f (n : ℝ)) - ∫ y in (A : ℝ)..(B : ℝ), f y) +
        ((∫ y in (A : ℝ)..(B : ℝ), f y) - ∫ y in M..V, f y) := by
    have hsum : (∑ n ∈ Finset.Ioc A B, f (n : ℝ)) =
        ∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      rw [hAdef, hBdef]; rfl
    have hint : ∫ y in (A : ℝ)..(B : ℝ), f y =
        ∫ y in ((⌊M⌋₊ : ℕ) : ℝ)..((⌊V⌋₊ : ℕ) : ℝ), (y : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      rw [hAdef, hBdef]
    rw [← hsum, ← hint]
    ring
  have hKnn : (0 : ℝ) ≤ Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
    have := rhs_lower_half t; linarith
  have hmain : ‖(∑ n ∈ Finset.Ioc A B, f (n : ℝ)) - (∫ y in (A : ℝ)..(B : ℝ), f y)‖
      ≤ 15000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
    by_cases ht1 : |t| ≤ 1
    · rw [hem2]
      have hfd : ‖f (B : ℝ) - f (A : ℝ)‖ ≤ 2 := by
        have h1 := hf_norm1 (B : ℝ) hB0R
        have h2 := hf_norm1 (A : ℝ) hA0R
        have := norm_sub_le (f (B : ℝ)) (f (A : ℝ))
        linarith
      have hf'd : ‖f' (B : ℝ) - f' (A : ℝ)‖ ≤ 2 := by
        have h1 := hf'_norm (B : ℝ) hB0R
        have h2 := hf'_norm (A : ℝ) hA0R
        have hBd : |t| / (B : ℝ) ≤ 1 := by
          rw [div_le_one hB0R]; linarith [ht1, hB1R]
        have hAd : |t| / (A : ℝ) ≤ 1 := by
          rw [div_le_one hA0R]; linarith [ht1, hA1R]
        have := norm_sub_le (f' (B : ℝ)) (f' (A : ℝ))
        rw [h1, h2] at this
        linarith
      have hintb : ‖∫ y in (A : ℝ)..(B : ℝ),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ ≤ 1 := by
        have hpt : ∀ᵐ y ∂volume, y ∈ Set.uIoc (A : ℝ) (B : ℝ) →
            ‖((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ ≤ 1 / (3 * (A : ℝ) ^ 2) := by
          filter_upwards with y hy
          rw [Set.uIoc_of_le (by exact_mod_cast hAB)] at hy
          have hyA : (A : ℝ) ≤ y := hy.1.le
          have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hA0R hyA
          rw [norm_mul]
          have hB2 := bernoulli_two_fract_norm_le y
          have hf2 := hf''_norm y hy0
          have h1 : |t| * (|t| + 1) ≤ 2 := by
            have := abs_nonneg t; nlinarith
          have hyA2 : (A : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hA0R.le hyA 2
          have hdiv : 1 / y ^ 2 ≤ 1 / (A : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hyA2
          have hf2' : ‖f'' y‖ ≤ 2 / (A : ℝ) ^ 2 := by
            have hnum : |t| * (|t| + 1) / y ^ 2 ≤ 2 / (A : ℝ) ^ 2 := by
              calc |t| * (|t| + 1) / y ^ 2 = |t| * (|t| + 1) * (1 / y ^ 2) := by ring
                _ ≤ 2 * (1 / (A : ℝ) ^ 2) := by
                  apply mul_le_mul h1 hdiv (by positivity) (by norm_num)
                _ = 2 / (A : ℝ) ^ 2 := by ring
            linarith
          calc ‖((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ)‖ * ‖f'' y‖
              ≤ (1 / 6) * (2 / (A : ℝ) ^ 2) :=
                mul_le_mul hB2 hf2' (norm_nonneg _) (by norm_num)
            _ = 1 / (3 * (A : ℝ) ^ 2) := by ring
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae
          (a := (A : ℝ)) (b := (B : ℝ))
          (f := fun y : ℝ => ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
          (C := 1 / (3 * (A : ℝ) ^ 2)) hpt
        have hlen : |(B : ℝ) - (A : ℝ)| ≤ 3 * (A : ℝ) := by
          have hABr : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
          rw [abs_of_nonneg (by linarith)]
          linarith
        calc ‖∫ y in (A : ℝ)..(B : ℝ),
              ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖
            ≤ (1 / (3 * (A : ℝ) ^ 2)) * |(B : ℝ) - (A : ℝ)| := hnorm
          _ ≤ (1 / (3 * (A : ℝ) ^ 2)) * (3 * (A : ℝ)) :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 1 / (A : ℝ) := by field_simp
          _ ≤ 1 := by rw [div_le_one hA0R]; exact hA1R
      have hexpr : (f (B : ℝ) - f (A : ℝ)) / 2 + (f' (B : ℝ) - f' (A : ℝ)) / 12 -
            (1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
              ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y =
          ((f (B : ℝ) - f (A : ℝ)) / 2) + ((f' (B : ℝ) - f' (A : ℝ)) / 12) +
            (-((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
              ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)) := by ring
      rw [hexpr]
      have ht3 := norm_three_le_a ((f (B : ℝ) - f (A : ℝ)) / 2)
        ((f' (B : ℝ) - f' (A : ℝ)) / 12)
        ((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
      have hn1 : ‖(f (B : ℝ) - f (A : ℝ)) / 2‖ ≤ 1 := by
        rw [norm_div]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        linarith [norm_nonneg (f (B : ℝ) - f (A : ℝ))]
      have hn2 : ‖(f' (B : ℝ) - f' (A : ℝ)) / 12‖ ≤ 1 / 6 := by
        rw [norm_div]
        have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
        rw [h12]
        linarith [norm_nonneg (f' (B : ℝ) - f' (A : ℝ))]
      have hn3 : ‖(1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ ≤ 1 / 2 := by
        rw [norm_mul]
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h12]
        have := hintb
        have hnn := norm_nonneg (∫ y in (A : ℝ)..(B : ℝ),
          ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
        linarith
      have hfinal : ‖((f (B : ℝ) - f (A : ℝ)) / 2) + ((f' (B : ℝ) - f' (A : ℝ)) / 12) +
            (-((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
              ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y))‖ ≤ 5 / 3 := by
        calc _ ≤ ‖(f (B : ℝ) - f (A : ℝ)) / 2‖ +
              ‖(f' (B : ℝ) - f' (A : ℝ)) / 12‖ +
              ‖(1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
                ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ := ht3
          _ ≤ 1 + 1 / 6 + 1 / 2 := by linarith
          _ = 5 / 3 := by norm_num
      have hlow := rhs_lower_half t
      linarith [hKnn]
    · have ht2 : (1 : ℝ) ≤ |t| := by linarith
      by_cases hM4 : 4 * |t| ≤ M
      · -- large M: Fourier refined Euler-Maclaurin
        rw [hem2]
        have hA2t : 2 * |t| ≤ (A : ℝ) := by nlinarith [hMle2A, hM4]
        have hfd : ‖f (B : ℝ) - f (A : ℝ)‖ ≤ 2 := by
          have h1 := hf_norm1 (B : ℝ) hB0R
          have h2 := hf_norm1 (A : ℝ) hA0R
          have := norm_sub_le (f (B : ℝ)) (f (A : ℝ))
          linarith
        have hf'd : ‖f' (B : ℝ) - f' (A : ℝ)‖ ≤ 2 := by
          have h1 := hf'_norm (B : ℝ) hB0R
          have h2 := hf'_norm (A : ℝ) hA0R
          have hBd : |t| / (B : ℝ) ≤ (1 : ℝ) / 2 := by
            rw [div_le_iff₀ hB0R]
            have hABR : (B : ℝ) ≥ A := by exact_mod_cast hAB
            nlinarith [hA2t]
          have hAd : |t| / (A : ℝ) ≤ (1 : ℝ) / 2 := by
            rw [div_le_iff₀ hA0R]; nlinarith [hA2t]
          have := norm_sub_le (f' (B : ℝ)) (f' (A : ℝ))
          rw [h1, h2] at this
          linarith
        have hintb : ‖∫ y in (A : ℝ)..(B : ℝ),
            ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ ≤ 50 := by
          have hcongr : ∫ y in (A : ℝ)..(B : ℝ),
              ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y =
              ∫ y in (A : ℝ)..(B : ℝ),
                ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) *
                  (c * (c - 1) * (y : ℂ) ^ (c - 2)) := by
            apply intervalIntegral.integral_congr
            intro y hy
            dsimp [f'']
            rw [show c - 1 - 1 = c - 2 by ring]
            ring
          rw [hcongr]
          have hbern := bern_integral_bound2 c t hcre hcim hc2 A B hA1 hAB hBle4A
            (by linarith [hA2t])
          refine le_trans hbern ?_
          have hAinv : (A : ℝ) ^ (-2 : ℝ) = 1 / (A : ℝ) ^ 2 := by
            rw [Real.rpow_neg hA0R.le, Real.rpow_two, one_div]
          rw [hAinv]
          have hc1 : ‖c - 1‖ ≤ 2 * |t| := by
            calc ‖c - 1‖ ≤ ‖c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ ≤ |t| + |t| := by rw [hc_norm]; norm_num; linarith
              _ = 2 * |t| := by ring
          have hAsq : 4 * |t| ^ 2 ≤ (A : ℝ) ^ 2 := by nlinarith [hA2t]
          have hprod : ‖c‖ * ‖c - 1‖ * (10 * (1 / (A : ℝ) ^ 2)) ≤ 5 := by
            rw [hc_norm]
            have h1 : |t| * ‖c - 1‖ ≤ |t| * (2 * |t|) :=
              mul_le_mul_of_nonneg_left hc1 (abs_nonneg t)
            have h2 : |t| * (2 * |t|) * (10 / (A : ℝ) ^ 2) = 20 * |t| ^ 2 / (A : ℝ) ^ 2 := by ring
            have h3 : |t| ^ 2 / (A : ℝ) ^ 2 ≤ 1 / 4 := by
              rw [div_le_iff₀ (by positivity)]
              linarith [hAsq]
            have h4 : |t| * ‖c - 1‖ * (10 / (A : ℝ) ^ 2) ≤ |t| * (2 * |t|) * (10 / (A : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            rw [h2] at h4
            have h5 : 20 * |t| ^ 2 / (A : ℝ) ^ 2 ≤ 5 := by
              calc 20 * |t| ^ 2 / (A : ℝ) ^ 2 = 20 * (|t| ^ 2 / (A : ℝ) ^ 2) := by ring
                _ ≤ 20 * (1 / 4) := mul_le_mul_of_nonneg_left h3 (by norm_num)
                _ = 5 := by norm_num
            have hgoal_eq : |t| * ‖c - 1‖ * (10 * (1 / (A : ℝ) ^ 2)) =
                |t| * ‖c - 1‖ * (10 / (A : ℝ) ^ 2) := by ring
            rw [hgoal_eq]
            linarith
          have h4 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 4)
          linarith
        have hexpr : (f (B : ℝ) - f (A : ℝ)) / 2 + (f' (B : ℝ) - f' (A : ℝ)) / 12 -
              (1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
                ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y =
            ((f (B : ℝ) - f (A : ℝ)) / 2) + ((f' (B : ℝ) - f' (A : ℝ)) / 12) +
              (-((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
                ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)) := by ring
        rw [hexpr]
        have ht3 := norm_three_le_a ((f (B : ℝ) - f (A : ℝ)) / 2)
          ((f' (B : ℝ) - f' (A : ℝ)) / 12)
          ((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
            ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
        have hn1 : ‖(f (B : ℝ) - f (A : ℝ)) / 2‖ ≤ 1 := by
          rw [norm_div]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]
          linarith [norm_nonneg (f (B : ℝ) - f (A : ℝ))]
        have hn2 : ‖(f' (B : ℝ) - f' (A : ℝ)) / 12‖ ≤ 1 / 6 := by
          rw [norm_div]
          have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
          rw [h12]
          linarith [norm_nonneg (f' (B : ℝ) - f' (A : ℝ))]
        have hn3 : ‖(1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
            ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ ≤ 25 := by
          rw [norm_mul]
          have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [h12]
          have := hintb
          have hnn := norm_nonneg (∫ y in (A : ℝ)..(B : ℝ),
            ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y)
          linarith
        have hfinal : ‖((f (B : ℝ) - f (A : ℝ)) / 2) + ((f' (B : ℝ) - f' (A : ℝ)) / 12) +
              (-((1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
                ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y))‖ ≤ 100 := by
          calc _ ≤ ‖(f (B : ℝ) - f (A : ℝ)) / 2‖ +
                ‖(f' (B : ℝ) - f' (A : ℝ)) / 12‖ +
                ‖(1 / 2) * ∫ y in (A : ℝ)..(B : ℝ),
                  ((bernoulliFun 2 (Int.fract y) : ℝ) : ℂ) * f'' y‖ := ht3
            _ ≤ 1 + 1 / 6 + 25 := by linarith
            _ ≤ 100 := by norm_num
        have hlow := rhs_lower_half t
        linarith [hKnn]
      · -- small M: second derivative test plus explicit integral
        have hMlt : M ≤ 4 * |t| := by linarith
        have hTpos : 0 < |t| / (2 * Real.pi) := by positivity
        set T : ℝ := |t| / (2 * Real.pi) with hTdef
        have hTpos' : 0 < T := hTpos
        have hsum_eq : (∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
            ∑ n ∈ Finset.Ioc A B, PortedVanDerCorput.eK ((-t / (2 * Real.pi)) * Real.log (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          exact (Progression219.eK_log_eq_cpow hn0 t).symm
        have hsum_norm : ‖∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
            ≤ 12000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
          rw [hsum_eq]
          have hnorm_abs : ‖∑ n ∈ Finset.Ioc A B,
              PortedVanDerCorput.eK ((-t / (2 * Real.pi)) * Real.log (n : ℝ))‖ =
              ‖∑ n ∈ Finset.Ioc A B,
                PortedVanDerCorput.eK (T * (-Real.log (n : ℝ)))‖ := by
            have h1 := Progression219.norm_sum_eK_abs (Finset.Ioc A B)
              (fun n : ℕ => Real.log (n : ℝ)) (-t / (2 * Real.pi))
            have habs : |-t / (2 * Real.pi)| = T := by
              dsimp [T]
              rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
            rw [h1, habs]
            have h2 := Progression219.norm_sum_eK_neg (Finset.Ioc A B)
              (fun n : ℕ => T * Real.log (n : ℝ))
            simpa only [mul_neg] using h2.symm
          rw [hnorm_abs]
          have hreind : (∑ n ∈ Finset.Ioc A B,
                PortedVanDerCorput.eK (T * (-Real.log (n : ℝ)))) =
              ∑ n ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) ((B : ℕ) : ℤ),
                PortedVanDerCorput.eK (T * (-Real.log (n : ℝ))) := by
            have h := sum_Ioc_eq_Icc_int (fun m : ℤ =>
              PortedVanDerCorput.eK (T * (-Real.log (m : ℝ)))) (A := A) (B := B)
            simpa using h
          rw [hreind]
          have hlp : M ≤ (1 : ℝ) * (((A + 1 : ℕ) : ℤ) : ℝ) + 0 := by
            push_cast
            linarith
          have hrq : (1 : ℝ) * (((B : ℕ) : ℤ) : ℝ) + 0 ≤ 2 * M := by
            push_cast
            linarith
          have hb := LowFrequency219.logarithmic_second_derivative
            (p := ((A + 1 : ℕ) : ℤ)) (q := ((B : ℕ) : ℤ))
            (a := 1) (T := T) (r := 0) (N := M)
            (by norm_num) hTpos' (by linarith) (by linarith) hlp hrq
          have hb' : ‖∑ n ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) ((B : ℕ) : ℤ),
                PortedVanDerCorput.eK (T * (-Real.log (n : ℝ)))‖
              ≤ 64 * Real.sqrt T + 32 * M / Real.sqrt T := by
            simpa using hb
          have hbound : 64 * Real.sqrt T + 32 * M / Real.sqrt T
              ≤ 6000 * Real.sqrt (|t| + 1) := by
            have hsqrtpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos'
            have hsqrt_le : Real.sqrt T ≤ Real.sqrt (|t| + 1) := by
              apply Real.sqrt_le_sqrt
              have : T ≤ |t| := by
                dsimp [T]; rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
                nlinarith [Real.pi_gt_three, abs_nonneg t]
              linarith [abs_nonneg t]
            have hterm1 : 32 * M / Real.sqrt T ≤ 256 * Real.pi * Real.sqrt T := by
              have h1 : 32 * M / Real.sqrt T ≤ 32 * (4 * |t|) / Real.sqrt T := by
                apply div_le_div_of_nonneg_right _ hsqrtpos.le
                linarith
              have hTrel : |t| = 2 * Real.pi * T := by
                dsimp [T]; field_simp
              have h2 : 32 * (4 * |t|) / Real.sqrt T = 128 * |t| / Real.sqrt T := by ring
              have h3 : 128 * |t| / Real.sqrt T = 128 * (2 * Real.pi * T) / Real.sqrt T := by
                rw [hTrel]
              have h4 : 128 * (2 * Real.pi * T) / Real.sqrt T = 256 * Real.pi * Real.sqrt T := by
                have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos'.le
                field_simp
                nlinarith [hsq]
              linarith
            have hterm2 : 256 * Real.pi * Real.sqrt T ≤ 256 * 4 * Real.sqrt (|t| + 1) := by
              have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
              have hpipos : 0 ≤ Real.pi := Real.pi_pos.le
              calc 256 * Real.pi * Real.sqrt T ≤ 256 * Real.pi * Real.sqrt (|t| + 1) := by
                    apply mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
                _ ≤ 256 * 4 * Real.sqrt (|t| + 1) := by
                    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
                    linarith
            have hterm0 : 64 * Real.sqrt T ≤ 64 * Real.sqrt (|t| + 1) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
            linarith
          have hlow := rhs_lower_half t
          have hKnn' := hKnn
          have hsqrtlog : Real.sqrt (|t| + 1) ≤ 2 * (Real.sqrt (|t| + 1) * Real.log (|t| + 2)) := by
            have hs : 0 ≤ Real.sqrt (|t| + 1) := Real.sqrt_nonneg _
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
              have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
                (by linarith [abs_nonneg t] : (2 : ℝ) ≤ |t| + 2)
              linarith [Real.log_two_gt_d9]
            nlinarith
          calc ‖∑ n ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) ((B : ℕ) : ℤ),
                PortedVanDerCorput.eK (T * (-Real.log (n : ℝ)))‖
              ≤ 64 * Real.sqrt T + 32 * M / Real.sqrt T := hb' 
            _ ≤ 6000 * Real.sqrt (|t| + 1) := hbound
            _ ≤ 6000 * (2 * (Real.sqrt (|t| + 1) * Real.log (|t| + 2))) := by nlinarith
            _ = 12000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by ring
        have hint_bound : ‖∫ y in (A : ℝ)..(B : ℝ), f y‖ ≤ 20 := by
          have habR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
          have hb2R : (B : ℝ) ≤ 3 * (A : ℝ) := by
            have hBlt : (B : ℝ) < 2 * (A : ℝ) + 2 := by nlinarith [hBR, hV2, hMA]
            have hBnat : B < 2 * A + 2 := by exact_mod_cast hBlt
            have : B ≤ 3 * A := by omega
            exact_mod_cast this
          have ha4R : (A : ℝ) ≤ 4 * |t| := by
            have h1 : (A : ℝ) ≤ M := hAR
            linarith
          simpa [f, c] using norm_integral_cpow_it_le_twenty t ht2 hA1R habR hb2R ha4R
        have htri := norm_sub_le (∑ n ∈ Finset.Ioc A B, f (n : ℝ))
          (∫ y in (A : ℝ)..(B : ℝ), f y)
        have hsum_f : (∑ n ∈ Finset.Ioc A B, f (n : ℝ)) =
            ∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by rfl
        have hfinal : ‖(∑ n ∈ Finset.Ioc A B, f (n : ℝ)) - (∫ y in (A : ℝ)..(B : ℝ), f y)‖
            ≤ 15000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
          have h1 : ‖(∑ n ∈ Finset.Ioc A B, f (n : ℝ)) - (∫ y in (A : ℝ)..(B : ℝ), f y)‖
              ≤ ‖∑ n ∈ Finset.Ioc A B, f (n : ℝ)‖ + ‖∫ y in (A : ℝ)..(B : ℝ), f y‖ :=
            norm_sub_le _ _
          have hsum_f' : (∑ n ∈ Finset.Ioc A B, f (n : ℝ)) =
              ∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-(t : ℂ) * Complex.I) := rfl
          rw [hsum_f'] at h1
          have hlow := rhs_lower_half t
          have hK0 := hKnn
          have hboundtot : ‖(∑ n ∈ Finset.Ioc A B, f (n : ℝ)) -
              (∫ y in (A : ℝ)..(B : ℝ), f y)‖
              ≤ 12000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) + 20 := by
            rw [hsum_f']
            linarith [h1, hsum_norm, hint_bound]
          have hgoal2 : 12000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) + 20 ≤
              15000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
            nlinarith [hlow, hK0]
          linarith [hboundtot, hgoal2]
        exact hfinal
  -- combine main and boundary
  have htri := norm_add_le ((∑ n ∈ Finset.Ioc A B, f (n : ℝ)) - (∫ y in (A : ℝ)..(B : ℝ), f y))
    ((∫ y in (A : ℝ)..(B : ℝ), f y) - ∫ y in M..V, f y)
  have hlow := rhs_lower_half t
  rw [hsplit]
  have hK : (0 : ℝ) ≤ Real.sqrt (|t| + 1) * Real.log (|t| + 2) := hKnn
  have hb2 : (2 : ℝ) ≤ 4 * (Real.sqrt (|t| + 1) * Real.log (|t| + 2)) := by linarith
  nlinarith [htri, hmain, hboundary, hK, hlow]







lemma sum_Icc_nat_eq_int (F : ℤ → ℂ) {a b : ℕ} :
    (∑ n ∈ Finset.Icc a b, F (n : ℤ)) =
      ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), F n := by
  apply Finset.sum_bij (fun n (_ : n ∈ Finset.Icc a b) => (n : ℤ))
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n1 _ n2 _ h
    exact_mod_cast h
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : 0 ≤ m := by omega
    refine ⟨m.toNat, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      have hmt : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
      omega
    · exact Int.toNat_of_nonneg hm0
  · intro n _; rfl

lemma sum_Ioc_nat_eq_int (F : ℤ → ℂ) {A B : ℕ} :
    (∑ n ∈ Finset.Ioc A B, F (n : ℤ)) =
      ∑ n ∈ Finset.Ioc (A : ℤ) (B : ℤ), F n := by
  have h1 : Finset.Ioc A B = Finset.Icc (A + 1) B := by
    ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]
  rw [h1, sum_Icc_nat_eq_int]
  have h2 : Finset.Icc ((A + 1 : ℕ) : ℤ) (B : ℤ) = Finset.Ioc (A : ℤ) (B : ℤ) := by
    ext m; simp [Finset.mem_Icc, Finset.mem_Ioc]
  rw [h2]

lemma inner_reindex (F : ℤ → ℂ) {N u : ℝ} :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊, F (n : ℤ)) =
      ∑ n ∈ Finset.Icc (((⌊N⌋₊ + 1 : ℕ) : ℤ)) ((⌊u⌋₊ : ℕ) : ℤ), F n := by
  have h1 : Finset.Ioc ⌊N⌋₊ ⌊u⌋₊ = Finset.Icc (⌊N⌋₊ + 1) ⌊u⌋₊ := by
    ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]
  rw [h1]
  exact sum_Icc_nat_eq_int F

lemma inner_conj_norm (β T : ℝ) {N u : ℝ} :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖ =
      ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) + T * Real.log (n : ℝ))‖ := by
  have hconj : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))) =
      starRingEnd ℂ (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) + T * Real.log (n : ℝ))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← PortedVanDerCorput.eK_neg]
    have hphase : β * (n : ℝ) - T * Real.log (n : ℝ) =
        -((1 - β) * (n : ℝ) + T * Real.log (n : ℝ)) + ((n : ℤ) : ℝ) := by
      push_cast; ring
    rw [hphase]
    exact PortedVanDerCorput.eK_add_intCast _ (n : ℤ)
  rw [hconj, Complex.norm_conj]

lemma inner_sd_le (β T : ℝ) {N u : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 64 * Real.sqrt T + 32 * N / Real.sqrt T := by
  have hre : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))) =
      ∑ n ∈ Finset.Icc (((⌊N⌋₊ + 1 : ℕ) : ℤ)) ((⌊u⌋₊ : ℕ) : ℤ),
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ)) := by
    have h := inner_reindex (fun m : ℤ =>
      PortedVanDerCorput.eK (β * (m : ℝ) - T * Real.log (m : ℝ))) (N := N) (u := u)
    simpa using h
  rw [hre]
  apply log_phase_sd β T hT hN
  · push_cast; linarith [Nat.lt_floor_add_one N]
  · have hle : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
    push_cast; linarith

lemma inner_sd_abs (β T : ℝ) {N u : ℝ} (hT : T ≠ 0) (hN : 1 ≤ N)
    (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 64 * Real.sqrt |T| + 32 * N / Real.sqrt |T| := by
  by_cases hpos : 0 < T
  · have habs : |T| = T := abs_of_pos hpos
    rw [habs]
    exact inner_sd_le β T hpos hN hNu huN
  · have hneg : T < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hT
    have habs : |T| = -T := abs_of_neg hneg
    have hTp : 0 < -T := by linarith
    rw [habs]
    rw [inner_conj_norm β T]
    have hphase : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) + T * Real.log (n : ℝ)) =
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) - (-T) * Real.log (n : ℝ)) := by
      intro n _; congr 1; ring
    rw [Finset.sum_congr rfl hphase]
    exact inner_sd_le (1 - β) (-T) hTp hN hNu huN

lemma inner_kl_pos (β T : ℝ) {N u : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 2 * T / N ≤ min β (1 - β))
    (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 4 / min β (1 - β) := by
  have hre : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))) =
      ∑ n ∈ Finset.Icc (((⌊N⌋₊ + 1 : ℕ) : ℤ)) ((⌊u⌋₊ : ℕ) : ℤ),
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ)) := by
    have h := inner_reindex (fun m : ℤ =>
      PortedVanDerCorput.eK (β * (m : ℝ) - T * Real.log (m : ℝ))) (N := N) (u := u)
    simpa using h
  rw [hre]
  apply log_phase_kl β T hT hN hβ0 hβ1 hd
  · push_cast; linarith [Nat.lt_floor_add_one N]
  · have hle : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
    push_cast; linarith

lemma inner_kl_abs (β T : ℝ) {N u : ℝ} (hT : T ≠ 0) (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 2 * |T| / N ≤ min β (1 - β))
    (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (β * (n : ℝ) - T * Real.log (n : ℝ))‖
      ≤ 4 / min β (1 - β) := by
  by_cases hpos : 0 < T
  · have habs : |T| = T := abs_of_pos hpos
    rw [habs] at hd
    exact inner_kl_pos β T hpos hN hβ0 hβ1 hd hNu huN
  · have hneg : T < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hT
    have habs : |T| = -T := abs_of_neg hneg
    have hTp : 0 < -T := by linarith
    rw [habs] at hd
    have hβ'0 : 0 < 1 - β := by linarith
    have hβ'1 : 1 - β < 1 := by linarith
    have hmin : min (1 - β) (1 - (1 - β)) = min β (1 - β) := by
      have h1 : 1 - (1 - β) = β := by ring
      rw [h1, min_comm]
    have hd' : 2 * (-T) / N ≤ min (1 - β) (1 - (1 - β)) := by
      rw [hmin]; exact hd
    rw [inner_conj_norm β T]
    have hphase : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) + T * Real.log (n : ℝ)) =
        PortedVanDerCorput.eK ((1 - β) * (n : ℝ) - (-T) * Real.log (n : ℝ)) := by
      intro n _; congr 1; ring
    rw [Finset.sum_congr rfl hphase]
    have hb := inner_kl_pos (1 - β) (-T) hTp hN hβ'0 hβ'1 hd' hNu huN
    rwa [hmin] at hb

lemma inner_sum_eq (q : ℕ) [NeZero q] (t : ℝ) {N u : ℝ} (hN : 1 ≤ N) (c : ℕ) :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        ZMod.stdAddChar ((n : ZMod q) * (c : ZMod q)) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      = ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
          (t / (2 * Real.pi)) * Real.log (n : ℝ)) := by
  apply Finset.sum_congr rfl
  intro n hn
  have hmem := Finset.mem_Ioc.mp hn
  have hA1 : 1 ≤ ⌊N⌋₊ := (Nat.le_floor_iff (show (0 : ℝ) ≤ N by linarith)).mpr (by exact_mod_cast hN)
  have hnpos : 0 < n := by omega
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnc : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  rw [hnc, ← Progression219.eK_log_eq_cpow (x := (n : ℝ)) hnreal t]
  have hstd : ZMod.stdAddChar ((n : ZMod q) * (c : ZMod q)) =
      PortedVanDerCorput.eK ((n : ℝ) * ((c : ℝ) / (q : ℝ))) := by
    have h := stdAddChar_mul_eq_eK (q := q) (n := (n : ℤ)) c
    rw [Int.cast_natCast] at h
    have hncast : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
    rwa [hncast] at h
  rw [hstd, ← PortedVanDerCorput.eK_add]
  congr 1
  ring

lemma min_div_eq (q c : ℕ) (hc : c < q) (hq0 : 0 < q) :
    min ((c : ℝ) / (q : ℝ)) (1 - (c : ℝ) / (q : ℝ)) =
      (Nat.min c (q - c) : ℕ) / (q : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by positivity
  have h1 : 1 - (c : ℝ) / (q : ℝ) = ((q - c : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hc.le, sub_div, div_self hq]
  rw [h1, min_div_div_right (by positivity : (0 : ℝ) ≤ (q : ℝ))
    (c : ℝ) ((q - c : ℕ) : ℝ)]
  congr 1
  norm_cast

lemma sum_units_inv_min_le (q : ℕ) (hq : 2 ≤ q) :
    ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q),
      (1 : ℝ) / (Nat.min c (q - c) : ℝ) ≤ 4 * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : 1 < q := by omega
  -- split into range (q-1)+1
  have hfilter_le : ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q),
      (1 : ℝ) / (Nat.min c (q - c) : ℝ) ≤
      ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q),
        ((1 : ℝ) / c + 1 / ((q : ℝ) - c)) := by
    apply Finset.sum_le_sum
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    have hcq : c < q := hc.1
    have hcastq : ((q - c : ℕ) : ℝ) = (q : ℝ) - (c : ℝ) := by
      rw [Nat.cast_sub hcq.le]
    rcases le_total c (q - c) with hle | hle
    · have hmin : Nat.min c (q - c) = c := Nat.min_eq_left hle
      rw [hmin]
      have hpos : (0 : ℝ) ≤ 1 / ((q : ℝ) - (c : ℝ)) := by
        apply div_nonneg (by norm_num)
        rw [← hcastq]
        exact_mod_cast Nat.zero_le (q - c)
      linarith
    · have hmin : Nat.min c (q - c) = q - c := Nat.min_eq_right hle
      rw [hmin, hcastq]
      have hpos : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
      linarith
  have hsubset_le : ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q),
        ((1 : ℝ) / c + 1 / ((q : ℝ) - c)) ≤
      ∑ c ∈ Finset.range q, (1 / (c : ℝ) + 1 / ((q : ℝ) - c)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro c hc hnot
      have hcq : c < q := Finset.mem_range.mp hc
      have hcpos : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hqmc : (0 : ℝ) ≤ (q : ℝ) - c := by
        have : (c : ℝ) < (q : ℝ) := by exact_mod_cast hcq
        linarith
      have h1 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 1 / ((q : ℝ) - c) := by positivity
      linarith
  -- evaluate range q sum
  have hrange_eq : ∑ c ∈ Finset.range q, (1 / (c : ℝ) + 1 / ((q : ℝ) - c)) ≤
      2 * (1 + Real.log q) + 1 / (q : ℝ) := by
    have hqeq : q = (q - 1) + 1 := by omega
    have hrange : Finset.range q = Finset.range ((q - 1) + 1) := by
      conv_lhs => rw [hqeq]
    have hrange_split : ∑ c ∈ Finset.range q, (1 / (c : ℝ) + 1 / ((q : ℝ) - c)) =
        1 / (q : ℝ) + ∑ k ∈ Finset.range (q - 1),
          (1 / ((k : ℝ) + 1) + 1 / ((q : ℝ) - ((k : ℝ) + 1))) := by
      let f : ℕ → ℝ := fun c => 1 / (c : ℝ) + 1 / ((q : ℝ) - (c : ℝ))
      have hstep : ∑ c ∈ Finset.range q, f c =
          f 0 + ∑ k ∈ Finset.range (q - 1), f (k + 1) := by
        rw [hrange, Finset.sum_range_succ']
        exact add_comm _ _
      have hterm0 : f 0 = 1 / (q : ℝ) := by
        dsimp [f]; norm_num
      have hsucc : ∀ k : ℕ, f (k + 1) =
          1 / ((k : ℝ) + 1) + 1 / ((q : ℝ) - ((k : ℝ) + 1)) := by
        intro k; dsimp [f]; push_cast; ring
      calc ∑ c ∈ Finset.range q, (1 / (c : ℝ) + 1 / ((q : ℝ) - c))
          = ∑ c ∈ Finset.range q, f c := rfl
        _ = f 0 + ∑ k ∈ Finset.range (q - 1), f (k + 1) := hstep
        _ = 1 / (q : ℝ) + ∑ k ∈ Finset.range (q - 1),
              (1 / ((k : ℝ) + 1) + 1 / ((q : ℝ) - ((k : ℝ) + 1))) := by
            rw [hterm0]
            congr 1
            exact Finset.sum_congr rfl (fun k _ => hsucc k)
    rw [hrange_split]
    have hpv := LeanLab.PNTPort.BV.sum_harmonic_le (q := q) hq1
    have hsum_le : ∑ k ∈ Finset.range (q - 1),
        (1 / ((k : ℝ) + 1) + 1 / ((q : ℝ) - ((k : ℝ) + 1))) ≤ 2 * (1 + Real.log q) := by
      have hmult := mul_le_mul_of_nonneg_left hpv
        (by positivity : (0 : ℝ) ≤ 2 / (q : ℝ))
      have heqL : (2 / (q : ℝ)) *
          ∑ k ∈ Finset.range (q - 1),
            ((q : ℝ) / (k + 1) + q / (q - (k + 1))) / 2 =
          ∑ k ∈ Finset.range (q - 1),
            (1 / ((k : ℝ) + 1) + 1 / ((q : ℝ) - ((k : ℝ) + 1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0
        have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (q : ℝ) - ((k : ℕ) : ℝ) - 1 ≠ 0 := by
          have hklt : k < q - 1 := Finset.mem_range.mp hk
          have hkq : (k : ℝ) + 1 < (q : ℝ) := by
            have : k + 1 < q := by omega
            exact_mod_cast this
          linarith
        field_simp
      have heqR : (2 / (q : ℝ)) * ((q : ℝ) * (1 + Real.log q)) = 2 * (1 + Real.log q) := by
        field_simp
      linarith [hmult, heqL, heqR]
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq0]; exact_mod_cast (by omega : 1 ≤ q)
    linarith
  have hfinal : 2 * (1 + Real.log q) + 1 / (q : ℝ) ≤ 4 * (1 + Real.log q) := by
    have hlog_pos : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq0]; exact_mod_cast (by omega : 1 ≤ q)
    linarith
  exact hfilter_le.trans (hsubset_le.trans (hrange_eq.trans hfinal))

lemma card_min_lt_le (q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (((Finset.range q).filter (fun c => ((Nat.min c (q - c) : ℕ) : ℝ) < L)).card : ℝ) ≤
      2 * (L + 1) := by
  set S : Finset ℕ := (Finset.range q).filter (fun c => ((Nat.min c (q - c) : ℕ) : ℝ) < L) with hS
  set p : ℕ → Prop := fun c => 2 * c ≤ q with hp
  have hcardS : S.card = (S.filter p).card + (S.filter (fun c => ¬ p c)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S p)]
    congr 1
    exact (Finset.filter_union_filter_not_eq p S).symm
  have hS1 : (S.filter p).card ≤ ⌊L⌋₊ + 1 := by
    have hsub : S.filter p ⊆ Finset.range (⌊L⌋₊ + 1) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [hS, Finset.mem_filter, Finset.mem_range] at hc
      rw [Finset.mem_range]
      have hcq : c < q := hc.1.1
      have hp' : 2 * c ≤ q := hc.2
      have hmin : Nat.min c (q - c) = c := Nat.min_eq_left (by omega)
      have hcL : (c : ℝ) < L := by
        have := hc.1.2
        rw [hmin] at this
        exact this
      have hle : c ≤ ⌊L⌋₊ := Nat.le_floor (le_of_lt hcL)
      omega
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  have hS2 : (S.filter (fun c => ¬ p c)).card ≤ ⌊L⌋₊ + 1 := by
    have hmap : Set.MapsTo (fun c => q - c)
        ((S.filter (fun c => ¬ p c) : Finset ℕ) : Set ℕ)
        ((Finset.range (⌊L⌋₊ + 1) : Finset ℕ) : Set ℕ) := by
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, hS, Finset.mem_range] at hc ⊢
      have hcq : c < q := hc.1.1
      have hnp : ¬ 2 * c ≤ q := hc.2
      have hmin : Nat.min c (q - c) = q - c := Nat.min_eq_right (by omega)
      have hcL : ((q - c : ℕ) : ℝ) < L := by
        have := hc.1.2
        rw [hmin] at this
        exact this
      have hle' : q - c ≤ ⌊L⌋₊ := Nat.le_floor (le_of_lt hcL)
      omega
    have hinj : Set.InjOn (fun c => q - c)
        ((S.filter (fun c => ¬ p c) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, hS, Finset.mem_range] at ha hb
      have haq : a < q := ha.1.1
      have hbq : b < q := hb.1.1
      dsimp at hab
      omega
    have hc := Finset.card_le_card_of_injOn (fun c => q - c) hmap hinj
    rwa [Finset.card_range] at hc
  have hfloor_lt : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ L + 1 := by
    have h := Nat.floor_le hL
    push_cast; linarith
  have hcardR : ((S.card : ℕ) : ℝ) ≤ 2 * ((⌊L⌋₊ + 1 : ℕ) : ℝ) := by
    have hcardNat : S.card ≤ 2 * (⌊L⌋₊ + 1) := by
      rw [hcardS]; omega
    exact_mod_cast hcardNat
  have hfinal : 2 * ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (L + 1) := by linarith
  exact hcardR.trans hfinal


set_option maxHeartbeats 2000000 in
lemma primitive_sum_bound {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (t : ℝ) {N u : ℝ} (hN : 1 ≤ N) (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 100000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq0ne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  have hχinv_prim : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  set τ : ℂ := gaussSum χ⁻¹ ψ with hτ
  have hτ2 : ‖τ‖ ^ 2 = (q : ℝ) := by
    simpa [hτ, hψ] using
      (LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive (χ := χ⁻¹) hχinv_prim)
  have hτnorm : ‖τ‖ = Real.sqrt (q : ℝ) := by
    rw [← hτ2, Real.sqrt_sq (norm_nonneg τ)]
  have hτne : τ ≠ 0 := by
    intro h
    have hpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
    have hzero : ‖τ‖ = 0 := by rw [h]; simp
    rw [hτnorm] at hzero
    linarith
  set I : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊u⌋₊ with hI
  by_cases ht0 : t = 0
  · subst ht0
    have hsum_eq : (∑ n ∈ I, χ (n : ZMod q) * (n : ℂ) ^ (-((0 : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ I, χ (n : ZMod q) := by
      apply Finset.sum_congr rfl
      intro n _
      norm_num
    rw [hsum_eq]
    have hAB : ⌊N⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hNu
    have hconv : (∑ n ∈ I, χ (n : ZMod q)) =
        ∑ m ∈ Finset.Ioc ((⌊N⌋₊ : ℕ) : ℤ) ((⌊u⌋₊ : ℕ) : ℤ), χ (m : ZMod q) := by
      have h := sum_Ioc_nat_eq_int (fun m : ℤ => χ (m : ZMod q)) (A := ⌊N⌋₊) (B := ⌊u⌋₊)
      simpa [I, Int.cast_natCast] using h
    rw [hconv]
    have hadd : ((⌊N⌋₊ : ℕ) : ℤ) + (((⌊u⌋₊ - ⌊N⌋₊ : ℕ) : ℤ)) = ((⌊u⌋₊ : ℕ) : ℤ) := by
      push_cast; omega
    have hpv := LeanLab.PNTPort.BV.polya_vinogradov (q := q) (by omega : 1 < q) hχ
      ((⌊N⌋₊ : ℕ) : ℤ) (⌊u⌋₊ - ⌊N⌋₊)
    have hpv' : ‖∑ m ∈ Finset.Ioc ((⌊N⌋₊ : ℕ) : ℤ) ((⌊u⌋₊ : ℕ) : ℤ), χ (m : ZMod q)‖ ≤
        Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      simpa [hadd] using hpv
    have hlogq : 1 + Real.log (q : ℝ) ≤
        2 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hlogqpos : (0 : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by linarith)
      have hlog2q : Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) = Real.log q + Real.log 2 := by
        rw [show (q : ℝ) * (|(0 : ℝ)| + 2) = (q : ℝ) * 2 by norm_num,
          Real.log_mul hq0ne (by norm_num)]
      rw [hlog2q]
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      norm_num; linarith
    calc ‖∑ m ∈ Finset.Ioc ((⌊N⌋₊ : ℕ) : ℤ) ((⌊u⌋₊ : ℕ) : ℤ), χ (m : ZMod q)‖
        ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := hpv'
      _ ≤ Real.sqrt (q : ℝ) * (100000 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          linarith
      _ ≤ 100000 * Real.sqrt (q : ℝ) * Real.sqrt (|(0 : ℝ)| + 1) *
            Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) := by
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (|(0 : ℝ)| + 1) := by
            apply Real.one_le_sqrt.mpr; norm_num
          have hstep : Real.sqrt (q : ℝ) * (100000 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2))) =
              (100000 * Real.sqrt (q : ℝ)) * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) := by ring
          have hstep2 : 100000 * Real.sqrt (q : ℝ) * Real.sqrt (|(0 : ℝ)| + 1) *
                Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) =
              (100000 * Real.sqrt (q : ℝ)) *
                (Real.sqrt (|(0 : ℝ)| + 1) * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2))) := by ring
          rw [hstep, hstep2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc Real.log ((q : ℝ) * (|(0 : ℝ)| + 2))
              = 1 * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) := by ring
            _ ≤ Real.sqrt (|(0 : ℝ)| + 1) * Real.log ((q : ℝ) * (|(0 : ℝ)| + 2)) :=
                mul_le_mul_of_nonneg_right hsqrt1 hlog_nonneg
  · have htne : t ≠ 0 := ht0
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    let T3 : ℝ := t / (2 * Real.pi)
    have hT3ne : T3 ≠ 0 := by
      intro h
      have h' := congrArg (fun x : ℝ => x * (2 * Real.pi)) h
      dsimp [T3] at h'
      field_simp at h'
      exact htne (by simpa using h')
    have hTabs_pos : 0 < |T3| := abs_pos.mpr hT3ne
    have hTabs_eq : |T3| = |t| / (2 * Real.pi) := by
      dsimp [T3]
      rw [abs_div, abs_of_pos hpi2]
    -- Gauss expansion
    have hexp : ∀ n : ℕ, χ (n : ZMod q) =
        τ⁻¹ * ∑ x : ZMod q, χ⁻¹ x * ψ ((n : ZMod q) * x) := by
      intro n
      have hg := gaussSum_mulShift_of_isPrimitive ψ hχinv_prim (n : ZMod q)
      have hg' : gaussSum χ⁻¹ (ψ.mulShift (n : ZMod q)) = χ (n : ZMod q) * τ := by
        rw [hg, hτ, inv_inv]
      have hL : gaussSum χ⁻¹ (ψ.mulShift (n : ZMod q)) =
          ∑ x : ZMod q, χ⁻¹ x * ψ ((n : ZMod q) * x) := by
        unfold gaussSum
        apply Finset.sum_congr rfl
        intro x _
        rw [AddChar.mulShift_apply, mul_comm (n : ZMod q) x]
      have hsum : (∑ x : ZMod q, χ⁻¹ x * ψ ((n : ZMod q) * x)) = χ (n : ZMod q) * τ := by
        rw [← hL, hg']
      rw [hsum, mul_comm (χ (n : ZMod q)) τ, ← mul_assoc, inv_mul_cancel₀ hτne, one_mul]
    have hmain : (∑ n ∈ I, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
        = τ⁻¹ * ∑ x : ZMod q, χ⁻¹ x *
            ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      calc
        ∑ n ∈ I, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
          = ∑ n ∈ I, (τ⁻¹ * ∑ x : ZMod q, χ⁻¹ x * ψ ((n : ZMod q) * x)) *
              (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
              apply Finset.sum_congr rfl; intro n _; rw [hexp n]
        _ = τ⁻¹ * ∑ n ∈ I, (∑ x : ZMod q, χ⁻¹ x * ψ ((n : ZMod q) * x)) *
              (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
        _ = τ⁻¹ * ∑ x : ZMod q, χ⁻¹ x *
              ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
              congr 1
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro n _
              ring
    set U : Finset ℕ := (Finset.range q).filter (fun c => Nat.Coprime c q) with hU
    have hsum_units : (∑ x : ZMod q, χ⁻¹ x *
          ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
        = ∑ c ∈ U, χ⁻¹ (c : ZMod q) *
          ∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ)) := by
      rw [LeanLab.PNTPort.LargeSieve.sum_zmod_eq_sum_range]
      have hzero : ∑ c ∈ (Finset.range q).filter (fun c => ¬ Nat.Coprime c q),
          χ⁻¹ (c : ZMod q) *
            ∑ n ∈ I, ψ ((n : ZMod q) * (c : ZMod q)) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.mem_filter] at hc
        have hnu : ¬ IsUnit (c : ZMod q) := fun hu => hc.2 ((ZMod.isUnit_iff_coprime c q).1 hu)
        rw [MulChar.map_nonunit _ hnu, zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q)
        (fun c => Nat.Coprime c q), hzero, add_zero]
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      exact inner_sum_eq q t hN c
    have hinner_norm : ‖∑ x : ZMod q, χ⁻¹ x *
          ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ ∑ c ∈ U, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ := by
      rw [hsum_units]
      calc ‖∑ c ∈ U, χ⁻¹ (c : ZMod q) *
            ∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
              T3 * Real.log (n : ℝ))‖
          ≤ ∑ c ∈ U, ‖χ⁻¹ (c : ZMod q) *
              ∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
                T3 * Real.log (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ c ∈ U, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
              T3 * Real.log (n : ℝ))‖ := by
            apply Finset.sum_le_sum
            intro c _
            rw [norm_mul]
            have h1 := DirichletCharacter.norm_le_one (χ⁻¹) (c : ZMod q)
            calc ‖χ⁻¹ (c : ZMod q)‖ * ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖
                ≤ 1 * ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ = ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖ := one_mul _
    -- split U into good and bad
    let good : Finset ℕ := U.filter (fun c =>
      2 * |T3| / N ≤ ((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ))
    let bad : Finset ℕ := U.filter (fun c =>
      ¬ 2 * |T3| / N ≤ ((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ))
    have hU_split : ∑ c ∈ U, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖
        = ∑ c ∈ good, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ +
          ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ := by
      dsimp [good, bad]
      exact (Finset.sum_filter_add_sum_filter_not U
        (fun c => 2 * |T3| / N ≤ ((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ)) _).symm
    have hgood_le : ∑ c ∈ good, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ ≤ 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hstep : ∀ c ∈ good,
          ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ ≤ 4 * (q : ℝ) / ((Nat.min c (q - c) : ℕ) : ℝ) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        have hcU := hc.1
        rw [hU, Finset.mem_filter, Finset.mem_range] at hcU
        have hcq := hcU.1
        have hcne : c ≠ 0 := by
          intro h0; subst h0; rw [Nat.coprime_zero_left] at hcU; omega
        have hcpos : 0 < c := Nat.pos_of_ne_zero hcne
        have hβ0 : 0 < (c : ℝ) / (q : ℝ) := by positivity
        have hβ1 : (c : ℝ) / (q : ℝ) < 1 := by
          rw [div_lt_one hqpos]; exact_mod_cast hcq
        have hmin_eq := min_div_eq q c hcq (by omega : 0 < q)
        have hcond : 2 * |T3| / N ≤ min ((c : ℝ) / (q : ℝ)) (1 - (c : ℝ) / (q : ℝ)) := by
          rw [hmin_eq]; exact hc.2
        have hb := inner_kl_abs ((c : ℝ) / (q : ℝ)) T3 hT3ne hN hβ0 hβ1 hcond hNu huN
        rw [hmin_eq] at hb
        have hminpos : (0 : ℝ) < ((Nat.min c (q - c) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_min.mpr ⟨hcpos, by omega⟩ : 0 < Nat.min c (q - c))
        have heq : 4 / (((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ)) =
            4 * (q : ℝ) / ((Nat.min c (q - c) : ℕ) : ℝ) := by
          field_simp
        rwa [heq] at hb
      calc ∑ c ∈ good, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖ ≤ ∑ c ∈ good, 4 * (q : ℝ) / ((Nat.min c (q - c) : ℕ) : ℝ) :=
            Finset.sum_le_sum hstep
        _ ≤ ∑ c ∈ U, 4 * (q : ℝ) / ((Nat.min c (q - c) : ℕ) : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro c hc hnot
            positivity
        _ = 4 * (q : ℝ) *
              ∑ c ∈ U, (1 : ℝ) / ((Nat.min c (q - c) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _
            ring
        _ ≤ 4 * (q : ℝ) * (4 * (1 + Real.log (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_units_inv_min_le q hq) (by positivity)
        _ = 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
    have hbad_le : ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
            T3 * Real.log (n : ℝ))‖ ≤ 640 * (q : ℝ) * Real.sqrt |T3| := by
      by_cases hNle : N ≤ |T3|
      · have heach : ∀ c ∈ bad,
            ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
              T3 * Real.log (n : ℝ))‖ ≤ 96 * Real.sqrt |T3| := by
          intro c hc
          have hcU : c ∈ U := (Finset.mem_filter.mp hc).1
          rw [hU, Finset.mem_filter, Finset.mem_range] at hcU
          have hcq := hcU.1
          have hβ1 : (c : ℝ) / (q : ℝ) < 1 := by
            rw [div_lt_one hqpos]; exact_mod_cast hcq
          have hb := inner_sd_abs ((c : ℝ) / (q : ℝ)) T3 hT3ne hN hNu huN
          have hs : 0 < Real.sqrt |T3| := Real.sqrt_pos.mpr hTabs_pos
          have hNs : N / Real.sqrt |T3| ≤ Real.sqrt |T3| := by
            rw [div_le_iff₀ hs]; nlinarith [Real.sq_sqrt hTabs_pos.le]
          have hNs' : 32 * N / Real.sqrt |T3| ≤ 32 * Real.sqrt |T3| := by
            have h1 : 32 * N / Real.sqrt |T3| = 32 * (N / Real.sqrt |T3|) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hNs (by norm_num)
          linarith [hb, hNs']
        have hsum_le := Finset.sum_le_sum heach
        have hcard : (bad.card : ℝ) ≤ (q : ℝ) := by
          have h1 : bad.card ≤ q := by
            have hsub : bad ⊆ Finset.range q := by
              intro c hc; rw [Finset.mem_filter, hU] at hc
              exact (Finset.mem_filter.mp hc.1).1
            exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
          exact_mod_cast h1
        have hsumconst : ∑ c ∈ bad, (96 * Real.sqrt |T3|) =
            (bad.card : ℝ) * (96 * Real.sqrt |T3|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        calc ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
              T3 * Real.log (n : ℝ))‖
            ≤ ∑ c ∈ bad, 96 * Real.sqrt |T3| := hsum_le
          _ = (bad.card : ℝ) * (96 * Real.sqrt |T3|) := hsumconst
          _ ≤ (q : ℝ) * (96 * Real.sqrt |T3|) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ 640 * (q : ℝ) * Real.sqrt |T3| := by
              nlinarith [Real.sqrt_nonneg |T3|, hqpos]
      · have hNgt : |T3| < N := lt_of_not_ge hNle
        have hNpos : (0 : ℝ) < N := by linarith
        by_cases hbe : bad = ∅
        · rw [hbe]; simp; positivity
        · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hbe
          have hc' := hc
          rw [Finset.mem_filter] at hc'
          have hcU := hc'.1
          rw [hU, Finset.mem_filter, Finset.mem_range] at hcU
          have hcq := hcU.1
          have hcne : c ≠ 0 := by
            intro h0; subst h0; rw [Nat.coprime_zero_left] at hcU; omega
          have hcpos : 0 < c := Nat.pos_of_ne_zero hcne
          have hmin_ge1 : (1 : ℝ) ≤ ((Nat.min c (q - c) : ℕ) : ℝ) := by
            have h3 : 1 ≤ Nat.min c (q - c) := Nat.le_min.mpr ⟨by omega, by omega⟩
            exact_mod_cast h3
          have hnot' : ((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ) < 2 * |T3| / N :=
            lt_of_not_ge hc'.2
          have h1 : ((Nat.min c (q - c) : ℕ) : ℝ) < (2 * |T3| / N) * (q : ℝ) :=
            (div_lt_iff₀ hqpos).mp hnot'
          have h2 : (1 : ℝ) < (2 * |T3| / N) * (q : ℝ) := lt_of_le_of_lt hmin_ge1 h1
          have h3 : (2 * |T3| / N) * (q : ℝ) = 2 * |T3| * (q : ℝ) / N := by ring
          rw [h3] at h2
          have hNlt : N < 2 * |T3| * (q : ℝ) := by
            have := (lt_div_iff₀ hNpos).mp h2
            linarith
          have heach_bad : ∀ c ∈ bad,
              ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
                T3 * Real.log (n : ℝ))‖ ≤
              64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3| := by
            intro c hc
            have hcU : c ∈ U := (Finset.mem_filter.mp hc).1
            rw [hU, Finset.mem_filter, Finset.mem_range] at hcU
            have hcq := hcU.1
            have hβ1 : (c : ℝ) / (q : ℝ) < 1 := by
              rw [div_lt_one hqpos]; exact_mod_cast hcq
            exact inner_sd_abs ((c : ℝ) / (q : ℝ)) T3 hT3ne hN hNu huN
          have hsum_bad : ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) -
                T3 * Real.log (n : ℝ))‖ ≤
              (bad.card : ℝ) * (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) := by
            calc ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖ ≤ ∑ _c ∈ bad,
                  (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) :=
                  Finset.sum_le_sum heach_bad
              _ = (bad.card : ℝ) * (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_bad : (bad.card : ℝ) ≤ 4 * |T3| * (q : ℝ) / N + 2 := by
            let L0 : ℝ := 2 * |T3| * (q : ℝ) / N
            have hL0 : 0 ≤ L0 := by dsimp [L0]; positivity
            have hsub : bad ⊆ (Finset.range q).filter
                (fun c => ((Nat.min c (q - c) : ℕ) : ℝ) < L0) := by
              intro c hc
              rw [Finset.mem_filter] at hc
              have hcU := hc.1
              rw [hU, Finset.mem_filter, Finset.mem_range] at hcU
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨hcU.1, ?_⟩
              have hnot' : ((Nat.min c (q - c) : ℕ) : ℝ) / (q : ℝ) < 2 * |T3| / N :=
                lt_of_not_ge hc.2
              have h1 := (div_lt_iff₀ hqpos).mp hnot'
              dsimp [L0]
              have : (2 * |T3| / N) * (q : ℝ) = 2 * |T3| * (q : ℝ) / N := by ring
              linarith
            have hcard_le := card_min_lt_le q hL0
            calc (bad.card : ℝ)
                ≤ (((Finset.range q).filter
                    (fun c => ((Nat.min c (q - c) : ℕ) : ℝ) < L0)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ ≤ 2 * (L0 + 1) := hcard_le
              _ = 4 * |T3| * (q : ℝ) / N + 2 := by dsimp [L0]; field_simp; ring
          have hE : (4 * |T3| * (q : ℝ) / N + 2) *
                (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) ≤
              640 * (q : ℝ) * Real.sqrt |T3| := by
            set s : ℝ := Real.sqrt |T3| with hsdef
            have hs2 : s ^ 2 = |T3| := by rw [hsdef, Real.sq_sqrt hTabs_pos.le]
            have hspos : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hTabs_pos
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
            have hTnn : (0 : ℝ) ≤ |T3| := hTabs_pos.le
            have hmul : (4 * |T3| * (q : ℝ) / N + 2) * (64 * s + 32 * N / s) * (N * s) ≤
                640 * (q : ℝ) * s * (N * s) := by
              have hNne : N ≠ 0 := ne_of_gt hNpos
              have hsne : s ≠ 0 := ne_of_gt hspos
              have hleft : (4 * |T3| * (q : ℝ) / N + 2) * (64 * s + 32 * N / s) * (N * s) =
                  256 * |T3| * (q : ℝ) * s ^ 2 + 128 * |T3| * (q : ℝ) * N +
                    128 * N * s ^ 2 + 64 * N ^ 2 := by
                field_simp; ring
              have hright : 640 * (q : ℝ) * s * (N * s) = 640 * (q : ℝ) * N * s ^ 2 := by ring
              rw [hleft, hright, hs2]
              have c1 : 256 * |T3| * (q : ℝ) * |T3| ≤ 256 * |T3| * (q : ℝ) * N := by
                nlinarith [hqpos, hTnn, hNgt.le]
              have c2 : 128 * N * |T3| ≤ 64 * (q : ℝ) * N * |T3| := by
                have h1 : (128 : ℝ) * N * |T3| = 64 * (2 * (N * |T3|)) := by ring
                have h2 : 64 * (q : ℝ) * N * |T3| = 64 * ((q : ℝ) * (N * |T3|)) := by ring
                rw [h1, h2]
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_right hq2 (mul_nonneg hNpos.le hTnn)
              have c3 : 64 * N ^ 2 ≤ 128 * (q : ℝ) * N * |T3| := by
                have hNlt' : N ≤ 2 * |T3| * (q : ℝ) := hNlt.le
                have := mul_le_mul_of_nonneg_left hNlt' (by positivity : (0:ℝ) ≤ 32 * N)
                nlinarith [hNpos, hTnn, hqpos]
              nlinarith [c1, c2, c3, hqpos, hNpos, hTnn]
            have hcancel := le_of_mul_le_mul_right hmul (mul_pos hNpos hspos)
            -- hcancel is original without denominators? Need convert s to sqrt;
            rw [hsdef] at hcancel
            exact hcancel
          calc ∑ c ∈ bad, ‖∑ n ∈ I, PortedVanDerCorput.eK (((c : ℝ) / (q : ℝ)) * (n : ℝ) - T3 * Real.log (n : ℝ))‖ ≤ (bad.card : ℝ) *
                (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) := hsum_bad
            _ ≤ (4 * |T3| * (q : ℝ) / N + 2) *
                (64 * Real.sqrt |T3| + 32 * N / Real.sqrt |T3|) :=
                mul_le_mul_of_nonneg_right hcard_bad (by positivity)
            _ ≤ 640 * (q : ℝ) * Real.sqrt |T3| := hE
    have hinner_le : ‖∑ x : ZMod q, χ⁻¹ x *
          ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ 100000 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
      have h1 : ‖∑ x : ZMod q, χ⁻¹ x *
          ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
          ≤ 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) + 640 * (q : ℝ) * Real.sqrt |T3| := by
        rw [hU_split] at hinner_norm
        linarith [hinner_norm, hgood_le, hbad_le]
      have hlog_ge : (1 : ℝ) ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have harg : (4 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
        have hl4 : (1 : ℝ) ≤ Real.log 4 := by
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            ring
          have h := Real.log_two_gt_d9
          rw [hlog4]; linarith
        exact hl4.trans (Real.log_le_log (by norm_num) harg)
      have hsqrtT_le : Real.sqrt |T3| ≤ Real.sqrt (|t| + 1) := by
        apply Real.sqrt_le_sqrt
        rw [hTabs_eq]
        have h1 : |t| / (2 * Real.pi) ≤ |t| := by
          rw [div_le_iff₀ hpi2]
          nlinarith [Real.pi_gt_three, abs_nonneg t]
        linarith [abs_nonneg t]
      have hlog_q_bound : 1 + Real.log (q : ℝ) ≤ 2 * Real.log ((q : ℝ) * (|t| + 2)) := by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have hlogmul : Real.log (q : ℝ) + Real.log 2 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
          have h : (q : ℝ) * 2 ≤ (q : ℝ) * (|t| + 2) := by
            nlinarith [abs_nonneg t, hqpos]
          have h1 := Real.log_le_log (by positivity) h
          rw [Real.log_mul hq0ne (by norm_num)] at h1
          exact h1
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogqpos : (0 : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_nonneg (by linarith)
        linarith
      have hfinal : 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) +
            640 * (q : ℝ) * Real.sqrt |T3| ≤
          100000 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
        have hA : 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
            32 * (q : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have := mul_le_mul_of_nonneg_left hlog_q_bound (by positivity : (0 : ℝ) ≤ 16 * (q : ℝ))
          linarith
        have hB : 640 * (q : ℝ) * Real.sqrt |T3| ≤
            640 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hsqrtT_le (by positivity : (0 : ℝ) ≤ 640 * (q : ℝ))
          have h2 : 640 * (q : ℝ) * Real.sqrt (|t| + 1) * 1 ≤
              640 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) :=
            mul_le_mul_of_nonneg_left hlog_ge
              (by positivity : (0 : ℝ) ≤ 640 * (q : ℝ) * Real.sqrt (|t| + 1))
          linarith
        have hC : 640 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) +
            32 * (q : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
            100000 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (|t| + 1) :=
            Real.one_le_sqrt.mpr (by linarith [abs_nonneg t])
          have hlog_nonneg : (0 : ℝ) ≤ Real.log ((q : ℝ) * (|t| + 2)) := by linarith
          have hq0' : (0 : ℝ) ≤ q := hqpos.le
          nlinarith [mul_nonneg hq0' hlog_nonneg, hsqrt1]
        linarith
      linarith [h1, hfinal]
    rw [hmain, norm_mul, norm_inv, hτnorm]
    calc (Real.sqrt (q : ℝ))⁻¹ * ‖∑ x : ZMod q, χ⁻¹ x *
          ∑ n ∈ I, ψ ((n : ZMod q) * x) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ (Real.sqrt (q : ℝ))⁻¹ *
            (100000 * (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2))) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = 100000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have hsqrtne : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
          field_simp [hsqrtne]
          rw [Real.sq_sqrt hqpos.le]

end LeanLab.BakerHarmanPintz1997.DecompJ883
