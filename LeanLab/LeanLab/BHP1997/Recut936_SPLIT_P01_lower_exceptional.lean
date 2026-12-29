/-
P0069 Baker, Harman and Pintz 1997, pages 43 to 44 and 50 to 52.
The target uses the lab's clipped lower weight and sums the center on the same
integer support as the coefficient. Logarithmic coordinates give the exact
finite window. The three analytic inputs concern disjoint frequency bands.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Decomp514a
import LeanLab.BHP1997.Gallagher605
import LeanLab.BHP1997.PrincipalWindowScale
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.Recut936
open Classical MeasureTheory Set Complex DecompC165b LowerShortC165
open LeanLab.Linnik.U1394Fejer (fej)
open scoped BigOperators
set_option maxHeartbeats 800000

/-- Page 3, display 1.9. The principal discrepancy on the integer support J,
using the lab normalization of pages 51 to 52. -/
noncomputable def centeredCoefficient (ω : ℝ → ℝ) (ε x : ℝ) (m : ℕ) : ℂ :=
  (lowerShortWeight ω ε x m : ℂ) - lowerV0 ω ε / Real.log (shortY ε x)

/-- Page 44, display 5.4. The finite logarithmic Fourier energy with the
exact closed-window Fejer weight. Frequencies are measured in cycles. -/
noncomputable def spectralDensity (ω : ℝ → ℝ) (ε x z t : ℝ) : ℝ :=
  ‖∑ m ∈ rightInterval ε x, centeredCoefficient ω ε x m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2 *
    fej (Real.log (1 + z) * t)

/-- LEAF: EASY. P0069 page 44, display 5.4, in the logarithmic coordinates
of the finite window. Uses Patrick X. Gallagher, A large sieve density estimate near
sigma equal to 1, Inventiones Mathematicae 11, 1970, pages 329 to 339, Lemma 1.
The finite overlap and Fejer identities are available in Gallagher605. -/
theorem leaf_log_window_transfer (S : Finset ℕ) (c : ℕ → ℂ) {Y z : ℝ}
    (hY : 0 < Y) (hz : 0 < z) (hS : ∀ m ∈ S, 0 < (m : ℝ)) :
    (∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ^ 2) ≤
        3 * Y * Real.log (1 + z) ^ 2 *
          ∫ t : ℝ, ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2 *
            fej (Real.log (1 + z) * t) := by
  let d := Real.log (1 + z)
  have hd : 0 < d := Real.log_pos (by linarith)
  let F := fun y : ℝ =>
    ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ^ 2
  let G := fun u : ℝ => ‖Gallagher605.frequencyWindow S c (fun m => Real.log m) d u‖ ^ 2
  have hG : Integrable G := Gallagher605.integrable_frequencyWindow_energy _ _ _ _
  have hFG (u : ℝ) : F (Real.exp u) = G u := by
    have hsum : (∑ m ∈ S.filter
          (fun m : ℕ => Real.exp u ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u + Real.exp u * z), c m) =
        Gallagher605.frequencyWindow S c (fun m => Real.log m) d u := by
      unfold Gallagher605.frequencyWindow
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Set.indicator_apply]
      have hz1 : 0 < 1 + z := by positivity
      have hprod : 0 < Real.exp u * (1 + z) := mul_pos (Real.exp_pos _) hz1
      have he : u ∈ Set.Icc (Real.log (m : ℝ) - d) (Real.log (m : ℝ)) ↔
          Real.exp u ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp u + Real.exp u * z := by
        rw [show Real.exp u + Real.exp u * z = Real.exp u * (1 + z) by ring,
          ← Real.log_le_log_iff (Real.exp_pos _) (hS m hm),
          ← Real.log_le_log_iff (hS m hm) hprod, Real.log_mul (Real.exp_pos _).ne' hz1.ne',
          Real.log_exp, Set.mem_Icc, sub_le_iff_le_add]
        exact and_comm
      simp only [he]
    exact congrArg (fun v : ℂ => ‖v‖ ^ 2) hsum
  let a := Real.log (Y / 2)
  let b := Real.log (3 * Y)
  have himage := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Set.Ioc a b) (f := Real.exp) (f' := Real.exp) measurableSet_Ioc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (Real.exp_strictMono.monotone.monotoneOn _) F
  rw [Real.image_exp_Ioc, Real.exp_log (by positivity : 0 < Y / 2),
    Real.exp_log (by positivity : 0 < 3 * Y)] at himage
  simp only [smul_eq_mul, hFG] at himage
  have hweighted : IntegrableOn (fun u => Real.exp u * G u) (Set.Ioc a b) := by
    refine Integrable.mono' (hG.const_mul (3 * Y)).integrableOn ?_ ?_
    · exact (Real.continuous_exp.aestronglyMeasurable.mul hG.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : Real.exp u ≤ 3 * Y :=
        (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log (by positivity))
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [G]; positivity)]
      exact mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
  have hGpos (u : ℝ) : 0 ≤ G u := sq_nonneg _
  have hcomp : (∫ u in Set.Ioc a b, Real.exp u * G u) ≤ 3 * Y * ∫ u : ℝ, G u := by
    calc
      _ ≤ ∫ u in Set.Ioc a b, (3 * Y) * G u := by
        apply setIntegral_mono_on hweighted ((hG.const_mul _).integrableOn) measurableSet_Ioc
        intro u hu
        have hle : Real.exp u ≤ 3 * Y :=
          (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log (by positivity))
        exact mul_le_mul_of_nonneg_right hle (hGpos u)
      _ = (3 * Y) * ∫ u in Set.Ioc a b, G u := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hG (Filter.Eventually.of_forall hGpos)) (by positivity)
  have henergy := congrArg Complex.re
    (Gallagher605.frequency_window_energy S c (fun m => Real.log m) hd)
  have hspectrum := congrArg Complex.re
    (Gallagher605.fejer_exponential_energy S c (fun m => Real.log m) hd)
  let N : ℂ := ∑ i ∈ S, ∑ j ∈ S, c i * (starRingEnd ℂ) (c j) *
    (LeanLab.Linnik.U1394Fejer.tri ((Real.log i - Real.log j) / d) : ℂ)
  change ((∫ u, G u : ℝ) : ℂ).re = ((d : ℂ) * N).re at henergy
  change ((∫ t : ℝ, ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2 *
    fej (d * t) : ℝ) : ℂ).re = ((d : ℂ)⁻¹ * N).re at hspectrum
  rw [← Complex.ofReal_inv] at hspectrum
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at henergy hspectrum
  have hexact : (∫ u, G u) =
      d ^ 2 * ∫ t : ℝ, ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2 * fej (d * t) := by
    rw [henergy, hspectrum]
    field_simp [hd.ne']
  change (∫ y in Y / 2..3 * Y, F y) ≤ _
  rw [intervalIntegral.integral_of_le (by linarith), himage]
  rw [hexact] at hcomp
  simpa only [mul_assoc] using hcomp

/-- LEAF: MEDIUM. P0069 page 51, display 5.17, after the lab normalization.
Use the normalized reference window at the inverse square of the paper's
lower height cutoff. Gallagher's finite smoothing estimate gives the required
energy on this band, with a bounded Fejer multiplier. -/
theorem leaf_low_spectral_energy (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ z : ℝ, 0 < z →
        (∫ t in {t : ℝ | |t| ≤ min (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (shortY ε x) / (2 * Real.pi)},
          spectralDensity ω ε x z t) ≤ C * shortY ε x ^ 2 * Real.log x ^ (-A) := by
  sorry

/-- LEAF: HARD. P0069 pages 43 to 51, display 5.2 and Lemmas 30 to 35,
with the normalization from the lab's page 51 audit. The estimate is for the
middle band of the normalized and centered polynomial at the modulus-one
scale. The normalized sieve estimate and the discrete constant term each need
control. The retained balanced semiprime term is an input to the sieve estimate.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_middle_spectral_energy (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * shortY ε x) ≤ z →
        z ≤ 6 * sieveQ ε x / shortY ε x →
        (∫ t in {t : ℝ | min (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (shortY ε x) / (2 * Real.pi) < |t| ∧
                        |t| ≤ shortY ε x / (2 * Real.pi)},
          spectralDensity ω ε x z t) ≤ C * shortY ε x ^ 2 * Real.log x ^ (-A) := by
  sorry

/-- LEAF: MEDIUM. P0069 page 43, the truncation at height Y in Lemma 29.
In the exact Fourier formulation the complement is a tail weighted by the
Fejer kernel. The tail follows by dyadic summation of the modulus-one case of the fixed
modulus mean value theorem and the bound on Fejer decay. See Patrick X.
Gallagher, A large sieve density estimate near sigma equal to 1, Inventiones
Mathematicae 11, 1970, pages 329 to 339, Theorem 2. -/
theorem leaf_tail_spectral_energy (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * shortY ε x) ≤ z →
        z ≤ 6 * sieveQ ε x / shortY ε x →
        (∫ t in {t : ℝ | shortY ε x / (2 * Real.pi) < |t|},
          spectralDensity ω ε x z t) ≤ C * shortY ε x ^ 2 * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 3, display 1.9, and page 52, displays 5.18 to 5.23.
CONDITIONAL on the three spectral estimates and on Theorem 4 and Lemma 9.
The finite center is included only at indices in J. -/
theorem leaf_P01_principal_window (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) -
              lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                  x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C0, h0⟩ := leaf_low_spectral_energy ω hω hz hε hε8 A hA
  obtain ⟨C1, h1⟩ := leaf_middle_spectral_energy h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, h2⟩ := leaf_tail_spectral_energy ω hω hz hε hε8 A hA
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp <|
    (tendsto_rpow_atTop (show 0 < (11 / 20 : ℝ) + ε by linarith)).eventually
      (Filter.eventually_ge_atTop (36 : ℝ))
  let K := max 0 (C0 + C1 + C2)
  have hK : 0 ≤ K := le_max_left _ _
  let C := max (max (max 2 X) (max C0 C1)) (max C2 (108 * K))
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ z hzlo hzhi
  have hxa : max (max 2 X) (max C0 C1) ≤ x := (le_max_left _ _).trans hx
  have hxb : max C2 (108 * K) ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxa)
  have hxX : X ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxa)
  have hx0 : C0 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxa)
  have hx1 : C1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxa)
  have hx2' : C2 ≤ x := (le_max_left _ _).trans hxb
  have hC : 108 * K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let Y := shortY ε x
  let Q : ℝ := sieveQ ε x
  change (q : ℝ) * Q / (6 * Y) ≤ z at hzlo
  change z ≤ 6 * (q : ℝ) * Q / Y at hzhi
  let R := Y * Real.log x ^ (-A)
  let S := rightInterval ε x
  let a := centeredCoefficient ω ε x
  have hY36 : 36 ≤ Y := hX x hxX
  have hY : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hR : 0 ≤ R := mul_nonneg hY.le hlog
  have hQ1 : 1 ≤ sieveQ ε x := hq.trans hqQ
  have hQ : 0 < Q := by
    change (0 : ℝ) < (sieveQ ε x : ℝ)
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hqQ' : (q : ℝ) ≤ Q := by
    change (q : ℝ) ≤ (sieveQ ε x : ℝ)
    exact_mod_cast hqQ
  have hQ4 : Q ≤ Y ^ (1 / 4 : ℝ) := by
    exact (S64LowExcCharNP.sieveQ_le_sixteenth (ε := ε) (x := x) (by change 1 ≤ Y; linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) (by norm_num))
  have hQ2 : Q ^ 2 ≤ Real.sqrt Y := by
    refine (pow_le_pow_left₀ hQ.le hQ4 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hY.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : 6 ≤ Real.sqrt Y := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1 (by
    rw [Real.sq_sqrt hY.le]
    linarith)
  have hz1 : z ≤ 1 := by
    refine hzhi.trans ((div_le_one hY).2 ?_)
    calc
      6 * (q : ℝ) * Q ≤ 6 * Q ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hqQ' hQ.le]
      _ ≤ 6 * Real.sqrt Y := by gcongr
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = Y := Real.mul_self_sqrt hY.le
  have hSlo : ∀ m ∈ S, 0 < (m : ℝ) := by
    intro m hm
    exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
  have hSHi : ∀ m ∈ S, (m : ℝ) ≤ 2 * Y := by
    intro m hm
    exact (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
  have hM : 0 ≤ 108 * K * Q ^ 2 * R := by dsimp [K]; positivity
  have hbase (w : ℝ) (hwlo : Q / Y / 6 ≤ w) (hwhi : w ≤ 6 * (Q / Y)) :
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), a m‖ ^ 2) ≤
          108 * K * Q ^ 2 * R := by
    have hwlo' : Q / (6 * Y) ≤ w := by convert hwlo using 1; ring
    have hwhi' : w ≤ 6 * Q / Y := by convert hwhi using 1; ring
    have hwp : 0 < w := (div_pos hQ (by positivity)).trans_le hwlo'
    let d := Real.log (1 + w)
    have hd : 0 < d := Real.log_pos (by linarith)
    have hdw : d ≤ w := by
      dsimp [d]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + w by positivity)]
    let f := spectralDensity ω ε x w
    have hf : Integrable f :=
      Gallagher605.integrable_fejer_energy S a (fun m => Real.log m) hd
    let l := min (Real.exp (Real.log x ^ (1 / 3 : ℝ))) Y / (2 * Real.pi)
    let u := Y / (2 * Real.pi)
    let L := {t : ℝ | |t| ≤ l}
    let D := {t : ℝ | |t| ≤ u}
    have hL : MeasurableSet L := measurableSet_le continuous_abs.measurable measurable_const
    have hD : MeasurableSet D := measurableSet_le continuous_abs.measurable measurable_const
    have hcut : l ≤ u := div_le_div_of_nonneg_right (min_le_right _ _)
      (by positivity : 0 ≤ (2 : ℝ) * Real.pi)
    have hLD : L ⊆ D := fun _ ht => le_trans ht hcut
    have hp := integral_add_compl (μ := volume.restrict D) hL hf.integrableOn
    simp only [Measure.restrict_restrict hL, Measure.restrict_restrict hL.compl,
      inter_eq_left.mpr hLD] at hp
    have hp' := integral_add_compl hD hf
    have hlow := h0 x hx0 w hwp
    have hmid := h1 x hx1 hQ1 w hwlo' hwhi'
    have htail := h2 x hx2' hQ1 w hwlo' hwhi'
    have he : (∫ t : ℝ, f t) ≤ K * (Y ^ 2 * Real.log x ^ (-A)) := by
      have hs₁ : Lᶜ ∩ D = {t : ℝ | l < |t| ∧ |t| ≤ u} := by
        ext t
        simp [L, D, not_le]
      have hs₂ : Dᶜ = {t : ℝ | u < |t|} := by
        ext t
        simp [D, not_le]
      rw [hs₁] at hp
      rw [hs₂] at hp'
      rw [← hp', ← hp]
      apply (add_le_add (add_le_add hlow hmid) htail).trans
      rw [show C0 * Y ^ 2 * Real.log x ^ (-A) +
          C1 * Y ^ 2 * Real.log x ^ (-A) + C2 * Y ^ 2 * Real.log x ^ (-A) =
            (C0 + C1 + C2) * (Y ^ 2 * Real.log x ^ (-A)) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg _) hlog)
    have htransfer := leaf_log_window_transfer S a hY hwp hSlo
    change _ ≤ 3 * Y * d ^ 2 * (∫ t : ℝ, f t) at htransfer
    refine htransfer.trans ?_
    calc
      3 * Y * d ^ 2 * (∫ t : ℝ, f t) ≤
          3 * Y * d ^ 2 * (K * (Y ^ 2 * Real.log x ^ (-A))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ 3 * Y * (6 * Q / Y) ^ 2 * (K * (Y ^ 2 * Real.log x ^ (-A))) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK (mul_nonneg (sq_nonneg _) hlog))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (hdw.trans hwhi') 2) (by positivity)
      _ = 108 * K * Q ^ 2 * R := by
        dsimp [R]
        field_simp
        ring
  have hscale := Task308.short_window_bound_of_base_scale hY (div_pos hQ hY) hq
    (show (q : ℝ) * (Q / Y) / 6 ≤ z by convert hzlo using 1; ring)
    (show z ≤ 6 * (q : ℝ) * (Q / Y) by convert hzhi using 1; ring)
    hz1 hM S hSHi a hbase
  refine hscale.trans ?_
  change (q : ℝ) ^ 2 * (108 * K * Q ^ 2 * R) ≤ C * ((q : ℝ) * Q) ^ 2 * Y *
    Real.log x ^ (-A)
  calc
    _ = (108 * K) * (((q : ℝ) * Q) ^ 2 * R) := by ring
    _ ≤ C * (((q : ℝ) * Q) ^ 2 * R) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by dsimp [R]; ring

end LeanLab.BHP1997.Recut936
