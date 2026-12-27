import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.Gallagher634
import LeanLab.Linnik.HilbertCosecant
import LeanLab.KumchevLiu2007.Recut893Aux2_k7q2
import LeanLab.KumchevLiu2007.Recut893Aux3_k7q2

/-!
A frequency decomposition of the centered distinct-semiprime step.
P0088 page 5 hypothesis A2.2 and page 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- The coefficient in the sealed step, including the principal correction. -/
def centeredCoefficient (X B ε : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ := by
  classical
  exact ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
    (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
      1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m

/-- The finite Dirichlet polynomial at frequency t in cycles. -/
def logPolynomial (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)

/-- The prime factors of products in the square window lie between z and M over z. -/
def factorSupport (M z : ℝ) : Finset ℕ :=
  (Finset.range (⌊M / z⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) ≤ M / z)

/-- The high frequency cutoff is Y to the three eighths times P squared. -/
def highCutoff (Y P : ℝ) : ℝ :=
  Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ)

/-- The spectrum in the center and on the intermediate band uses the same polynomial. -/
def centeredSpectrum (X B ε : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ‖logPolynomial (squareWindow (windowY X ε)) (centeredCoefficient X B ε χ) t‖ ^ 2

/-- LEAF: MEDIUM. P0088 page 5 hypothesis A2.2.
Patrick X. Gallagher, A large sieve density estimate near sigma equal to 1,
Inventiones Mathematicae 11, 1970, pages 329 to 339, Lemma 1 on page 330.
https://doi.org/10.1007/BF01403187
Use its exact overlapping window identity at the logarithms of the square roots.
The time change is u equal to half the logarithm of t, with dt at most 2Y du.
The resulting window length is half the logarithm of one plus delta.
The coefficients already have finite support in the square window. -/
theorem leaf_mellin_window {Y T δ : ℝ} (hY : 0 < Y) (hT : 0 < T) (hδ : 0 < δ)
    (c : ℕ → ℂ) :
    relativeSquareEnergy Y δ c ≤
      4 * Y * (δ ^ 2 * (∫ t in Icc (-T) T, ‖logPolynomial (squareWindow Y) c t‖ ^ 2) +
        ∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) := by
  let S := squareWindow Y
  let k := Real.log (1 + δ) / 2
  let a := Real.log (Y / 4) / 2
  let b := Real.log Y / 2
  let G (t : ℝ) := ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2
  let V (u : ℝ) := ‖frequencyWindow S c (fun m => Real.log m) k u‖ ^ 2
  let E (t : ℝ) := ‖logPolynomial S c t‖ ^ 2
  have hk : 0 < k := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hkd : k ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
    dsimp [k]
    linarith
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity) (by linarith)
  let f (u : ℝ) := Real.exp (2 * u)
  have hfa : f a = Y / 4 := by
    dsimp [f, a]
    rw [show 2 * (Real.log (Y / 4) / 2) = Real.log (Y / 4) by ring,
      Real.exp_log (by positivity)]
  have hfb : f b = Y := by
    dsimp [f, b]
    rw [show 2 * (Real.log Y / 2) = Real.log Y by ring, Real.exp_log hY]
  have hfmono : StrictMono f := fun x y hxy => Real.exp_lt_exp.mpr (by linarith)
  have himage : f '' Icc a b = Icc (Y / 4) Y := by
    rw [← hfa, ← hfb]
    exact (show Continuous f by dsimp [f]; fun_prop).continuousOn.image_Icc_of_monotoneOn
      hab (hfmono.monotone.monotoneOn _)
  have hderiv (u : ℝ) : HasDerivAt f (2 * f u) u := by
    have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    simpa only [f, mul_comm] using hd.exp
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Icc (fun u _ => (hderiv u).hasDerivWithinAt)
    (hfmono.monotone.monotoneOn (Icc a b)) G
  rw [himage] at hchange
  have hwin : (fun u => G (f u)) =ᵐ[volume] V := by
    filter_upwards [Task634.frequencyWindow_ae_strict S c (fun m => Real.log m) k] with u hu
    dsimp only [G, V]
    rw [hu]
    congr 2
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    refine and_congr_right fun hm => ?_
    have hm0 : 0 < (m : ℝ) :=
      (half_pos (Real.sqrt_pos.mpr hY)).trans_le (Finset.mem_filter.mp hm).2.1
    have hs : (m : ℝ) ^ 2 = Real.exp (2 * Real.log m) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hm0]
    have hw : f u + δ * f u = Real.exp (2 * (u + k)) := by
      rw [show 2 * (u + k) = 2 * u + Real.log (1 + δ) by dsimp [k]; ring,
        Real.exp_add, Real.exp_log (by linarith)]
      dsimp [f]
      ring
    rw [hw, hs]
    dsimp only [f]
    rw [Real.exp_lt_exp, Real.exp_le_exp]
    constructor <;> rintro ⟨hl, hh⟩ <;> exact ⟨by linarith, by linarith⟩
  have hV : Integrable V :=
    integrable_frequencyWindow_energy S c (fun m => Real.log m) k
  have hVweighted : IntegrableOn (fun u => (2 * f u) * V u) (Icc a b) := by
    apply (hV.const_mul (2 * Y)).integrableOn.mono'
    · have hfcont : Continuous f := by dsimp [f]; fun_prop
      have hVi : IntegrableOn V (Icc a b) := hV.integrableOn
      exact (hfcont.const_mul (2 : ℝ)).aestronglyMeasurable.mul hVi.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
      have hfpos : 0 < f u := Real.exp_pos _
      have hfu : f u ≤ Y := hfb ▸ hfmono.monotone hu.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * f u * V u)]
      gcongr
  have hspatial : relativeSquareEnergy Y δ c ≤ 2 * Y * ∫ u, V u := calc
    _ = ∫ t in Icc (Y / 4) Y, G t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rfl
    _ = ∫ u in Icc a b, (2 * f u) * V u := by
      rw [hchange]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hwin] with u hu
      simp [smul_eq_mul, hu]
    _ ≤ ∫ u in Icc a b, (2 * Y) * V u := by
      refine setIntegral_mono_on hVweighted (hV.const_mul _).integrableOn
        measurableSet_Icc (fun u hu => ?_)
      have hfu : f u ≤ Y := hfb ▸ hfmono.monotone hu.2
      gcongr
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hV (Filter.Eventually.of_forall fun u => sq_nonneg _))
        (by positivity)
  let K (t : ℝ) := E t * (k ^ 2 * fej (k * t))
  have hK : Integrable K := by
    simpa only [K, E, logPolynomial, mul_left_comm, mul_assoc, mul_comm] using
      (integrable_fejer_energy S c (fun m => Real.log m) hk).const_mul (k ^ 2)
  have hVeq : (∫ u, V u) = ∫ t, K t := by
    rw [show K = (fun t => k ^ 2 * (E t * fej (k * t))) by funext t; dsimp [K]; ring,
      integral_const_mul]
    have h₁ := frequency_window_energy S c (fun m => Real.log m) hk
    have h₂ := fejer_exponential_energy S c (fun m => Real.log m) hk
    change Complex.ofReal (∫ u, V u) = _ at h₁
    change Complex.ofReal (∫ t, E t * fej (k * t)) = _ at h₂
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_pow, h₁, h₂]
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp
  let central := Icc (-T) T
  let tail := {t : ℝ | T < |t|}
  have hsets : centralᶜ = tail := by
    ext t
    change (¬ (-T ≤ t ∧ t ≤ T)) ↔ T < |t|
    rw [← abs_le, not_le]
  have hEc : Continuous E := by
    unfold E logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hcen : (∫ t in central, K t) ≤ δ ^ 2 * ∫ t in central, E t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hK.integrableOn (hEc.integrableOn_Icc.const_mul _)
      measurableSet_Icc
    intro t ht
    have hsmall : k ^ 2 * fej (k * t) ≤ δ ^ 2 :=
      (mul_le_of_le_one_right (sq_nonneg _) (fej_le_one _)).trans
        (pow_le_pow_left₀ hk.le hkd 2)
    dsimp [K]
    rw [mul_comm (δ ^ 2)]
    exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
  have htail : (∫ t in tail, K t) ≤ ∫ t in tail, E t / t ^ 2 := by
    let A := (∑ m ∈ S, ‖c m‖) ^ 2
    have hE (t : ℝ) : E t ≤ A :=
      pow_le_pow_left₀ (norm_nonneg _) (by
        simpa only [logPolynomial, norm_mul, norm_e, mul_one] using
          norm_sum_le (s := S) (f := fun m => c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t))) 2
    have htail_meas : MeasurableSet tail := measurableSet_lt measurable_const measurable_id.abs
    have hcomp : IntegrableOn (fun t => ((A * (1 + 1 / T ^ 2)) * (1 + t ^ 2)⁻¹)) tail :=
      (integrable_inv_one_add_sq.const_mul _).integrableOn
    have hi : IntegrableOn (fun t => E t / t ^ 2) tail := by
      apply hcomp.mono' ((hEc.measurable.div (continuous_id.pow 2).measurable).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) htail_meas] with t ht
      have ht' : 0 < |t| := hT.trans ht
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp ht')
      have htT : T ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hT.le ht.le 2
      change ‖E t / t ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) ht2.le),
        ← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]
      calc
        _ ≤ A * (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_right (hE t) (by positivity)
        _ ≤ A * ((1 + 1 / T ^ 2) * t ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hb : 1 ≤ t ^ 2 / T ^ 2 := (one_le_div (sq_pos_of_pos hT)).mpr htT
          rw [add_mul, one_mul, one_div_mul_eq_div]
          linarith
        _ = _ := by ring
    apply setIntegral_mono_on hK.integrableOn hi htail_meas
    intro t ht
    have ht0 : t ≠ 0 := abs_pos.mp (hT.trans ht)
    have hf := fej_mul_sq_le (k * t)
    have hπ : 1 / Real.pi ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    have hf' : k ^ 2 * fej (k * t) ≤ 1 / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero ht0)]
      calc
        _ = fej (k * t) * (k * t) ^ 2 := by ring
        _ ≤ 1 := hf.trans hπ
    dsimp [K]
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hf' (sq_nonneg _)
  have hspec : (∫ t, K t) ≤ δ ^ 2 * (∫ t in central, E t) + ∫ t in tail, E t / t ^ 2 := by
    rw [← integral_add_compl measurableSet_Icc hK, hsets]
    exact add_le_add hcen htail
  rw [hVeq] at hspatial
  have hspec0 : 0 ≤ ∫ t, K t := integral_nonneg fun t =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (fej_nonneg _))
  exact hspatial.trans ((mul_le_mul_of_nonneg_left hspec (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (hspec0.trans hspec)))

/-- LEAF: EASY. P0088 page 5 hypothesis A2.2.
Dyadically sum the mean value bound for Dirichlet polynomials.
Montgomery and Vaughan, Hilbert's inequality, Journal of the London
Mathematical Society 8, 1974, pages 73 to 82, page 75 display 1.12.
The uniform finite mean value estimate is already in HilbertCosecant.
https://doi.org/10.1112/jlms/s2-8.1.73 -/
theorem leaf_mellin_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y T : ℝ), 1 ≤ Y → 1 ≤ T →
      ∀ c : ℕ → ℂ, (∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4) →
        (∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) ≤
          C * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) := by
  refine ⟨128, by norm_num, ?_⟩
  intro Y T hY hT c hc
  let M := Real.sqrt Y
  let N := ⌊M⌋₊
  let S := squareWindow Y
  let F (t : ℝ) := ‖logPolynomial S c t‖ ^ 2
  let G (t : ℝ) := F t / t ^ 2
  have hM1 : 1 ≤ M := Real.one_le_sqrt.mpr hY
  have hN : 0 < N := Nat.succ_le_iff.mp (Nat.le_floor (by exact_mod_cast hM1))
  have hNM : (N : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hS : S ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hm
    have hm0 : (0 : ℝ) < m := (show 0 < M / 2 by linarith).trans_le hlo
    have hm0' : 0 < m := by exact_mod_cast hm0
    exact Finset.mem_Icc.mpr ⟨hm0', Nat.le_floor hhi.le⟩
  have hcard : (S.card : ℝ) ≤ M := by
    have hh := Finset.card_le_card hS
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hh
    exact (show (S.card : ℝ) ≤ N by exact_mod_cast hh).trans hNM
  let A := ∑ m ∈ S, ‖c m‖ ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : A ≤ 16 * M := calc
    _ ≤ ∑ m ∈ S, (16 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
    _ = 16 * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr
  have hF : Continuous F := by
    unfold F logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  let d := 2 * Real.pi / (N : ℝ)
  let freq (m : ℕ) := 2 * Real.pi * Real.log m
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) (hne : m ≠ n) :
      d ≤ |freq m - freq n| := by
    have hspacing := LeanLab.Linnik.HilbertCosecant.log_nat_spacing hN m (hS hm) n (hS hn) hne
    calc
      d = (2 * Real.pi) * (1 / (N : ℝ)) := by dsimp [d]; ring
      _ ≤ (2 * Real.pi) * |Real.log m - Real.log n| :=
        mul_le_mul_of_nonneg_left hspacing (by positivity)
      _ = |(2 * Real.pi) * (Real.log m - Real.log n)| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
      _ = _ := by dsimp [freq]; congr 1; ring
  have hphase (m : ℕ) (t : ℝ) : Complex.exp (((freq m * t : ℝ) : ℂ) * Complex.I) =
      LeanLab.PNTPort.LargeSieve.e (Real.log m * t) := by
    simp only [freq, LeanLab.PNTPort.LargeSieve.e]
    congr 1
    push_cast
    ring
  have hcoef : 2 * Real.pi / d = (N : ℝ) := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]
  have hmean (R : ℝ) (hR : 0 ≤ R) :
      (∫ t in Icc (-R) R, F t) ≤ 32 * (R + M) * M := by
    have hpos := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c R
    have hneg := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c (-R)
    simp_rw [hphase, hcoef] at hpos hneg
    change |(∫ t in (0 : ℝ)..R, F t) - R * A| ≤ (N : ℝ) * A at hpos
    change |(∫ t in (0 : ℝ)..(-R), F t) - (-R) * A| ≤ (N : ℝ) * A at hneg
    rw [intervalIntegral.integral_symm (a := -R) (b := (0 : ℝ))] at hneg
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (a := -R) (b := 0))
        (hF.intervalIntegrable (a := 0) (b := R))]
    have hh : (∫ t in (-R)..(0 : ℝ), F t) + (∫ t in (0 : ℝ)..R, F t) ≤ 2 * (R + N) * A := by
      linarith [(abs_le.mp hpos).2, (abs_le.mp hneg).1]
    calc
      _ ≤ _ := hh
      _ ≤ 2 * (R + M) * (16 * M) := by gcongr
      _ = _ := by ring
  let r (n : ℕ) := (2 : ℝ) ^ n * T
  let shells (n : ℕ) := {t : ℝ | r n < |t| ∧ |t| ≤ r (n + 1)}
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hr (n : ℕ) : 0 < r n := by positivity [r]
  have hrstep (n : ℕ) : r (n + 1) = 2 * r n := by dsimp [r]; rw [pow_succ]; ring
  have hrmono : StrictMono r := fun i j hij =>
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hij) hT0
  have hcover : (⋃ n, shells n) = {t : ℝ | T < |t|} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, shells]
    constructor
    · rintro ⟨n, hn, _⟩
      exact (show T ≤ r n by simpa [r] using hrmono.monotone (Nat.zero_le n)).trans_lt hn
    · intro ht
      have he : ∃ n : ℕ, |t| ≤ r n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|t| / T) (by norm_num : (1 : ℝ) < 2)
        exact ⟨n, (div_lt_iff₀ hT0).mp hn |>.le⟩
      have hmin := Nat.find_spec he
      have hne : Nat.find he ≠ 0 := by
        intro hz
        rw [hz] at hmin
        exact ht.not_ge (by simpa [r] using hmin)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      refine ⟨n, lt_of_not_ge (Nat.find_min he (by omega)), ?_⟩
      simpa [hn, Nat.succ_eq_add_one] using hmin
  have hmeas (n : ℕ) : MeasurableSet (shells n) :=
    (measurableSet_lt measurable_const measurable_id.abs).inter
      (measurableSet_le measurable_id.abs measurable_const)
  have hordered (i j : ℕ) (h : i < j) : Disjoint (shells i) (shells j) :=
    Set.disjoint_left.mpr fun t hi hj =>
      hj.1.not_ge (hi.2.trans (hrmono.monotone (Nat.succ_le_of_lt h)))
  have hdisj : Pairwise (Function.onFun Disjoint shells) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered i j h
    · exact (hordered j i h).symm
  have hsub (n : ℕ) : shells n ⊆ Icc (-r (n + 1)) (r (n + 1)) := by
    intro t ht
    exact abs_le.mp ht.2
  have hG0 (t : ℝ) : 0 ≤ G t := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdom (n : ℕ) (t : ℝ) (ht : t ∈ shells n) : G t ≤ (r n ^ 2)⁻¹ * F t := by
    have htn : (r n) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (hr n).le ht.1.le 2
    dsimp only [G]
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hr n)) htn
  have hI (n : ℕ) : IntegrableOn G (shells n) := by
    have hFs : IntegrableOn F (shells n) := hF.integrableOn_Icc.mono_set (hsub n)
    apply (hFs.const_mul (r n ^ 2)⁻¹).mono'
      (hF.measurable.div (continuous_id.pow 2).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (hmeas n)] with t ht
    change ‖G t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 t)]
    exact hdom n t ht
  let Bn (n : ℕ) := (64 * (M / T + (M / T) ^ 2)) * (1 / 2 : ℝ) ^ n
  have hBn (n : ℕ) : (∫ t in shells n, G t) ≤ Bn n := by
    have hf : IntegrableOn F (Icc (-r (n + 1)) (r (n + 1))) := hF.integrableOn_Icc
    have hfShell : IntegrableOn F (shells n) := hf.mono_set (hsub n)
    calc
      _ ≤ ∫ t in shells n, (r n ^ 2)⁻¹ * F t :=
        setIntegral_mono_on (hI n) (hfShell.const_mul _) (hmeas n) (hdom n)
      _ = (r n ^ 2)⁻¹ * ∫ t in shells n, F t := integral_const_mul _ _
      _ ≤ (r n ^ 2)⁻¹ * (32 * (r (n + 1) + M) * M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (setIntegral_mono_set hf (Filter.Eventually.of_forall fun t => sq_nonneg _)
          (Filter.Eventually.of_forall (hsub n))).trans (hmean _ (hr _).le)
      _ = 64 * (M / r n) + 32 * (M / r n) ^ 2 := by
        rw [hrstep]
        field_simp [(hr n).ne']
        <;> ring
      _ ≤ Bn n := by
        have hdiv : M / r n = (M / T) * (1 / 2 : ℝ) ^ n := by
          simp [r, div_eq_mul_inv, mul_inv_rev, mul_assoc]
        have hn0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        have hn1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hnsq : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (1 / 2 : ℝ) ^ n :=
          by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hn1 hn0
        rw [hdiv, mul_pow]
        unfold Bn
        nlinarith only [mul_le_mul_of_nonneg_left hnsq (sq_nonneg (M / T)),
          mul_nonneg (sq_nonneg (M / T)) hn0]
  have hBnSum : Summable Bn := (summable_geometric_of_abs_lt_one (by norm_num :
    |(1 / 2 : ℝ)| < 1)).mul_left _
  have hGS : Summable (fun n => ∫ t in shells n, G t) :=
    hBnSum.of_nonneg_of_le (fun n => setIntegral_nonneg (hmeas n) (fun t _ => hG0 t)) hBn
  have hGI : IntegrableOn G (⋃ n, shells n) := by
    apply integrableOn_iUnion_of_summable_integral_norm hI
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG0 _)] using hGS
  change (∫ t in {t : ℝ | T < |t|}, G t) ≤ _
  rw [← hcover, integral_iUnion hmeas hdisj hGI]
  calc
    _ ≤ ∑' n, Bn n := Summable.tsum_le_tsum hBn hGS hBnSum
    _ = _ := by
      unfold Bn
      rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
      ring

/-- LEAF: EASY. P0088 page 15, the semiprime term in the formula for f2.
The smooth model has norm at most three on the square window. The distinct
semiprime indicator and the character each have norm at most one. -/
theorem leaf_centered_coefficient_bound (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε), ‖centeredCoefficient X B ε χ m‖ ≤ 4 := by
  classical
  obtain ⟨X0, hX0⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  filter_upwards [eventually_ge_atTop X0] with X hX q χ m hm
  unfold centeredCoefficient
  have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  have hm' : ‖(if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
      1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
    split_ifs
    · exact hX0 X hX m hm
    · simp
  rw [norm_mul]
  calc
    _ ≤ 4 * 1 := mul_le_mul ((norm_sub_le _ _).trans (by linarith))
      (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) (by norm_num)
    _ = _ := mul_one _

/-- LEAF: MEDIUM. P0088 page 15, principal density and the small frequency range.
Apply Siegel Walfisz with arbitrary logarithmic savings and partial summation
in the two prime factors. At conductor one, subtract the integral over ordered
prime factors before taking the square. The diagonal is bounded by the number
of square roots. See Harold Davenport, Multiplicative Number Theory,
third edition revised by Hugh L. Montgomery, Springer, 2000, chapters 18 and 22. -/
theorem leaf_centered_low (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), centeredSpectrum X B ε χ t) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  filter_upwards [lowPrincipal_k7q2 B ε _hB _hε, lowNonprincipal_k7q2 B ε _hB _hε]
    with X hprinc hnonprin
  intro P q hq hqP χ hχPrim
  by_cases heq : χ = 1
  · have hq1 : q = 1 := by
      haveI : NeZero q := ⟨by omega⟩
      rw [DirichletCharacter.isPrimitive_def, heq, DirichletCharacter.conductor_one]
        at hχPrim
      exact hχPrim.symm
    subst q
    subst heq
    have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
    have h := hprinc (1 : DirichletCharacter ℂ 1)
    simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, ite_true, hone, mul_one,
      windowY, P] using h
  · have h := hnonprin q hq hqP χ heq
    simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, if_neg heq,
      sub_zero, windowY, P] using h

/-- LEAF: HARD. P0088 page 15, the high frequency prime input to the semiprime term.
The prime polynomial has a small fourth moment on the enlarged intermediate band.
The explicit formula localizes zero ordinates near the frequency. Both density
ranges of Montgomery, Topics in Multiplicative Number Theory, LNM 227, 1971,
Theorem 12.2 page 99, give exponent at most five halves times one minus sigma.
For zeta use Huxley, Inventiones Mathematicae 15, 1972, pages 164 to 170,
displays 1.5 to 1.8. Use the Vinogradov Korobov zero-free region of Khale,
Theorem 1.1 and display 1.1, in the high strip. Smooth the prime endpoints on
scale P to the minus 32; the finite mean value estimate for the square of the
endpoint polynomial controls passage to the exact prime factors. -/
theorem leaf_factor_fourth_moment (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards with X
  intro Y P T q _hq _hqP χ _hχ
  sorry



private theorem logPoly_sq_expand_x4f9 (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (logPolynomial S c t) ^ 2 =
      ∑ p ∈ S, ∑ r ∈ S, c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * t) * LeanLab.PNTPort.LargeSieve.e (Real.log r * t) := by
  unfold logPolynomial
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro r hr
  ring

private theorem logPoly_energy_Icc_le_x4f9 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + N) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  let A := ∑ n ∈ S, ‖c n‖ ^ 2
  let freq : ℕ → ℝ := fun n => 2 * Real.pi * Real.log n
  let d := 2 * Real.pi / (N : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) (hne : m ≠ n) :
      d ≤ |freq m - freq n| := by
    have hspacing := LeanLab.Linnik.HilbertCosecant.log_nat_spacing hN m
      (Finset.mem_Icc.mpr (hS m hm)) n (Finset.mem_Icc.mpr (hS n hn)) hne
    calc
      d = (2 * Real.pi) * (1 / (N : ℝ)) := by dsimp [d]; ring
      _ ≤ (2 * Real.pi) * |Real.log m - Real.log n| :=
        mul_le_mul_of_nonneg_left hspacing (by positivity)
      _ = |freq m - freq n| := by
        dsimp [freq]
        rw [show 2 * Real.pi * Real.log m - 2 * Real.pi * Real.log n =
            (2 * Real.pi) * (Real.log m - Real.log n) by ring,
          abs_mul, abs_of_pos Real.two_pi_pos]
  have hphase (n : ℕ) (t : ℝ) :
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) = LeanLab.PNTPort.LargeSieve.e (Real.log n * t) := by
    simp only [freq, LeanLab.PNTPort.LargeSieve.e]
    congr 1
    push_cast
    ring
  have hcoef : 2 * Real.pi / d = (N : ℝ) := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]
  have hpos := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c R
  have hneg := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c (-R)
  simp_rw [hphase, hcoef] at hpos hneg
  change |(∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
    (N : ℝ) * A at hpos
  change |(∫ t in (0 : ℝ)..(-R), ‖logPolynomial S c t‖ ^ 2) - (-R) * A| ≤
    (N : ℝ) * A at hneg
  rw [intervalIntegral.integral_symm (a := -R) (b := (0 : ℝ))] at hneg
  have hneg' : |(∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
      (N : ℝ) * A := by
    rw [show -(∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - (-R) * A =
        -((∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - R * A) by ring,
      abs_neg] at hneg
    exact hneg
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    have hlogc : Continuous (fun t : ℝ => logPolynomial S c t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact (hlogc.norm).pow 2
  have hIneg : IntervalIntegrable (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      volume (-R) 0 := hcont.intervalIntegrable _ _
  have hIpos : IntervalIntegrable (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      volume 0 R := hcont.intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals hIneg hIpos]
  have h1 := (abs_le.mp hpos).2
  have h2 := (abs_le.mp hneg').2
  have hsum : (∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) +
      (∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) ≤ 2 * (R + N) * A := by
    have heq : 2 * (R + (N : ℝ)) * A = 2 * (R * A) + 2 * ((N : ℝ) * A) := by ring
    rw [heq]
    linarith
  calc
    (∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) +
        (∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2)
        ≤ 2 * (R + N) * A := by linarith
    _ = _ := by rfl

private theorem smooth_square_expand_x4f9 (U a b t : ℝ) (hU : 0 < U) (hab : a ≤ b)
    (F : Finset ℕ) (c : ℕ → ℂ) (hpos : ∀ p ∈ F, 0 < p) :
    (∫ s in (-U)..U,
      (((1 - |s| / U : ℝ) : ℂ) *
        (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
        (logPolynomial F c (t + s)) ^ 2))
      =
    ∑ p ∈ F, ∑ r ∈ F,
      c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log (p * r : ℕ) * t) *
        Complex.ofReal (∫ x in a..b, U * fej (U * (Real.log (p * r : ℕ) - x))) := by
  let H : ℝ → ℂ := fun s => ∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))
  have hHcont : Continuous H := by
    dsimp [H]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  let triU : ℝ → ℂ := fun s => ((1 - |s| / U : ℝ) : ℂ)
  have htri : Continuous triU := by
    dsimp [triU]
    exact Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_abs.div_const U))
  have hterm_cont (p r : ℕ) : Continuous (fun s : ℝ =>
      triU s * H s *
        (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) := by
    have h1 : Continuous (fun s : ℝ => LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have h2 : Continuous (fun s : ℝ => LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact ((htri.mul hHcont).mul
      ((continuous_const.mul h1).mul h2))
  have hpair (p r : ℕ) (hp : p ∈ F) (hr : r ∈ F) :
      (∫ s in (-U)..U,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) =
        c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log (p * r : ℕ) * t) *
          Complex.ofReal (∫ x in a..b, U * fej (U * (Real.log (p * r : ℕ) - x))) := by
    have hp0 : 0 < p := hpos p hp
    have hr0 : 0 < r := hpos r hr
    let y : ℝ := Real.log (p * r : ℕ)
    have hy : y = Real.log p + Real.log r := by
      dsimp [y]
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hpt : ∀ s : ℝ,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) =
        (c p * c r) * (triU s * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) * H s) := by
      intro s
      dsimp [triU, H, y]
      have hlog : Real.log (p * r : ℕ) = Real.log p + Real.log r := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rw [hlog]
      have hexp : LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)) =
          LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) * LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s) := by
        rw [← LeanLab.PNTPort.LargeSieve.e_add, ← LeanLab.PNTPort.LargeSieve.e_add]
        congr 1
        ring
      calc
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
            (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))
            = ((1 - |s| / U : ℝ) : ℂ) *
                ((∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
                  (c p * c r * (LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))))) := by ring
        _ = ((1 - |s| / U : ℝ) : ℂ) *
                ((∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
                  (c p * c r *
                    (LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) *
                      LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s)))) := by rw [hexp]
        _ = (c p * c r) *
              (((1 - |s| / U : ℝ) : ℂ) *
                LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) *
                LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s) *
                (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by ring
    calc
      (∫ s in (-U)..U,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))))
          = ∫ s in (-U)..U,
              (c p * c r) * (triU s * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) * H s) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact hpt s
      _ = (c p * c r) *
            ∫ s in (-U)..U,
              (((1 - |s| / U : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) *
                (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by
            rw [intervalIntegral.integral_const_mul]
      _ = (c p * c r) *
            (LeanLab.PNTPort.LargeSieve.e (y * t) * Complex.ofReal
              (∫ x in a..b, U * fej (U * (y - x)))) := by
            rw [smooth_pair_x4f9 U a b y t hU hab]
      _ = _ := by
            dsimp [y]
            ring
  have hsum1 :
      (∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) *
          (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
          (logPolynomial F c (t + s)) ^ 2)) =
      ∫ s in (-U)..U, ∑ p ∈ F, ∑ r ∈ F,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp [triU, H]
    rw [logPoly_sq_expand_x4f9]
    simp only [Finset.mul_sum]
  rw [hsum1]
  rw [intervalIntegral.integral_finsetSum (fun p hp => by
    have hcs : Continuous (fun s : ℝ => ∑ r ∈ F,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) := by
      exact continuous_finsetSum _ fun r hr => hterm_cont p r
    exact hcs.intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [intervalIntegral.integral_finsetSum (fun r hr => (hterm_cont p r).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro r hr
  exact hpair p r hp hr

private theorem logPoly_energy_inj_x4f9 {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (f : ι → ℕ) (hinj : Set.InjOn f Q) (a : ι → ℂ)
    (N : ℕ) (hN : 0 < N) (hf : ∀ x ∈ Q, 1 ≤ f x ∧ f x ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R,
      ‖∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)‖ ^ 2) ≤
      2 * (R + N) * (∑ x ∈ Q, ‖a x‖ ^ 2) := by
  classical
  let Mset : Finset ℕ := Q.image f
  let b : ℕ → ℂ := fun m => ∑ x ∈ Q.filter (fun x => f x = m), a x
  have hmaps : ∀ x ∈ Q, f x ∈ Mset := fun x hx => Finset.mem_image_of_mem f hx
  have hpoly (t : ℝ) :
      (∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)) =
        ∑ m ∈ Mset, b m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Q) (t := Mset) (g := f) hmaps
      (fun x => a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t))]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [b]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  have hfib (m : ℕ) : ((Q.filter (fun x => f x = m)).card : ℝ) ≤ 1 := by
    have hcard : (Q.filter (fun x => f x = m)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hxQ := (Finset.mem_filter.mp hx).1
      have hyQ := (Finset.mem_filter.mp hy).1
      have hxeq := (Finset.mem_filter.mp hx).2
      have hyeq := (Finset.mem_filter.mp hy).2
      exact hinj hxQ hyQ (by rw [hxeq, hyeq])
    exact_mod_cast hcard
  have hterm (m : ℕ) : ‖b m‖ ^ 2 ≤
      ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := by
    dsimp [b]
    have h1 : ‖∑ x ∈ Q.filter (fun x => f x = m), a x‖ ≤
        ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ := norm_sum_le _ _
    have h2 : (∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖) ^ 2 ≤
        ((Q.filter (fun x => f x = m)).card : ℝ) *
          ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
        (s := Q.filter (fun x => f x = m)) (f := fun x => ‖a x‖)
    have hsum0 : 0 ≤ ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      ‖∑ x ∈ Q.filter (fun x => f x = m), a x‖ ^ 2
          ≤ (∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((Q.filter (fun x => f x = m)).card : ℝ) *
          ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := h2
      _ ≤ 1 * ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hfib m) hsum0
      _ = ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := one_mul _
  have hsum_le : ∑ m ∈ Mset, ‖b m‖ ^ 2 ≤ ∑ x ∈ Q, ‖a x‖ ^ 2 := by
    have hfiber : (∑ m ∈ Mset, ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2) =
        ∑ x ∈ Q, ‖a x‖ ^ 2 :=
      Finset.sum_fiberwise_of_maps_to (s := Q) (t := Mset) (g := f) hmaps
        (fun x => ‖a x‖ ^ 2)
    rw [← hfiber]
    exact Finset.sum_le_sum fun m hm => hterm m
  have hbound : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hm
    exact hf x hxQ
  have hpolyI :
      (∫ t in Set.Icc (-R) R,
        ‖∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)‖ ^ 2) =
      ∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [logPolynomial]
    rw [hpoly t]
  rw [hpolyI]
  calc
    (∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2)
        ≤ 2 * (R + N) * (∑ m ∈ Mset, ‖b m‖ ^ 2) :=
          logPoly_energy_Icc_le_x4f9 Mset b N hN hbound R hR
    _ ≤ 2 * (R + N) * (∑ x ∈ Q, ‖a x‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsum_le
          positivity

private theorem semiprime_double_sum_eq_x4f9 (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) :
    (∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε),
        χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
  classical
  let M : ℝ := Real.sqrt (windowY X ε)
  let z : ℝ := Task506b.z0 X B ε
  let F : Finset ℕ := factorSupport M z
  let Yw : ℝ := windowY X ε
  let S : Finset ℕ := squareWindow Yw
  let Q : Finset (ℕ × ℕ) :=
    (F.product F).filter (fun x => x.1 < x.2 ∧ x.1 * x.2 ∈ S)
  let T : Finset ℕ :=
    S.filter (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε)
  change (∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)) =
    ∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
      χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  have hYw0 : 0 < Yw := lt_of_lt_of_le zero_lt_one hY
  have hPpos : 0 < Real.log X ^ B := lt_of_lt_of_le zero_lt_one hP
  have hP2 : 1 ≤ (Real.log X ^ B) ^ 2 := by nlinarith [hP]
  have hYeq : Task506b.Y X ε = Yw := by simp [Yw, Task506b.Y, windowY]
  have hMpos : 0 < M := by dsimp [M, Yw]; exact Real.sqrt_pos.mpr hYw0
  have hY4pos : 0 < Yw ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYw0 _
  have hY4pos' : 0 < Yw ^ (1 / 4 : ℝ) := hY4pos
  have hsqrtM : Real.sqrt M = Yw ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt (windowY X ε)) = windowY X ε ^ (1 / 4 : ℝ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hYw0.le]
    norm_num
    simp [Yw]
  have hFprime : ∀ p ∈ F, p.Prime := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.1
  have hFz : ∀ p ∈ F, z ≤ (p : ℝ) := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.2.1
  have hFup : ∀ p ∈ F, (p : ℝ) ≤ M / z := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.2.2
  have hRHS : (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t))
      = ∑ x ∈ Q, χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    let G : ℕ × ℕ → ℂ := fun x =>
      if x.1 < x.2 ∧ x.1 * x.2 ∈ S then
        χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) else 0
    have hstep1 : (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t))
        = ∑ p ∈ F, ∑ r ∈ F, G (p, r) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_filter]
    rw [hstep1, ← Finset.sum_product]
    have hfilter : (∑ x ∈ Q,
        χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))
        = ∑ x ∈ F.product F, G x := by
      rw [show Q = (F.product F).filter (fun x => x.1 < x.2 ∧ x.1 * x.2 ∈ S) from rfl]
      rw [Finset.sum_filter]
    exact hfilter.symm
  rw [hRHS]
  symm
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · intro x hx
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, hlt, hmemS⟩ := hx
    have hp := hFprime x.1 hx1
    have hr := hFprime x.2 hx2
    have hpz := hFz x.1 hx1
    have hpr_z := hFz x.2 hx2
    have hmemS' := hmemS
    simp only [S, squareWindow] at hmemS'
    obtain ⟨hm_range, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmemS'
    have hm_lt_M : (x.1 * x.2 : ℕ) < M := by
      dsimp [M, Yw]; exact hm_hi
    have hpne : x.1 ≠ x.2 := ne_of_lt hlt
    have hnotsq : ¬ IsSquare (x.1 * x.2) := by
      intro hs
      exact hpne ((prime_mul_isSquare_iff_x4f9 hp hr).mp hs)
    have hsqlt : (x.1 : ℝ) ^ 2 < M := by
      have hxpos : (0 : ℝ) < x.1 := by exact_mod_cast hp.pos
      have hxr : (x.1 : ℝ) < x.2 := by exact_mod_cast hlt
      have hprod : (x.1 : ℝ) * (x.2 : ℝ) < M := by
        exact_mod_cast hm_lt_M
      nlinarith [mul_pos hxpos (sub_pos.mpr hxr)]
    have hlt_sqrtM : (x.1 : ℝ) < Real.sqrt M := Real.lt_sqrt_of_sq_lt hsqlt
    have hpY4 : (x.1 : ℝ) < Yw ^ (1 / 4 : ℝ) := by
      rw [← hsqrtM]
      exact hlt_sqrtM
    have hp_pw : x.1 ∈ Task506b.primeWindow X B ε := by
      unfold Task506b.primeWindow
      rw [hYeq]
      refine Finset.mem_filter.mpr ⟨?_, hp, hpz, hpY4⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hpY4)))
    have hp_mem_semi : x.1 * x.2 ∈ Task506b.semiprimes X B ε := by
      unfold Task506b.semiprimes
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hYeq]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hm_hi)))
      · rwa [hYeq]
      · rwa [hYeq]
      · exact ⟨x.1, hp_pw, x.2, hr, le_of_lt hlt, rfl⟩
    exact Finset.mem_filter.mpr ⟨hmemS, hnotsq, hp_mem_semi⟩
  · intro x hx y hy hxy
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx hy
    obtain ⟨⟨hx1, hx2⟩, hxlt, _⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, hylt, _⟩ := hy
    have hpr := prime_mul_eq_prime_mul_x4f9 (hFprime x.1 hx1) (hFprime x.2 hx2)
      (hFprime y.1 hy1) (hFprime y.2 hy2) hxy
    rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hxlt' := hxlt
      rw [h1, h2] at hxlt'
      omega
  · intro m hm
    simp only [T, Finset.mem_filter] at hm
    obtain ⟨hmS, hnotsq, hmsem⟩ := hm
    have hmSinfo := hmS
    simp only [S, squareWindow] at hmSinfo
    obtain ⟨hm_range, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmSinfo
    unfold Task506b.semiprimes at hmsem
    obtain ⟨_, _, _, p, hpw, r, hr_prime, hpr, hprod⟩ := Finset.mem_filter.mp hmsem
    unfold Task506b.primeWindow at hpw
    rw [hYeq] at hpw
    obtain ⟨_, hp, hpz, hpY4⟩ := Finset.mem_filter.mp hpw
    have hnotsq_pr : ¬ IsSquare (p * r) := by
      rwa [← hprod]
    have hpne : p ≠ r := by
      intro heq
      exact hnotsq_pr ((prime_mul_isSquare_iff_x4f9 hp hr_prime).mpr heq)
    have hprlt : p < r := lt_of_le_of_ne hpr hpne
    have hple : (p : ℝ) ≤ M / z := by
      dsimp [M, z]
      rw [hMdiv]
      dsimp [Yw] at hpY4 ⊢
      calc (p : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) := le_of_lt hpY4
        _ ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 :=
          le_mul_of_one_le_right hY4pos.le hP2
    have hpF : p ∈ F := by
      dsimp [F, factorSupport]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hple), hp, hpz, hple⟩
    have hm_lt_M : (m : ℝ) < M := by
      dsimp [M, Yw]; exact hm_hi
    have hprodR : (m : ℝ) = (p : ℝ) * (r : ℝ) := by
      rw [hprod]
      push_cast
      ring
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr_prime.pos
    have hrz : (z : ℝ) ≤ (r : ℝ) := le_trans hpz (by exact_mod_cast hpr)
    have hr_le : (r : ℝ) ≤ M / z := by
      rw [le_div_iff₀ hzpos]
      have hmul : (r : ℝ) * z ≤ (r : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hpz hrpos.le
      have hcomm : (r : ℝ) * (p : ℝ) = (m : ℝ) := by
        rw [hprodR]; ring
      nlinarith [hmul, hcomm, hm_lt_M]
    have hrF : r ∈ F := by
      dsimp [F, factorSupport]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hr_le), hr_prime, hrz, hr_le⟩
    refine ⟨(p, r), ?_, ?_⟩
    · simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      refine ⟨⟨hpF, hrF⟩, hprlt, ?_⟩
      have hmS' : m ∈ S := hmS
      rw [hprod] at hmS'
      exact hmS'
    · exact hprod.symm
  · intro x hx
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, _, _⟩ := hx
    have hp := hFprime x.1 hx1
    have hr := hFprime x.2 hx2
    have hchi : χ (x.1 * x.2) = χ x.1 * χ x.2 := dirichlet_nat_mul_x4f9 χ x.1 x.2
    have hcast : ((x.1 * x.2 : ℕ) : ZMod q) = (x.1 : ZMod q) * (x.2 : ZMod q) := by
      push_cast
      ring
    rw [hcast, hchi]

private theorem semiprime_logPolynomial_eq_x4f9 (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) :
    logPolynomial (squareWindow (windowY X ε))
      (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)) t
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
  classical
  let S : Finset ℕ := squareWindow (windowY X ε)
  let T : Finset ℕ :=
    S.filter (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε)
  have hcoeff : ∀ m ∈ S,
      ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
        = (if m ∈ T then χ m else 0) := by
    intro m hm
    by_cases hsq : IsSquare m
    · have hnotT : m ∉ T := by
        intro hmT
        exact (Finset.mem_filter.mp hmT).2.1 hsq
      simp [hsq, hnotT]
    · by_cases hsem : m ∈ Task506b.semiprimes X B ε
      · have hT : m ∈ T := Finset.mem_filter.mpr ⟨hm, hsq, hsem⟩
        have hw : blockSquareSemiprimeWeight X B ε m = 1 := by
          unfold blockSquareSemiprimeWeight
          simp [hsem]
        simp [hsq, hT, hw]
      · have hnotT : m ∉ T := by
          intro hmT
          exact hsem (Finset.mem_filter.mp hmT).2.2
        have hw : blockSquareSemiprimeWeight X B ε m = 0 := by
          unfold blockSquareSemiprimeWeight
          simp [hsem]
        simp [hsq, hnotT, hw]
  have hsum : logPolynomial S
      (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)) t
      = ∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := by
    unfold logPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    dsimp only
    rw [hcoeff m hm]
  have hfilter : (∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := by
    have hcongr : (∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
        = ∑ m ∈ S, if m ∈ T then χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hmT⟩; exact hmT
    · intro hmT
      exact ⟨(Finset.mem_filter.mp hmT).1, hmT⟩
  have hdouble := semiprime_double_sum_eq_x4f9 X B ε χ t hP hY hzpos hMdiv
  have hgoal : (∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
    simpa [T, S] using hdouble
  exact hsum.trans (hfilter.trans hgoal)

private lemma continuous_logPolynomial_norm_sq_k7q2 (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => logPolynomial S c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact (hc.norm).pow 2

private lemma continuous_smooth_projection_k7q2
    {F : Finset ℕ} {c : ℕ → ℂ} {a b U : ℝ}
    (hU : 0 < U) (hab : a ≤ b) :
    Continuous (fun t : ℝ =>
      ∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2) := by
  have hH : Continuous (fun s : ℝ => ∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hcc : Continuous (fun p : ℝ × ℝ => LeanLab.PNTPort.LargeSieve.e (-(p.1 * p.2))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact hcc
  have hK : Continuous (fun s : ℝ =>
      ((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by
    exact (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_abs.div_const U))).mul hH
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hlog : Continuous (fun t : ℝ => logPolynomial F c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hcomp : Continuous (fun p : ℝ × ℝ => logPolynomial F c (p.1 + p.2)) :=
    hlog.comp (continuous_fst.add continuous_snd)
  exact (hK.comp continuous_snd).mul (hcomp.pow 2)

private theorem logPoly_centered_decomp_k7q2
    (X B ε : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2)
    (hχm : χ = 1 → ∀ m : ℕ, χ m = 1) :
    logPolynomial (squareWindow (windowY X ε)) (centeredCoefficient X B ε χ) t =
      (∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ squareWindow (windowY X ε),
            (((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
        else 0) := by
  classical
  let S := squareWindow (windowY X ε)
  let F := factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)
  let A : ℕ → ℂ := fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m
  let Bc : ℕ → ℂ := fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hsem : logPolynomial S (fun m => A m * χ m) t =
      ∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
    simpa [S, F, A] using
      (semiprime_logPolynomial_eq_x4f9 X B ε χ t hP hY hzpos hMdiv)
  have hsplit : logPolynomial S (centeredCoefficient X B ε χ) t =
      logPolynomial S (fun m => A m * χ m) t -
        (if χ = 1 then logPolynomial S Bc t else 0) := by
    unfold logPolynomial centeredCoefficient
    by_cases h1 : χ = 1
    · have h1m : ∀ m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
        intro m
        rw [← h1]
        exact hχm h1 m
      simp only [h1, if_true, h1m, mul_one]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [A, Bc]
      ring
    · simp only [h1, if_false, sub_zero]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [A]
  have hBc : logPolynomial S Bc t =
      ∑ m ∈ S, Bc m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := rfl
  rw [hsplit, hsem, hBc]

private theorem smooth_projection_interval_le_k7q2
    {A B T P64 U a b Cfourth : ℝ} {F : Finset ℕ} {c : ℕ → ℂ}
    (hUpos : 0 < U) (hU1 : 1 ≤ U) (hAB : A ≤ B) (hab : a ≤ b)
    (hwidth : b - a ≤ 1)
    (hTnonneg : 0 ≤ T)
    (hband : Set.Icc (A - U) (B + U) ⊆
      {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T})
    (hfourth : (∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial F c t‖ ^ 4) ≤ Cfourth) :
    (∫ t in A..B,
      ‖∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2‖ ^ 2)
      ≤ (2 + 2 * Real.log U) ^ 2 * Cfourth := by
  classical
  let K : ℝ → ℂ := fun s =>
    ((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))
  let Q : ℝ → ℂ := fun t => (logPolynomial F c t) ^ 2
  have hKcont : Continuous K := by
    dsimp [K]
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const U))
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hcc : Continuous (fun p : ℝ × ℝ => LeanLab.PNTPort.LargeSieve.e (-(p.1 * p.2))) := by
        unfold LeanLab.PNTPort.LargeSieve.e
        fun_prop
      exact hcc
  have hQcont : Continuous Q := by
    dsimp [Q]
    have hlog : Continuous (fun t : ℝ => logPolynomial F c t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact hlog.pow 2
  have hconv := convolution_l2_interval_le_x4f9 (A := A) (B := B) hUpos hAB
    (K := K) (Q := Q) hKcont hQcont
  have hL1 := kernel_l1_le_x4f9 (U := U) (a := a) (b := b) hU1 hab hwidth
  have hL1sq : (∫ s in (-U)..U, ‖K s‖) ^ 2 ≤ (2 + 2 * Real.log U) ^ 2 := by
    have hKnorm : (∫ s in (-U)..U, ‖K s‖) =
        ∫ s in (-U)..U,
          ‖((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))‖ := rfl
    rw [hKnorm]
    have hb : 0 ≤ 2 + 2 * Real.log U := by
      have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
      linarith
    exact pow_le_pow_left₀
      (intervalIntegral.integral_nonneg (by linarith : -U ≤ U) (fun s _ => norm_nonneg _))
      hL1 2
  have hle : A - U ≤ B + U := by linarith
  have hQint : (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2) ≤
      ∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial F c t‖ ^ 4 := by
    have hQeq : ∀ t : ℝ, ‖Q t‖ ^ 2 = ‖logPolynomial F c t‖ ^ 4 := by
      intro t
      dsimp [Q]
      rw [norm_pow]
      ring
    have hcont4 : Continuous (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4) := by
      have hc : Continuous (fun t : ℝ => logPolynomial F c t) := by
        unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
        fun_prop
      exact (hc.norm).pow 4
    have hband_int : IntegrableOn (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4)
        {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
      have hbig : IntegrableOn (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4)
          (Set.Icc (-(2 * T)) (2 * T)) := hcont4.integrableOn_Icc
      refine hbig.mono_set ?_
      intro t ht
      have habs := abs_le.mp ht.2
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    calc
      (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2)
          = ∫ t in Set.Ioc (A - U) (B + U), ‖logPolynomial F c t‖ ^ 4 := by
            rw [show (fun t : ℝ => ‖Q t‖ ^ 2) = fun t => ‖logPolynomial F c t‖ ^ 4 by
              funext t; exact hQeq t]
            exact intervalIntegral.integral_of_le hle
      _ ≤ ∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial F c t‖ ^ 4 := by
            apply setIntegral_mono_set hband_int
              (Filter.Eventually.of_forall fun t => by positivity)
            refine Filter.Eventually.of_forall ?_
            intro t ht
            exact hband (Set.Ioc_subset_Icc_self ht)
  have hQnonneg : 0 ≤ ∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun t _ => by positivity)
  have hRHSnonneg : 0 ≤ (2 + 2 * Real.log U) ^ 2 := by positivity
  have hQintC : (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2) ≤ Cfourth :=
    hQint.trans hfourth
  calc
    (∫ t in A..B,
      ‖∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2‖ ^ 2)
        = ∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2 := rfl
    _ ≤ (∫ s in (-U)..U, ‖K s‖) ^ 2 *
          ∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2 := hconv
    _ ≤ (2 + 2 * Real.log U) ^ 2 * Cfourth := by
          exact mul_le_mul hL1sq hQintC hQnonneg hRHSnonneg

private theorem model_weighted_poly_energy_k7q2
    (Y T P64 : ℝ) (w : ℕ → ℝ)
    (hY4 : 4 ≤ Real.sqrt Y)
    (hTpos : 0 < T) (hP64pos : 0 < P64) (hP64leT : P64 ≤ T)
    (hTleR : T ≤ Real.sqrt Y)
    (hsmallT : T ≤ (2 / 3) * (((squareWindow Y).min' (squareWindow_nonempty_k7q2 hY4) : ℝ) - 1))
    (hw0 : ∀ m ∈ squareWindow Y, 0 ≤ w m)
    (hw2 : ∀ m ∈ squareWindow Y, w m ≤ 2)
    (hwmono : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → w m ≤ w l) :
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
      ≤ 2 * (66 * Real.sqrt Y) ^ 2 / P64 := by
  classical
  let S := squareWindow Y
  let R := Real.sqrt Y
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hne : S.Nonempty := squareWindow_nonempty_k7q2 hY4
  let a : ℕ := S.min' hne
  let b : ℕ := S.max' hne
  have hS_eq : S = Finset.Icc a b := squareWindow_eq_Icc_k7q2 hY4
  have hS_eq' : squareWindow Y = Finset.Icc a b := by simpa [S] using hS_eq
  have ha_mem : a ∈ S := Finset.min'_mem S hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have hmem_info : ∀ m ∈ S, R / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    intro m hm
    have hm' := hm
    simp only [S, squareWindow, Finset.mem_filter, Finset.mem_range] at hm'
    exact ⟨hm'.2.1, hm'.2.2⟩
  have haR : R / 2 ≤ (a : ℝ) := (hmem_info a ha_mem).1
  have hbR : (b : ℝ) < R := (hmem_info b hb_mem).2
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast h2
  have hab : a ≤ b := Finset.min'_le S b hb_mem
  have hb_lt_2a : b < 2 * a := by
    have hreal : (b : ℝ) < 2 * (a : ℝ) := by linarith
    exact_mod_cast hreal
  have hb_le : b ≤ 2 * a - 1 := by omega
  have hw0I : ∀ m ∈ Finset.Icc a b, 0 ≤ w m := by
    intro m hm
    apply hw0 m
    rw [hS_eq']
    exact hm
  have hw2I : ∀ m ∈ Finset.Icc a b, w m ≤ 2 := by
    intro m hm
    apply hw2 m
    rw [hS_eq']
    exact hm
  have hwmonoI : ∀ m ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, m ≤ l → w m ≤ w l := by
    intro m hm l hl hml
    apply hwmono m _ l _ hml
    · rw [hS_eq']; exact hm
    · rw [hS_eq']; exact hl
  have hbound_pos : ∀ u : ℝ, 0 < u → u ≤ T → 
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)‖ ≤ 66 * R / u := by
    intro u hu huT
    have hsmallu : u ≤ (2 / 3) * ((a : ℝ) - 1) := le_trans huT hsmallT
    have hphase : (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) =
        ∑ m ∈ Finset.Icc a b, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ)) := by
      dsimp [S]
      rw [hS_eq']
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      ring
    rw [hphase]
    by_cases hwhole : b + 2 ≤ 2 * a
    · have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b) (t := u) (w := w)
        ha2 hab hwhole hsmallu hu hw0I hwmonoI hw2I
      refine habel.trans ?_
      have hbRle : (b : ℝ) ≤ R := le_of_lt hbR
      calc
        64 * (b : ℝ) / u ≤ 64 * R / u := by gcongr
        _ ≤ 66 * R / u := by
              have hRu : 0 ≤ R / u := by positivity
              have : (64 : ℝ) * (R / u) ≤ 66 * (R / u) := by nlinarith
              simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    · have hb_eq : b = 2 * a - 1 := by omega
      have hbpos : 1 ≤ b := by omega
      have hablo : a ≤ b - 1 := by omega
      have hcondlo : (b - 1) + 2 ≤ 2 * a := by omega
      have hw0lo : ∀ m ∈ Finset.Icc a (b - 1), 0 ≤ w m := by
        intro m hm
        apply hw0I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hw2lo : ∀ m ∈ Finset.Icc a (b - 1), w m ≤ 2 := by
        intro m hm
        apply hw2I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hwmonolo : ∀ m ∈ Finset.Icc a (b - 1), ∀ l ∈ Finset.Icc a (b - 1),
          m ≤ l → w m ≤ w l := by
        intro m hm l hl hml
        have hmI := Finset.mem_Icc.mp hm
        have hlI := Finset.mem_Icc.mp hl
        apply hwmonoI m (Finset.mem_Icc.mpr ⟨hmI.1, by omega⟩)
          l (Finset.mem_Icc.mpr ⟨hlI.1, by omega⟩) hml
      have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b - 1) (t := u) (w := w)
        ha2 hablo hcondlo hsmallu hu hw0lo hwmonolo hw2lo
      let term : ℕ → ℂ := fun m => ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ))
      have hsplit : ∑ m ∈ Finset.Icc a b, term m =
          (∑ m ∈ Finset.Icc a (b - 1), term m) + term b := by
        have hb1 : b - 1 + 1 = b := by omega
        have h := Finset.sum_Icc_succ_top (a := a) (b := b - 1)
          (by omega : a ≤ b - 1 + 1) term
        simpa [hb1] using h
      have hlower : ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ ≤ 64 * ((b - 1 : ℕ) : ℝ) / u := habel
      have htop : ‖term b‖ ≤ 2 := by
        have hwb0 : 0 ≤ w b := hw0 b hb_mem
        have hwb2 : w b ≤ 2 := hw2 b hb_mem
        dsimp [term]
        rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hwb0]
        exact hwb2
      have hsum_norm : ‖∑ m ∈ Finset.Icc a b, term m‖ ≤
          ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ + ‖term b‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      have htop_le : (2 : ℝ) ≤ 2 * R / u := by
        have huR : u ≤ R := le_trans huT hTleR
        rw [le_div_iff₀ hu]
        linarith
      have hlole : 64 * ((b - 1 : ℕ) : ℝ) / u ≤ 64 * R / u := by
        have hb1R : ((b - 1 : ℕ) : ℝ) ≤ R := by
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
            rw [Nat.cast_sub hbpos]; norm_num
          linarith
        gcongr
      calc
        ‖∑ m ∈ Finset.Icc a b, term m‖
            ≤ 64 * ((b - 1 : ℕ) : ℝ) / u + 2 := by linarith
        _ ≤ 64 * R / u + 2 * R / u := by linarith
        _ = 66 * R / u := by ring
  have hconj_neg : ∀ u : ℝ,
      (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-u))) =
        starRingEnd ℂ (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) := by
    intro u
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul, Complex.conj_ofReal]
    congr 2
    rw [show Real.log (m : ℝ) * (-u) = -(Real.log (m : ℝ) * u) by ring,
      LeanLab.PNTPort.LargeSieve.e_neg]
  have hpoint : ∀ t : ℝ, t ≠ 0 → |t| ≤ T →
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ≤ 66 * R / |t| := by
    intro t ht0 htT
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have hupos : 0 < -t := by linarith
      have huT : -t ≤ T := by
        have h := htT
        rwa [abs_of_neg htneg] at h
      have hb := hbound_pos (-t) hupos huT
      have heq : ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ =
          ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-t))‖ := by
        have hh := congrArg norm (hconj_neg t)
        rw [Complex.norm_conj] at hh
        exact hh.symm
      rw [heq]
      simpa [abs_of_neg htneg] using hb
    · have htT' : t ≤ T := by
        have h := htT
        rwa [abs_of_pos htpos] at h
      have hb := hbound_pos t htpos htT'
      simpa [abs_of_pos htpos] using hb
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2
  have hfcont : Continuous f := by
    have : f = fun t : ℝ => ‖logPolynomial S (fun m => ((w m : ℝ) : ℂ)) t‖ ^ 2 := by
      funext t
      rfl
    rw [this]
    exact continuous_logPolynomial_norm_sq_k7q2 S _
  have hfnonneg : ∀ t : ℝ, 0 ≤ f t := fun t => sq_nonneg _
  have hfeven : ∀ t : ℝ, f (-t) = f t := by
    intro t
    dsimp [f]
    rw [hconj_neg t, Complex.norm_conj]
  have hIle := setIntegral_abs_band_le_two_k7q2 hP64pos hP64leT hfcont hfnonneg
  have hIcc_pos_eq : (∫ t in Set.Icc P64 T, f t) = ∫ t in P64..T, f t := by
    rw [intervalIntegral.integral_of_le hP64leT, integral_Icc_eq_integral_Ioc]
  have hpos_int : (∫ t in Set.Icc P64 T, f t) ≤ (66 * R) ^ 2 / P64 := by
    rw [hIcc_pos_eq]
    let g : ℝ → ℝ := fun t => (66 * R) ^ 2 / t ^ 2
    have hgcont : ContinuousOn g (Set.Icc P64 T) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
      exact pow_ne_zero 2 htpos.ne'
    have hfint : IntervalIntegrable f MeasureTheory.volume P64 T :=
      hfcont.intervalIntegrable _ _
    have hgcont' : ContinuousOn g (Set.uIcc P64 T) := by
      rwa [Set.uIcc_of_le hP64leT]
    have hgint : IntervalIntegrable g MeasureTheory.volume P64 T :=
      hgcont'.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hP64leT hfint hgint
      (fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
        have htT : t ≤ T := ht.2
        have hpt := hpoint t htpos.ne' (by rw [abs_of_pos htpos]; exact htT)
        dsimp [f, g]
        rw [abs_of_pos htpos] at hpt
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hpt 2
        have hrewrite : (66 * R / t) ^ 2 = (66 * R) ^ 2 / t ^ 2 := by ring
        exact hrewrite ▸ hpow)
    refine hmono.trans ?_
    have hg_eval : (∫ t in P64..T, g t) = (66 * R) ^ 2 * (1 / P64 - 1 / T) := by
      have hg_eq : g = fun t : ℝ => (66 * R) ^ 2 * (1 / t ^ 2) := by
        funext t; dsimp [g]; ring
      rw [hg_eq, intervalIntegral.integral_const_mul,
        interval_integral_inv_sq_x4f9 hP64pos hP64leT]
    rw [hg_eval]
    have hcoef : 0 ≤ (66 * R) ^ 2 := by positivity
    have hsub : (1 / P64 - 1 / T) ≤ 1 / P64 := by
      have : 0 ≤ 1 / T := by positivity
      linarith
    calc
      (66 * R) ^ 2 * (1 / P64 - 1 / T) ≤ (66 * R) ^ 2 * (1 / P64) :=
        mul_le_mul_of_nonneg_left hsub hcoef
      _ = (66 * R) ^ 2 / P64 := by ring
  have hneg_int : (∫ t in Set.Icc (-T) (-P64), f t) ≤ (66 * R) ^ 2 / P64 := by
    have hIcc_eq : (∫ t in Set.Icc (-T) (-P64), f t) = ∫ t in (-T)..(-P64), f t := by
      have hle : -T ≤ -P64 := by linarith
      rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq]
    have hcomp := intervalIntegral.integral_comp_neg (a := P64) (b := T) (f := f)
    have hfun : (fun u : ℝ => f (-u)) = f := funext hfeven
    rw [← hcomp, hfun, ← hIcc_pos_eq]
    exact hpos_int
  calc
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
        = ∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64), f t := by
          rfl
    _ ≤ (∫ t in Set.Icc P64 T, f t) + (∫ t in Set.Icc (-T) (-P64), f t) := hIle
    _ ≤ (66 * R) ^ 2 / P64 + (66 * R) ^ 2 / P64 := add_le_add hpos_int hneg_int
    _ = 2 * (66 * R) ^ 2 / P64 := by ring

set_option maxHeartbeats 2000000

/-- LEAF: MEDIUM. P0088 page 5 hypothesis A2.2 and page 15, semiprime model.
Recover the product window by Fourier inversion in the log of the product.
The logarithmic cost fits in the fourth moment saving.
Remove the diagonal of the squared prime polynomial and bound the model by
summation against its smooth kernel. A product-window smoothing on the
relative scale P to the minus 16 has a negligible mean square cost by
the finite mean value theorem. -/
theorem leaf_centered_middle (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) →
          (∫ t in Icc (-T) T \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            centeredSpectrum X B ε χ t) ≤ Y * P ^ (-4 : ℤ) := by
  classical
  have hPe : ∀ᶠ X : ℝ in atTop, (1000 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop _hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (1000 : ℝ))
  have hXbig : ∀ᶠ X : ℝ in atTop, (10000 : ℝ) ≤ X :=
    Filter.eventually_ge_atTop (10000 : ℝ)
  have hlog8 : ∀ᶠ X : ℝ in atTop, (8 : ℝ) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (8 : ℝ))
  have hP64Y : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤ (windowY X ε) ^ (1 / 8 : ℝ) := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (64 * B)
      (by norm_num : (0 : ℝ) < 7 / 96)).bound one_pos
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hval : (Real.log X) ^ (64 * B : ℝ) ≤ X ^ (7 / 96 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
      exact h
    have hP64eq : (Real.log X ^ B) ^ (64 : ℕ) = (Real.log X) ^ (64 * B : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, Nat.cast_ofNat, mul_comm B]
    have hpow_le : X ^ (7 / 96 : ℝ) ≤ (windowY X ε) ^ (1 / 8 : ℝ) := by
      rw [windowY, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [_hε]
    rw [hP64eq]
    exact hval.trans hpow_le
  have hP64R : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤ Real.sqrt (windowY X ε) / 100000 := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (64 * B)
      (by norm_num : (0 : ℝ) < 7 / 48)).bound
      (by norm_num : (0 : ℝ) < 1 / 100000)
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hval : (Real.log X) ^ (64 * B : ℝ) ≤ (1 / 100000) * X ^ (7 / 48 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
      exact h
    have hP64eq : (Real.log X ^ B) ^ (64 : ℕ) = (Real.log X) ^ (64 * B : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, Nat.cast_ofNat, mul_comm B]
    have hpow_le : X ^ (7 / 48 : ℝ) ≤ Real.sqrt (windowY X ε) := by
      rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [_hε]
    rw [hP64eq]
    calc
      (Real.log X) ^ (64 * B : ℝ) ≤ (1 / 100000) * X ^ (7 / 48 : ℝ) := hval
      _ ≤ (1 / 100000) * Real.sqrt (windowY X ε) := by gcongr
      _ = Real.sqrt (windowY X ε) / 100000 := by ring
  filter_upwards [blockSquareWidth_eventually B ε _hB _hε, hPe, hXbig, hlog8,
    hP64Y, hP64R] with X hbsw hPeX hXbigX hlog8X hP64YX hP64RX
  obtain ⟨hX3, hP4bound, _⟩ := hbsw
  dsimp only
  intro q hq hqP χ hχPrim hfourth
  set Y : ℝ := windowY X ε with hYdef
  set P : ℝ := Real.log X ^ B with hPdef
  set T : ℝ := highCutoff Y P with hTdef
  set R : ℝ := Real.sqrt Y with hRdef
  set zval : ℝ := Task506b.z0 X B ε with hzdef
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1000 : 1000 ≤ P := by simpa [P] using hPeX
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP2 : 2 ≤ P := by linarith
  have hP4ge2 : (2 : ℝ) ≤ P ^ 4 := by
    have h1 : P ^ 1 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num : (1 : ℕ) ≤ 4)
    rw [pow_one] at h1
    linarith
  have hYeq : Y = X ^ (7 / 12 + ε / 2 : ℝ) := by
    rw [hYdef]
    rfl
  have hYpos : 0 < Y := by
    rw [hYeq]
    exact Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith [_hε])
  have hY16 : 16 ≤ Y := by
    have h1 : X ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hYeq]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have hεpos := _hε
      nlinarith only [hεpos]
    have h2 : X ^ (1 / 2 : ℝ) = Real.sqrt X := by rw [Real.sqrt_eq_rpow]
    have hsqrt100 : (100 : ℝ) ≤ Real.sqrt X := by
      have h := Real.sqrt_le_sqrt hXbigX
      have h100 : Real.sqrt (10000 : ℝ) = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [h, h100]
    linarith
  have hRpos : 0 < R := by rw [hRdef]; exact Real.sqrt_pos.mpr hYpos
  have hR1 : 1 ≤ R := by rw [hRdef]; exact Real.one_le_sqrt.mpr hY1
  have hR4 : 4 ≤ R := by
    rw [hRdef]
    have h := Real.sqrt_le_sqrt hY16
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h, h16]
  have hRbase : R = Y ^ (1 / 2 : ℝ) := by rw [hRdef, Real.sqrt_eq_rpow]
  have hYquarter_sq : Y ^ (1 / 2 : ℝ) = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    norm_num
  have hR_P4 : R * P ^ 4 = (Y ^ (1 / 4 : ℝ) * P ^ 2) ^ 2 := by
    rw [hRbase, hYquarter_sq]
    ring
  have hTeq : T = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    rw [hTdef]
    unfold highCutoff
    rw [Real.sqrt_eq_rpow]
    have hden : Y ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    field_simp [hden]
    rw [← Real.rpow_add hYpos]
    norm_num
  have hTpos : 0 < T := by
    rw [hTeq]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (pow_pos hP0 2)
  have hP64YX : P ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    simpa [P] using hP64YX
  have hP64RX' : P ^ (64 : ℕ) ≤ R / 100000 := by
    simpa [P, R, Y] using hP64RX
  have hP64pos : 0 < P ^ (64 : ℕ) := pow_pos hP0 64
  have hP64leT : P ^ (64 : ℕ) ≤ T := by
    refine le_trans hP64YX ?_
    rw [hTeq]
    have hYpow : Y ^ (1 / 8 : ℝ) ≤ Y ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hP2ge : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    calc
      Y ^ (1 / 8 : ℝ) ≤ Y ^ (3 / 8 : ℝ) := hYpow
      _ = Y ^ (3 / 8 : ℝ) * 1 := by ring
      _ ≤ Y ^ (3 / 8 : ℝ) * P ^ 2 :=
        mul_le_mul_of_nonneg_left hP2ge (Real.rpow_nonneg hYpos.le _)
  have hTleR : T ≤ R := by
    have hP2_le_P64 : P ^ 2 ≤ P ^ (64 : ℕ) :=
      pow_le_pow_right₀ hP1 (by norm_num : 2 ≤ 64)
    have hP2_le_Y8 : P ^ 2 ≤ Y ^ (1 / 8 : ℝ) := le_trans hP2_le_P64 hP64YX
    calc
      T = Y ^ (3 / 8 : ℝ) * P ^ 2 := hTeq
      _ ≤ Y ^ (3 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hP2_le_Y8 (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
      _ = R := by rw [hRdef, Real.sqrt_eq_rpow]
  have hT_le_R1000 : T ≤ R / 1000 := by
    have hP62 : (1000 : ℝ) ≤ P ^ 62 := by
      have h1 : P ^ 1 ≤ P ^ 62 := pow_le_pow_right₀ hP1 (by norm_num : (1 : ℕ) ≤ 62)
      rw [pow_one] at h1
      linarith
    have h1000P2 : 1000 * P ^ 2 ≤ P ^ (64 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right hP62 (pow_pos hP0 2).le
      have heq : P ^ 62 * P ^ 2 = P ^ (64 : ℕ) := by
        rw [← pow_add]
      nlinarith only [h, heq]
    have hP2_le_Y8_div : P ^ 2 ≤ Y ^ (1 / 8 : ℝ) / 1000 := by
      have h1000pos : (0 : ℝ) < 1000 := by norm_num
      rw [le_div_iff₀ h1000pos]
      have hmul : P ^ 2 * 1000 = 1000 * P ^ 2 := by ring
      rw [hmul]
      exact le_trans h1000P2 hP64YX
    calc
      T = Y ^ (3 / 8 : ℝ) * P ^ 2 := hTeq
      _ ≤ Y ^ (3 / 8 : ℝ) * (Y ^ (1 / 8 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hP2_le_Y8_div (Real.rpow_nonneg hYpos.le _)
      _ = (Y ^ (3 / 8 : ℝ) * Y ^ (1 / 8 : ℝ)) / 1000 := by ring
      _ = Y ^ (1 / 2 : ℝ) / 1000 := by rw [← Real.rpow_add hYpos]; norm_num
      _ = R / 1000 := by rw [hRdef, Real.sqrt_eq_rpow]
  have hP8_le_R100000 : P ^ 8 ≤ R / 100000 := by
    have hP8_le_P64 : P ^ 8 ≤ P ^ (64 : ℕ) :=
      pow_le_pow_right₀ hP1 (by norm_num : 8 ≤ 64)
    exact le_trans hP8_le_P64 hP64RX'
  set U : ℝ := P ^ (32 : ℕ) with hUdef
  have hUpos : 0 < U := pow_pos hP0 32
  have hU1 : 1 ≤ U := one_le_pow₀ hP1
  have hU2 : 2 ≤ U := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 32
    norm_num at h
    rw [hUdef]
    linarith
  have hP64eq_UU : P ^ (64 : ℕ) = U * U := by rw [hUdef]; ring
  have hU_le_half : U ≤ P ^ (64 : ℕ) / 2 := by
    rw [hP64eq_UU]
    nlinarith only [hU2]
  have hU_le_T : U ≤ T := by linarith [hU_le_half, hP64leT, hTpos]
  set N : ℕ := ⌊R * P ^ 4⌋₊ with hNdef
  have hRP4ge : R + 2 ≤ R * P ^ 4 := by
    have h1 : R * 2 ≤ R * P ^ 4 := mul_le_mul_of_nonneg_left hP4ge2 hRpos.le
    linarith
  have hRN : R + 1 ≤ (N : ℝ) := by
    have hlt : R * P ^ 4 < (N : ℝ) + 1 := Nat.lt_floor_add_one (R * P ^ 4)
    linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith [hRN, hR4]
    exact_mod_cast this
  have hN_le_RP4 : (N : ℝ) ≤ R * P ^ 4 :=
    Nat.floor_le (by positivity)
  have hcardIccN : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]; omega
  have hP4Y : P ^ 4 ≤ Y ^ (1 / 20 : ℝ) := by simpa [P, Y] using hP4bound
  have hlogP4le : 4 * Real.log P ≤ (1 / 20 : ℝ) * Real.log Y := by
    have h := Real.log_le_log (pow_pos hP0 4) hP4Y
    rw [Real.log_pow, Real.log_rpow hYpos] at h
    simpa [mul_comm] using h
  have hlogY_eq : Real.log Y = (7 / 12 + ε / 2) * Real.log X := by
    rw [hYeq, Real.log_rpow hXpos]
  have hlogY_ge : (14 / 3 : ℝ) ≤ Real.log Y := by
    rw [hlogY_eq]
    have hεpos := _hε
    nlinarith only [hlog8X, hεpos]
  have hlogz_eq : Real.log zval = (1 / 4 : ℝ) * Real.log Y - 2 * Real.log P := by
    have hz_eq : zval = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      rw [hzdef, hYdef, hPdef]
      unfold Task506b.z0 Task506b.Y windowY
      rfl
    rw [hz_eq]
    have hYqne : Y ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    have hPzne : P ^ (-2 : ℤ) ≠ 0 := (zpow_pos hP0 (-2)).ne'
    rw [Real.log_mul hYqne hPzne, Real.log_rpow hYpos, Real.log_zpow]
    norm_num
    ring
  have hlogz_ge1 : 1 ≤ Real.log zval := by
    have h2LP : 2 * Real.log P ≤ (1 / 40 : ℝ) * Real.log Y := by linarith [hlogP4le]
    have h9 : (1 : ℝ) ≤ (9 / 40 : ℝ) * Real.log Y := by nlinarith only [hlogY_ge]
    have hval : (9 / 40 : ℝ) * Real.log Y ≤ Real.log zval := by
      rw [hlogz_eq]; linarith
    linarith
  have hz_eq : zval = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [hzdef, hYdef, hPdef]
    unfold Task506b.z0 Task506b.Y windowY
    rfl
  have hzpos : 0 < zval := by
    rw [hz_eq]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hP0 (-2))
  have hzexp : Real.exp 1 ≤ zval := by
    have h := Real.exp_le_exp.mpr hlogz_ge1
    rwa [Real.exp_log hzpos] at h
  have hRz : R / zval = Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    rw [hRbase, hYquarter_sq, hz_eq]
    have hYqpos : Y ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    have hP2ne : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0.ne'
    have hPzval : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [hPzval]
    field_simp [hYqpos, hP2ne]
  have hMdiv' : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
    have hRw : Real.sqrt (windowY X ε) = R := by rw [hRdef]
    rw [hRw]
    have hzz : Task506b.z0 X B ε = zval := by rw [hzdef]
    rw [hzz, hRz]
  have hz_sq : zval ^ 2 = R / P ^ 4 := by
    have hYsq : (Y ^ (1 / 4 : ℝ)) ^ 2 = R := by
      rw [hRbase, ← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hPneg : (P ^ (-2 : ℤ)) ^ 2 = (P ^ 4)⁻¹ := by
      have hval : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
      rw [hval, ← inv_pow]
      congr 1
      ring
    rw [hz_eq, mul_pow, hYsq, hPneg]
    rw [div_eq_mul_inv]
  have hχm : χ = 1 → ∀ m : ℕ, χ m = 1 := by
    intro h1 m
    haveI : NeZero q := ⟨by omega⟩
    have hq1 : q = 1 := by
      have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
      have hprim := (DirichletCharacter.isPrimitive_def χ).mp hχPrim
      linarith
    subst q
    have hχone : χ = 1 := DirichletCharacter.level_one χ
    rw [hχone]
    exact MulChar.one_apply (isUnit_of_subsingleton ((m : ℕ) : ZMod 1))
  let Sset : Finset ℕ := squareWindow Y
  let Fset : Finset ℕ := factorSupport R zval
  have hFp : ∀ p ∈ Fset, p.Prime := by
    intro p hp
    have hp' := hp
    simp only [Fset, factorSupport, Finset.mem_filter] at hp'
    exact hp'.2.1
  have hF_data : ∀ p ∈ Fset, p.Prime ∧ zval ≤ (p : ℝ) ∧ (p : ℝ) ≤ R / zval := by
    intro p hp
    have hp' := hp
    simp only [Fset, factorSupport, Finset.mem_filter] at hp'
    exact ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
  have hFprod_bound : ∀ p ∈ Fset, (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    intro p hp
    have h := (hF_data p hp).2.2
    rwa [hRz] at h
  have hFpos : ∀ p ∈ Fset, 0 < p := fun p hp => (hFp p hp).pos
  have hF_goods : ∀ p ∈ Fset, ∀ r ∈ Fset, 1 ≤ p * r ∧ p * r ≤ N := by
    intro p hp r hr
    have hppos : 0 < p := hFpos p hp
    have hrpos : 0 < r := hFpos r hr
    have hlow : 1 ≤ p * r := by
      have : 0 < p * r := Nat.mul_pos hppos hrpos
      omega
    have hple := hFprod_bound p hp
    have hrle := hFprod_bound r hr
    have hprod_real : ((p * r : ℕ) : ℝ) ≤ R * P ^ 4 := by
      rw [Nat.cast_mul]
      calc
        (p : ℝ) * (r : ℝ) ≤ (Y ^ (1 / 4 : ℝ) * P ^ 2) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
          mul_le_mul hple hrle (by positivity) (by positivity)
        _ = R * P ^ 4 := by rw [hR_P4]; ring
    have hup : p * r ≤ N := Nat.le_floor hprod_real
    exact ⟨hlow, hup⟩
  have hFcard : (Fset.card : ℝ) ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    have hsub : Fset ⊆ Finset.range (⌊R / zval⌋₊ + 1) := by
      intro p hp
      have hp' := hp
      simp only [Fset, factorSupport, Finset.mem_filter] at hp'
      exact hp'.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hfloor : (⌊R / zval⌋₊ : ℝ) ≤ R / zval :=
      Nat.floor_le (div_nonneg hRpos.le hzpos.le)
    have hcast : (Fset.card : ℝ) ≤ (⌊R / zval⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    rw [hRz] at hfloor
    have hgeom : 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
      have hYq1 : 1 ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
      have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 :=
          mul_le_mul hYq1 hP21 (by norm_num) (le_trans zero_le_one hYq1)
    rw [hRz] at hcast
    linarith only [hcast, hfloor, hgeom]
  have hne : (squareWindow Y).Nonempty := squareWindow_nonempty_k7q2 hR4
  set a : ℕ := (squareWindow Y).min' hne with hadef
  set b : ℕ := (squareWindow Y).max' hne with hbdef
  have hS_eq' : squareWindow Y = Finset.Icc a b := by
    have h := squareWindow_eq_Icc_k7q2 hR4
    simpa [a, b] using h
  have ha_mem : a ∈ squareWindow Y := by
    have h : a = (squareWindow Y).min' hne := by rw [hadef]
    -- actually hadef : a = min'
    rw [hadef]
    exact Finset.min'_mem (squareWindow Y) hne
  have hb_mem : b ∈ squareWindow Y := by
    rw [hbdef]
    exact Finset.max'_mem (squareWindow Y) hne
  have ha_ge_half : R / 2 ≤ (a : ℝ) := by
    have h := ha_mem
    simp only [squareWindow, Finset.mem_filter] at h
    simpa [← hRdef] using h.2.1
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith [ha_ge_half, hR4]
    exact_mod_cast h2
  have hba : a ≤ b := by
    rw [hadef, hbdef]
    exact Finset.min'_le (squareWindow Y) b (Finset.max'_mem _ _)
  have hsmallT : T ≤ (2 / 3) * ((a : ℝ) - 1) := by
    have hmin_ge : R / 2 ≤ (a : ℝ) := ha_ge_half
    have h1 : R / 4 ≤ (a : ℝ) - 1 := by nlinarith only [hR4, hmin_ge]
    have h2 : (2 / 3) * (R / 4) ≤ (2 / 3) * ((a : ℝ) - 1) := by nlinarith only [h1]
    nlinarith only [hT_le_R1000, hR4, h2]
  have hza : zval ^ 2 ≤ (a : ℝ) := by
    rw [hz_sq]
    have hdiv : R / P ^ 4 ≤ R / 2 := by
      rw [div_le_div_iff₀ (pow_pos hP0 4) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hP4ge2, hRpos]
    linarith [hdiv, ha_ge_half]
  have hlb : Real.log (b : ℝ) ≤ (5 / 2) * Real.log zval := by
    have hb_lt_Rreal : (b : ℝ) < R := by
      have h := hb_mem
      simp only [squareWindow, Finset.mem_filter] at h
      simpa [← hRdef] using h.2.2
    have hbpos : 0 < (b : ℝ) := by
      have : 2 ≤ b := le_trans ha2 hba
      exact_mod_cast (by omega : 0 < b)
    have hlogb_le : Real.log (b : ℝ) ≤ Real.log R := Real.log_le_log hbpos (le_of_lt hb_lt_Rreal)
    have hlogR_eq : Real.log R = (1 / 2 : ℝ) * Real.log Y := by
      rw [hRbase, Real.log_rpow hYpos]
    have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg hY1
    have hkey : Real.log R ≤ (5 / 2) * Real.log zval := by
      rw [hlogR_eq, hlogz_eq]
      linarith [hlogP4le, hlogY_nonneg]
    exact le_trans hlogb_le hkey
  let wfun : ℕ → ℝ := fun m => f2Weight zval (m : ℝ) - 1 / Real.log (m : ℝ)
  have hwprops := model_weight_props_k7q2 (z0 := zval) (a := a) (b := b) hzexp ha2 hza hlb
  have hw0S : ∀ m ∈ squareWindow Y, 0 ≤ wfun m := by
    intro m hm
    apply hwprops.1 m
    simpa [hS_eq'] using hm
  have hw2S : ∀ m ∈ squareWindow Y, wfun m ≤ 2 := by
    intro m hm
    apply hwprops.2.1 m
    simpa [hS_eq'] using hm
  have hwmonoS : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → wfun m ≤ wfun l := by
    intro m hm l hl hml
    apply hwprops.2.2 m _ l _ hml
    · simpa [hS_eq'] using hm
    · simpa [hS_eq'] using hl
  have hModel_bound := model_weighted_poly_energy_k7q2 Y T (P ^ (64 : ℕ)) wfun
    hR4 hTpos hP64pos hP64leT hTleR hsmallT hw0S hw2S hwmonoS
  have hhab_ab : Real.log (R / 2) < Real.log R := by
    have hR2pos : 0 < R / 2 := by linarith
    exact Real.log_lt_log hR2pos (by linarith)
  have hwidth_ab : Real.log R - Real.log (R / 2) ≤ 1 := by
    have hR2pos : 0 < R / 2 := by linarith
    have hdiv : Real.log R - Real.log (R / 2) = Real.log 2 := by
      rw [← Real.log_div hRpos.ne' hR2pos.ne']
      congr 1
      field_simp [hRpos.ne']
    rw [hdiv]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hdecomp_t : ∀ t : ℝ, centeredSpectrum X B ε χ t =
      ‖(∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
        else 0)‖ ^ 2 := by
    intro t
    have hP1' : 1 ≤ Real.log X ^ B := by simpa [P] using hP1
    have hY1' : 1 ≤ windowY X ε := by simpa [Y] using hY1
    have hzpos' : 0 < Task506b.z0 X B ε := by simpa [zval] using hzpos
    have hL := logPoly_centered_decomp_k7q2 X B ε χ t hP1' hY1' hzpos' hMdiv' hχm
    have hL' : logPolynomial (squareWindow (windowY X ε)) (centeredCoefficient X B ε χ) t =
        (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
        else 0) := by
      simpa [Fset, Sset, wfun, zval, R, Y, P] using hL
    unfold centeredSpectrum
    rw [hL']
  let Wfun : ℝ → ℝ := fun y =>
    ∫ x in Real.log (R / 2)..Real.log R, U * fej (U * (y - x))
  let Kfun : ℝ → ℂ := fun s =>
    ((1 - |s| / U : ℝ) : ℂ) *
      (∫ x in Real.log (R / 2)..Real.log R, LeanLab.PNTPort.LargeSieve.e (-(s * x)))
  let Fsm : ℝ → ℂ := fun t =>
    ∫ s in (-U)..U, Kfun s * (logPolynomial Fset (fun p => χ p) (t + s)) ^ 2
  let Rfun : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
      (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  let Usm : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
      (χ p * χ r * ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ)) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  let Dsm : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, (χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)) *
      LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)
  let Mfun : ℝ → ℂ := fun t =>
    ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
  let Efun : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
      (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
        (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  have hWprop : ∀ y : ℝ, 0 ≤ Wfun y ∧ Wfun y ≤ 1 := by
    intro y
    have h := W_approx_x4f9 U (Real.log (R / 2)) (Real.log R) y hU1 hhab_ab hwidth_ab
    exact ⟨by simpa [Wfun] using h.1, by simpa [Wfun] using h.2.1⟩
  have hFsm_smooth : ∀ t : ℝ, Fsm t =
      ∑ p ∈ Fset, ∑ r ∈ Fset,
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) *
          ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro t
    have h := smooth_square_expand_x4f9 (U := U) (a := Real.log (R / 2)) (b := Real.log R)
      (t := t) hUpos (le_of_lt hhab_ab) Fset (fun p => χ p) hFpos
    simpa [Fsm, Kfun, Wfun] using h
  have hFsm_split : ∀ t : ℝ, Fsm t = Dsm t + 2 * Usm t := by
    intro t
    let g : ℕ → ℕ → ℂ := fun p r =>
      χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) *
        ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ)
    have hsym : ∀ p ∈ Fset, ∀ r ∈ Fset, g p r = g r p := by
      intro p hp r hr
      dsimp [g]
      have hpr : ((p * r : ℕ) : ℝ) = ((r * p : ℕ) : ℝ) := by rw [Nat.mul_comm]
      rw [hpr]
      ring
    have h := double_sum_split_k7q2 Fset g hsym
    have hL : Fsm t = ∑ p ∈ Fset, ∑ r ∈ Fset, g p r := by
      simpa [g] using hFsm_smooth t
    rw [hL]
    have hg : (∑ p ∈ Fset, g p p) = Dsm t := by
      dsimp [Dsm, g]; apply Finset.sum_congr rfl; intro p hp; ring
    have hu : (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r), g p r) = Usm t := by
      dsimp [Usm, g]; apply Finset.sum_congr rfl; intro p hp
      apply Finset.sum_congr rfl; intro r hr; ring
    rw [h, hg, hu]
  have hUR : ∀ t : ℝ, Usm t - Rfun t = Efun t := by
    intro t
    have hinnerR : ∀ p : ℕ,
        (∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
            (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) =
        ∑ r ∈ Fset.filter (fun r => p < r),
            (if p * r ∈ Sset then
              (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) else 0) := by
      intro p
      have hfilt : Fset.filter (fun r => p < r ∧ p * r ∈ Sset) =
          (Fset.filter (fun r => p < r)).filter (fun r => p * r ∈ Sset) := by
        ext r; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
    dsimp [Usm, Rfun, Efun]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hinnerR p, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hmem : p * r ∈ Sset
    · simp only [if_pos hmem]
      push_cast
      ring
    · simp only [if_neg hmem]
      push_cast
      ring
  have h2R : ∀ t : ℝ, 2 * Rfun t = Fsm t - Dsm t - 2 * Efun t := by
    intro t
    have hs := hFsm_split t
    have hu := hUR t
    calc
      2 * Rfun t = 2 * (Usm t - Efun t) := by
        rw [show Rfun t = Usm t - Efun t by rw [← hu]; ring]
      _ = 2 * Usm t - 2 * Efun t := by ring
      _ = (Fsm t - Dsm t) - 2 * Efun t := by rw [hs]; ring
  have hfourth' : (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial Fset (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
    simpa [Fset, zval, R] using hfourth
  have hFsm_cont : Continuous Fsm := by
    have h := continuous_smooth_projection_k7q2 (F := Fset) (c := fun p => χ p)
      (a := Real.log (R / 2)) (b := Real.log R) (U := U) hUpos (le_of_lt hhab_ab)
    simpa [Fsm, Kfun] using h
  have hDsm_cont : Continuous Dsm := by
    dsimp [Dsm]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hEfun_cont : Continuous Efun := by
    dsimp [Efun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hRfun_cont : Continuous Rfun := by
    dsimp [Rfun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hMfun_cont : Continuous Mfun := by
    have h := continuous_logPolynomial_norm_sq_k7q2 Sset (fun m => ((wfun m : ℝ) : ℂ))
    have heq : Mfun = fun t => logPolynomial Sset (fun m => ((wfun m : ℝ) : ℂ)) t := by
      funext t; rfl
    -- only need continuity of Mfun itself, easier:
    dsimp [Mfun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hcent_cont : Continuous (fun t : ℝ => centeredSpectrum X B ε χ t) := by
    have h := continuous_logPolynomial_norm_sq_k7q2 (squareWindow (windowY X ε))
      (centeredCoefficient X B ε χ)
    simpa [centeredSpectrum] using h
  let Iset : Set ℝ := Set.Icc (-T) T \ Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hI_meas : MeasurableSet Iset := measurableSet_Icc.diff measurableSet_Icc
  have hI_sub : Iset ⊆ Set.Icc (-T) T := Set.diff_subset
  have hband_pos : Set.Icc (P ^ (64 : ℕ) - U) (T + U) ⊆
      {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have htpos : 0 < t := by linarith [ht1, hU_le_half, hP64pos]
    have htabs : |t| = t := abs_of_pos htpos
    refine ⟨?_, ?_⟩
    · rw [htabs]; linarith [ht1, hU_le_half]
    · rw [htabs]; linarith [ht2, hU_le_T]
  have hband_neg : Set.Icc (-T - U) (-(P ^ (64 : ℕ)) + U) ⊆
      {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have htneg : t < 0 := by linarith [ht2, hU_le_half, hP64pos]
    have htabs : |t| = -t := abs_of_neg htneg
    refine ⟨?_, ?_⟩
    · rw [htabs]; linarith [ht2, hU_le_half]
    · rw [htabs]; linarith [ht1, hU_le_T]
  have hFpos_int := smooth_projection_interval_le_k7q2
    (A := P ^ (64 : ℕ)) (B := T) (T := T) (P64 := P ^ (64 : ℕ)) (U := U)
    (a := Real.log (R / 2)) (b := Real.log R)
    (Cfourth := Y * P ^ (-12 : ℤ)) (F := Fset) (c := fun p => χ p)
    hUpos hU1 hP64leT (le_of_lt hhab_ab) hwidth_ab hTpos.le hband_pos hfourth'
  have hFneg_int := smooth_projection_interval_le_k7q2
    (A := -T) (B := -(P ^ (64 : ℕ))) (T := T) (P64 := P ^ (64 : ℕ)) (U := U)
    (a := Real.log (R / 2)) (b := Real.log R)
    (Cfourth := Y * P ^ (-12 : ℤ)) (F := Fset) (c := fun p => χ p)
    hUpos hU1 (by linarith) (le_of_lt hhab_ab) hwidth_ab hTpos.le hband_neg hfourth'
  have hIcc_pos_F : (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) =
      ∫ t in (P ^ (64 : ℕ))..T, ‖Fsm t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hP64leT, integral_Icc_eq_integral_Ioc]
  have hIcc_neg_F : (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) =
      ∫ t in (-T)..(-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2 := by
    have hle : -T ≤ -(P ^ (64 : ℕ)) := by linarith only [hP64leT]
    rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
  have hFposSet : (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) ≤
      (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) := by
    rw [hIcc_pos_F]
    simpa only [Fsm, Kfun] using hFpos_int
  have hFnegSet : (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) ≤
      (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) := by
    rw [hIcc_neg_F]
    simpa only [Fsm, Kfun] using hFneg_int
  have hFf_cont : Continuous (fun t : ℝ => ‖Fsm t‖ ^ 2) := (hFsm_cont.norm).pow 2
  have hFsm_I_le := setIntegral_abs_band_le_two_k7q2 hP64pos hP64leT hFf_cont
    (fun t => sq_nonneg _)
  let AF : ℝ := 2 * ((2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)))
  have hFsm_I : (∫ t in Iset, ‖Fsm t‖ ^ 2) ≤ AF := by
    calc
      (∫ t in Iset, ‖Fsm t‖ ^ 2)
          ≤ (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) +
            (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) := hFsm_I_le
      _ ≤ (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) +
            (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) :=
          add_le_add hFposSet hFnegSet
      _ = AF := by dsimp [AF]; ring
  have hD_coeff_norm : ∀ p ∈ Fset,
      ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2 ≤ 1 := by
    intro p hp
    have hχp : ‖χ p‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hWp : |Wfun (Real.log ((p * p : ℕ) : ℝ))| ≤ 1 := by
      have hw := hWprop (Real.log ((p * p : ℕ) : ℝ))
      rw [abs_of_nonneg hw.1]
      exact hw.2
    have hnorm : ‖χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)‖ =
        ‖χ p‖ * ‖χ p‖ * |Wfun (Real.log ((p * p : ℕ) : ℝ))| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod : ‖χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hnorm]
      have hχ2 : ‖χ p‖ * ‖χ p‖ ≤ 1 := by
        have h := mul_le_mul hχp hχp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      calc
        ‖χ p‖ * ‖χ p‖ * |Wfun (Real.log ((p * p : ℕ) : ℝ))|
            ≤ 1 * 1 := mul_le_mul hχ2 hWp (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    nlinarith only [hprod, norm_nonneg (χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))]
  have hD_A : (∑ p ∈ Fset,
      ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2)
      ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    calc
      (∑ p ∈ Fset,
        ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2)
          ≤ ∑ p ∈ Fset, (1 : ℝ) := Finset.sum_le_sum hD_coeff_norm
      _ = (Fset.card : ℝ) := by simp
      _ ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hFcard
  have hD_int_Icc : (∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2) ≤
      8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
    let aD : ℕ → ℂ := fun p =>
      χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)
    have hinjD : Set.InjOn (fun p : ℕ => p * p) (Fset : Set ℕ) := by
      intro x hx y hy hxy
      have hxy2 : x ^ 2 = y ^ 2 := by simpa [pow_two] using hxy
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hxy2
    have hfD : ∀ p ∈ Fset, 1 ≤ p * p ∧ p * p ≤ N := by
      intro p hp
      exact hF_goods p hp p hp
    have henergy := logPoly_energy_inj_x4f9 Fset (fun p => p * p) hinjD aD N hNpos hfD T hTpos.le
    have hDsm_eq : ∀ t : ℝ, Dsm t =
        ∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t) := by
      intro t
      dsimp [Dsm, aD]
    have hIntEq :
        (∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2) =
        ∫ t in Set.Icc (-T) T,
          ‖∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
    rw [hIntEq]
    have hTleN : T ≤ (N : ℝ) := by linarith [hP64leT, hRN, hTleR]
    have hfac : 2 * (T + (N : ℝ)) ≤ 4 * (N : ℝ) := by linarith
    have hfac_nonneg : 0 ≤ 2 * (T + (N : ℝ)) := by linarith [hTpos, hRN, hR4]
    have hsumA : (∑ p ∈ Fset, ‖aD p‖ ^ 2) ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hD_A
    calc
      (∫ t in Set.Icc (-T) T,
          ‖∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)‖ ^ 2)
          ≤ 2 * (T + (N : ℝ)) * (∑ p ∈ Fset, ‖aD p‖ ^ 2) := henergy
      _ ≤ 4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := by
          apply mul_le_mul hfac hsumA (by positivity) (by positivity)
      _ = 4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := rfl
      _ ≤ 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
          have hNle := hN_le_RP4
          have hR4pos : 0 ≤ R := hRpos.le
          have hYqpos : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hYpos.le _
          have hP6pos : 0 ≤ P ^ 6 := pow_nonneg hP0.le 6
          calc
            4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2))
                ≤ 4 * (R * P ^ 4) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := by gcongr
            _ = 8 * (R * Y ^ (1 / 4 : ℝ)) * P ^ 6 := by ring
            _ = 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
                congr 2
                rw [hRbase, ← Real.rpow_add hYpos]
                norm_num
  have hDsm_I : (∫ t in Iset, ‖Dsm t‖ ^ 2) ≤ 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
    have hcont : Continuous (fun t : ℝ => ‖Dsm t‖ ^ 2) := (hDsm_cont.norm).pow 2
    have hIntIcc : IntegrableOn (fun t : ℝ => ‖Dsm t‖ ^ 2) (Set.Icc (-T) T) :=
      hcont.integrableOn_Icc
    have hle : (∫ t in Iset, ‖Dsm t‖ ^ 2) ≤ ∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2 :=
      setIntegral_mono_set hIntIcc
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall fun t ht => hI_sub ht)
    exact hle.trans hD_int_Icc
  let Qlt : Finset (ℕ × ℕ) := (Fset.product Fset).filter (fun x => x.1 < x.2)
  let aE : ℕ × ℕ → ℂ := fun x =>
    χ x.1 * χ x.2 * (((Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
      (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)
  have hinjE : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (Qlt : Set (ℕ × ℕ)) := by
    simpa [Qlt] using pair_prod_injOn_x4f9 hFp
  have hfE : ∀ x ∈ Qlt, 1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ N := by
    intro x hx
    have hx' := hx
    simp only [Qlt, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx'
    exact hF_goods x.1 hx'.1.1 x.2 hx'.1.2
  have hEpoly : ∀ t : ℝ, Efun t =
      ∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    intro t
    dsimp [Efun, Qlt, aE]
    have h1 : (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
        (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
          (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) =
        ∑ p ∈ Fset, ∑ r ∈ Fset, if p < r then
          (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
            (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
            LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_filter]
    rw [h1]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
  have hdelta_Icc : (∑ m ∈ Finset.Icc 1 N,
      (if ((m : ℝ) = R) then (1 : ℝ) else 0) ^ 2) ≤ 1 := by
    have hsq : ∀ m : ℕ, (if ((m : ℝ) = R) then (1 : ℝ) else 0) ^ 2 =
        if ((m : ℝ) = R) then (1 : ℝ) else 0 := by
      intro m; split_ifs <;> norm_num
    simp_rw [hsq]
    have hrewrite : (∑ m ∈ Finset.Icc 1 N, if ((m : ℝ) = R) then (1 : ℝ) else 0) =
        (((Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℝ) = R))).card : ℝ) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrewrite]
    have hcard1 : ((Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℝ) = R))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' : ((x : ℝ) = R) := (Finset.mem_filter.mp hx).2
      have hy' : ((y : ℝ) = R) := (Finset.mem_filter.mp hy).2
      have : (x : ℝ) = (y : ℝ) := by rw [hx', hy']
      exact_mod_cast this
    exact_mod_cast hcard1
  have hAE : (∑ x ∈ Qlt, ‖aE x‖ ^ 2) ≤
      128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2 := by
    let closedErr : ℕ → ℝ := fun m =>
      Wfun (Real.log (m : ℝ)) -
        (if Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
            Real.log (m : ℝ) ≤ Real.log R then (1 : ℝ) else 0)
    let delta : ℕ → ℝ := fun m => if ((m : ℝ) = R) then (1 : ℝ) else 0
    have hcoeff_le : ∀ x ∈ Qlt, ‖aE x‖ ^ 2 ≤
        2 * (closedErr (x.1 * x.2)) ^ 2 + 2 * (delta (x.1 * x.2)) ^ 2 := by
      intro x hx
      have hxgood := hfE x hx
      have hm1 : 1 ≤ x.1 * x.2 := hxgood.1
      have hχp : ‖χ x.1‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hχr : ‖χ x.2‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hind := squareWindow_indicator_closed_k7q2 hR1 (m := x.1 * x.2) hm1
      have hreal : Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
          (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0) =
          closedErr (x.1 * x.2) + delta (x.1 * x.2) := by
        dsimp [closedErr, delta, Sset]
        rw [hind]
        ring
      have hnormχ : ‖χ x.1 * χ x.2‖ ≤ 1 := by
        rw [norm_mul]
        have hχ2 : ‖χ x.1‖ * ‖χ x.2‖ ≤ 1 := by
          nlinarith only [hχp, hχr, norm_nonneg (χ x.1), norm_nonneg (χ x.2)]
        exact hχ2
      have hnorm : ‖aE x‖ ^ 2 =
          ‖χ x.1 * χ x.2‖ ^ 2 *
            (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
              (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := by
        dsimp [aE]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hstep1 : ‖aE x‖ ^ 2 ≤
          (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := by
        rw [hnorm]
        have hsqchi : ‖χ x.1 * χ x.2‖ ^ 2 ≤ 1 := by nlinarith only [hnormχ, norm_nonneg (χ x.1 * χ x.2)]
        have hsq0 : 0 ≤ (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := sq_nonneg _
        nlinarith only [hsqchi, hsq0]
      have hstep2 : (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 ≤
          2 * (closedErr (x.1 * x.2)) ^ 2 + 2 * (delta (x.1 * x.2)) ^ 2 := by
        rw [hreal]
        nlinarith only [sq_nonneg (closedErr (x.1 * x.2) - delta (x.1 * x.2))]
      exact hstep1.trans hstep2
    have hsum_closed : (∑ x ∈ Qlt, (closedErr (x.1 * x.2)) ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 N, (closedErr m) ^ 2 := by
      apply sum_image_Icc_le_k7q2 Qlt (fun x : ℕ × ℕ => x.1 * x.2) hinjE N hfE
        (fun m => (closedErr m) ^ 2) (fun m => sq_nonneg _)
    have hwin := window_error_sum_le_k7q2 R U N hR4 hU1 hRN
    have hclosed_bound : (∑ m ∈ Finset.Icc 1 N, (closedErr m) ^ 2) ≤
        64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) := by
      dsimp [closedErr]
      exact hwin
    have hsum_delta : (∑ x ∈ Qlt, (delta (x.1 * x.2)) ^ 2) ≤ 1 := by
      have hle := sum_image_Icc_le_k7q2 Qlt (fun x : ℕ × ℕ => x.1 * x.2) hinjE N hfE
        (fun m => (delta m) ^ 2) (fun m => sq_nonneg _)
      exact hle.trans hdelta_Icc
    calc
      (∑ x ∈ Qlt, ‖aE x‖ ^ 2)
          ≤ ∑ x ∈ Qlt, (2 * (closedErr (x.1 * x.2)) ^ 2 +
              2 * (delta (x.1 * x.2)) ^ 2) := Finset.sum_le_sum hcoeff_le
      _ = 2 * (∑ x ∈ Qlt, (closedErr (x.1 * x.2)) ^ 2) +
            2 * (∑ x ∈ Qlt, (delta (x.1 * x.2)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U)) + 2 * 1 := by
          have hc := mul_le_mul_of_nonneg_left (hsum_closed.trans hclosed_bound) (by norm_num : (0 : ℝ) ≤ 2)
          have hd := mul_le_mul_of_nonneg_left hsum_delta (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ = 128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2 := by ring
  have hE_int_Icc : (∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2) ≤
      4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
    have henergy := logPoly_energy_inj_x4f9 Qlt (fun x : ℕ × ℕ => x.1 * x.2)
      hinjE aE N hNpos hfE T hTpos.le
    have hIntEq :
        (∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2) =
        ∫ t in Set.Icc (-T) T,
          ‖∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [hEpoly t]
    rw [hIntEq]
    have hTleN : T ≤ (N : ℝ) := by linarith [hP64leT, hRN, hTleR]
    have hfac : 2 * (T + (N : ℝ)) ≤ 4 * (N : ℝ) := by linarith
    calc
      (∫ t in Set.Icc (-T) T,
          ‖∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)‖ ^ 2)
          ≤ 2 * (T + (N : ℝ)) * (∑ x ∈ Qlt, ‖aE x‖ ^ 2) := henergy
      _ ≤ 4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
          apply mul_le_mul hfac hAE (by positivity) (by positivity)
  have hE_I : (∫ t in Iset, ‖Efun t‖ ^ 2) ≤
      4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
    have hcont : Continuous (fun t : ℝ => ‖Efun t‖ ^ 2) := (hEfun_cont.norm).pow 2
    have hIntIcc : IntegrableOn (fun t : ℝ => ‖Efun t‖ ^ 2) (Set.Icc (-T) T) :=
      hcont.integrableOn_Icc
    have hle : (∫ t in Iset, ‖Efun t‖ ^ 2) ≤ ∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2 :=
      setIntegral_mono_set hIntIcc
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall fun t ht => hI_sub ht)
    exact hle.trans hE_int_Icc
  have hM_I : (∫ t in Iset, ‖Mfun t‖ ^ 2) ≤ 2 * (66 * R) ^ 2 / P ^ (64 : ℕ) := by
    have hModel' : (∫ t in Iset, ‖Mfun t‖ ^ 2) ≤
        2 * (66 * Real.sqrt Y) ^ 2 / P ^ (64 : ℕ) := by
      simpa [Iset, Mfun, Sset, wfun, P] using hModel_bound
    simpa [R] using hModel'
  let AD : ℝ := 8 * Y ^ (3 / 4 : ℝ) * P ^ 6
  let AE : ℝ := 4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2)
  let AM : ℝ := 2 * (66 * R) ^ 2 / P ^ (64 : ℕ)
  have hFsm_Int : IntegrableOn (fun t : ℝ => ‖Fsm t‖ ^ 2) Iset :=
    (hFf_cont.integrableOn_Icc).mono_set hI_sub
  have hDsm_Int : IntegrableOn (fun t : ℝ => ‖Dsm t‖ ^ 2) Iset :=
    (((hDsm_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hEfun_Int : IntegrableOn (fun t : ℝ => ‖Efun t‖ ^ 2) Iset :=
    (((hEfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hRfun_Int : IntegrableOn (fun t : ℝ => ‖Rfun t‖ ^ 2) Iset :=
    (((hRfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hMfun_Int : IntegrableOn (fun t : ℝ => ‖Mfun t‖ ^ 2) Iset :=
    (((hMfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hR_pointwise : ∀ t : ℝ, ‖Rfun t‖ ^ 2 ≤
      (3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2 := by
    intro t
    have h2 := h2R t
    have hReq : Rfun t = (1 / 2 : ℂ) * Fsm t - (1 / 2 : ℂ) * Dsm t - Efun t := by
      have h := congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) h2
      ring_nf at h ⊢
      exact h
    have htri : ‖Rfun t‖ ≤ (1 / 2) * ‖Fsm t‖ + (1 / 2) * ‖Dsm t‖ + ‖Efun t‖ := by
      rw [hReq]
      have h2' := norm_sub_le ((1 / 2 : ℂ) * Fsm t) ((1 / 2 : ℂ) * Dsm t)
      have hn1 : ‖(1 / 2 : ℂ) * Fsm t‖ = (1 / 2) * ‖Fsm t‖ := by rw [norm_mul]; norm_num
      have hn2 : ‖(1 / 2 : ℂ) * Dsm t‖ = (1 / 2) * ‖Dsm t‖ := by rw [norm_mul]; norm_num
      have h1 := norm_sub_le ((1 / 2 : ℂ) * Fsm t - (1 / 2 : ℂ) * Dsm t) (Efun t)
      linarith [h1, h2', hn1, hn2]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hkey : ((1 / 2) * ‖Fsm t‖ + (1 / 2) * ‖Dsm t‖ + ‖Efun t‖) ^ 2 ≤
        (3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2 := by
      nlinarith only [sq_nonneg ((1 / 2) * ‖Fsm t‖ - (1 / 2) * ‖Dsm t‖),
        sq_nonneg ((1 / 2) * ‖Fsm t‖ - ‖Efun t‖),
        sq_nonneg ((1 / 2) * ‖Dsm t‖ - ‖Efun t‖)]
    exact hsq.trans hkey
  have hR_Integral : (∫ t in Iset, ‖Rfun t‖ ^ 2) ≤
      (3 / 4) * AF + (3 / 4) * AD + 3 * AE := by
    have hmono := setIntegral_mono_on hRfun_Int
      (((hFsm_Int.const_mul (3 / 4)).add (hDsm_Int.const_mul (3 / 4))).add (hEfun_Int.const_mul 3))
      hI_meas (fun t ht => hR_pointwise t)
    have hlin : (∫ t in Iset,
          ((3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2)) =
        (3 / 4) * (∫ t in Iset, ‖Fsm t‖ ^ 2) +
        (3 / 4) * (∫ t in Iset, ‖Dsm t‖ ^ 2) + 3 * (∫ t in Iset, ‖Efun t‖ ^ 2) := by
      rw [integral_add]
      · rw [integral_add]
        · rw [integral_const_mul, integral_const_mul, integral_const_mul]
        · exact hFsm_Int.const_mul _
        · exact hDsm_Int.const_mul _
      · exact (hFsm_Int.const_mul _).add (hDsm_Int.const_mul _)
      · exact hEfun_Int.const_mul _
    calc
      (∫ t in Iset, ‖Rfun t‖ ^ 2)
          ≤ ∫ t in Iset,
              ((3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2) := hmono
      _ = (3 / 4) * (∫ t in Iset, ‖Fsm t‖ ^ 2) +
          (3 / 4) * (∫ t in Iset, ‖Dsm t‖ ^ 2) + 3 * (∫ t in Iset, ‖Efun t‖ ^ 2) := hlin
      _ ≤ (3 / 4) * AF + (3 / 4) * AD + 3 * AE := by
          have h1 := mul_le_mul_of_nonneg_left hFsm_I (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h2 := mul_le_mul_of_nonneg_left hDsm_I (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h3 := mul_le_mul_of_nonneg_left hE_I (by norm_num : (0 : ℝ) ≤ 3)
          linarith
  have hspec_int : (∫ t in Iset, centeredSpectrum X B ε χ t) ≤
      (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM := by
    have hcent_Int : IntegrableOn (fun t : ℝ => centeredSpectrum X B ε χ t) Iset :=
      (hcent_cont.integrableOn_Icc).mono_set hI_sub
    have hpt : ∀ t ∈ Iset, centeredSpectrum X B ε χ t ≤
        2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2 := by
      intro t ht
      rw [hdecomp_t t]
      have hif : ‖(if χ = 1 then Mfun t else 0)‖ ≤ ‖Mfun t‖ := by
        split_ifs <;> simp
      have htri : ‖Rfun t - (if χ = 1 then Mfun t else 0)‖ ≤
          ‖Rfun t‖ + ‖Mfun t‖ := by
        have hnsub := norm_sub_le (Rfun t) (if χ = 1 then Mfun t else 0)
        linarith [hnsub, hif]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖Rfun t‖ - ‖Mfun t‖)]
    have hR2Int : IntegrableOn (fun t : ℝ => 2 * ‖Rfun t‖ ^ 2) Iset := hRfun_Int.const_mul 2
    have hM2Int : IntegrableOn (fun t : ℝ => 2 * ‖Mfun t‖ ^ 2) Iset := hMfun_Int.const_mul 2
    have hmono := setIntegral_mono_on hcent_Int (hR2Int.add hM2Int) hI_meas hpt
    have hlin : (∫ t in Iset, (2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2)) =
        2 * (∫ t in Iset, ‖Rfun t‖ ^ 2) + 2 * (∫ t in Iset, ‖Mfun t‖ ^ 2) := by
      rw [integral_add hR2Int hM2Int, integral_const_mul, integral_const_mul]
    calc
      (∫ t in Iset, centeredSpectrum X B ε χ t)
          ≤ ∫ t in Iset, (2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2) := hmono
      _ = 2 * (∫ t in Iset, ‖Rfun t‖ ^ 2) + 2 * (∫ t in Iset, ‖Mfun t‖ ^ 2) := hlin
      _ ≤ 2 * ((3 / 4) * AF + (3 / 4) * AD + 3 * AE) + 2 * AM := by
          have h1 := mul_le_mul_of_nonneg_left hR_Integral (by norm_num : (0 : ℝ) ≤ 2)
          have h2 := mul_le_mul_of_nonneg_left hM_I (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ = (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM := by ring
  -- final power slack
  have hR2 : R ^ 2 = Y := by
    rw [hRbase, ← Real.rpow_natCast (Y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
    norm_num
  have hY4_ge_P128 : P ^ 128 ≤ Y ^ (1 / 4 : ℝ) := by
    have hsq : (P ^ (64 : ℕ)) ^ 2 ≤ (Y ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hP64YX 2
    have hL : (P ^ (64 : ℕ)) ^ 2 = P ^ 128 := by ring
    have hR : (Y ^ (1 / 8 : ℝ)) ^ 2 = Y ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    rwa [hL, hR] at hsq
  have hL_le : 2 + 2 * Real.log U ≤ 66 * P := by
    have hlogUeq : Real.log U = 32 * Real.log P := by
      rw [hUdef, Real.log_pow]
      norm_num
    have hlogPle : Real.log P ≤ P := by
      have h := Real.log_le_sub_one_of_pos hP0
      linarith
    rw [hlogUeq]
    nlinarith only [hP1, hlogPle]
  have hLsq : (2 + 2 * Real.log U) ^ 2 ≤ 4356 * P ^ 2 := by
    have h0 : 0 ≤ 2 + 2 * Real.log U := by
      have : 0 ≤ Real.log U := Real.log_nonneg hU1
      linarith
    have hsq := pow_le_pow_left₀ h0 hL_le 2
    nlinarith only [hsq]
  have hP6big : (1000000 : ℝ) ≤ P ^ 6 := by
    have hP10 : (10 : ℝ) ≤ P := by linarith
    have h1 : (100 : ℝ) ≤ P ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hP10 2
      norm_num at h
      exact h
    have h2 : ((100 : ℝ) ^ 3) ≤ (P ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h1 3
    have h2' : (P ^ 2) ^ 3 = P ^ 6 := by ring
    rw [h2'] at h2
    norm_num at h2 ⊢
    linarith
  have hzpow12 : P ^ (-12 : ℤ) = (P ^ 12)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hzpow4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hTermF : (3 / 2) * AF ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AF]
    rw [hzpow12, hzpow4]
    have hcoef : 3 * (2 + 2 * Real.log U) ^ 2 ≤ (1 / 5) * P ^ 8 := by
      have h15 : 15 * (2 + 2 * Real.log U) ^ 2 ≤ P ^ 8 := by
        have hP6ge : (65340 : ℝ) ≤ P ^ 6 := by linarith [hP6big]
        have hP8eq : P ^ 8 = P ^ 6 * P ^ 2 := by ring
        nlinarith only [hLsq, hP6ge, pow_pos hP0 2, hP8eq]
      nlinarith only [h15]
    have hdiv : 3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹ ≤ (1 / 5) * (P ^ 4)⁻¹ := by
      have hP12pos : 0 < P ^ 12 := pow_pos hP0 12
      have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
      rw [show 3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹ =
            (3 * (2 + 2 * Real.log U) ^ 2) / (P ^ 12) by ring_nf,
          show (1 / 5) * (P ^ 4)⁻¹ = (1 / 5) / (P ^ 4) by ring_nf]
      rw [div_le_div_iff₀ hP12pos hP4pos]
      have hmul := mul_le_mul_of_nonneg_right hcoef (pow_pos hP0 4).le
      have hP12eq : P ^ 12 = P ^ 8 * P ^ 4 := by ring
      nlinarith only [hmul, hP12eq, pow_pos hP0 12]
    calc
      (3 / 2) * (2 * ((2 + 2 * Real.log U) ^ 2 * (Y * (P ^ 12)⁻¹)))
          = Y * (3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹) := by ring
      _ ≤ Y * ((1 / 5) * (P ^ 4)⁻¹) := mul_le_mul_of_nonneg_left hdiv hYpos.le
      _ = (1 / 5) * (Y * (P ^ 4)⁻¹) := by ring
  have hTermD : (3 / 2) * AD ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AD]
    rw [hzpow4]
    have hP118big : (60 : ℝ) ≤ P ^ 118 := by
      have hEq : P ^ 118 = P ^ 6 * P ^ 112 := by rw [← pow_add]
      have h112 : (1 : ℝ) ≤ P ^ 112 := one_le_pow₀ hP1
      have hprod : P ^ 6 * 1 ≤ P ^ 6 * P ^ 112 :=
        mul_le_mul_of_nonneg_left h112 (pow_pos hP0 6).le
      nlinarith only [hP6big, pow_pos hP0 112, hEq, hprod]
    have h60 : (60 : ℝ) * P ^ 10 ≤ Y ^ (1 / 4 : ℝ) := by
      have hP10pos : 0 < P ^ 10 := pow_pos hP0 10
      have hle : (60 : ℝ) * P ^ 10 ≤ P ^ 118 * P ^ 10 :=
        mul_le_mul_of_nonneg_right hP118big hP10pos.le
      have hEq2 : P ^ 118 * P ^ 10 = P ^ 128 := by rw [← pow_add]
      linarith [hle, hEq2, hY4_ge_P128]
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [show (3 / 2) * (8 * Y ^ (3 / 4 : ℝ) * P ^ 6) =
          12 * Y ^ (3 / 4 : ℝ) * P ^ 6 by ring,
        show (1 / 5) * (Y * (P ^ 4)⁻¹) = (1 / 5) * Y / (P ^ 4) by ring_nf]
    rw [le_div_iff₀ hP4pos]
    have hY34nn : 0 ≤ Y ^ (3 / 4 : ℝ) := Real.rpow_nonneg hYpos.le _
    have hYsplit : Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) = Y := by
      rw [← Real.rpow_add hYpos]
      norm_num
    have h12 : 12 * P ^ 10 ≤ (1 / 5) * Y ^ (1 / 4 : ℝ) := by linarith [h60]
    calc
      12 * Y ^ (3 / 4 : ℝ) * P ^ 6 * P ^ 4
          = 12 * P ^ 10 * Y ^ (3 / 4 : ℝ) := by ring
      _ ≤ ((1 / 5) * Y ^ (1 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h12 hY34nn
      _ = (1 / 5) * Y := by
          calc
            ((1 / 5) * Y ^ (1 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)
                = (1 / 5) * (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) := by ring
            _ = (1 / 5) * Y := by rw [hYsplit]
  have hN2le : (N : ℝ) ^ 2 ≤ Y * P ^ 8 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_RP4 2
    rw [mul_pow] at hpow
    have hP8eqp : (P ^ 4) ^ 2 = P ^ 8 := by ring
    rw [hR2, hP8eqp] at hpow
    exact hpow
  have hE1 : 3072 * (N : ℝ) ^ 2 / U ^ 2 ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4]
    have hU2eq : U ^ 2 = P ^ 64 := by rw [hUdef]; ring
    rw [hU2eq]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hP64pos : 0 < P ^ 64 := pow_pos hP0 64
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [div_le_div_iff₀ hP64pos hP4pos]
    have hP52big : (46080 : ℝ) ≤ P ^ 52 := by
      have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 52)
      linarith [hP6big, h]
    have hP60eq : P ^ 64 = P ^ 52 * P ^ 12 := by rw [← pow_add]
    have hYnn : 0 ≤ Y := hYpos.le
    have hstep : 3072 * (N : ℝ) ^ 2 * P ^ 4 ≤ 3072 * (Y * P ^ 8) * P ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN2le (by norm_num)) (pow_pos hP0 4).le
    have hstep2 : 3072 * (Y * P ^ 8) * P ^ 4 ≤ (1 / 15) * Y * P ^ 64 := by
      have hcoef : (3072 : ℝ) ≤ (1 / 15) * P ^ 52 := by nlinarith only [hP52big]
      have hmult : (3072 : ℝ) * P ^ 12 ≤ (1 / 15) * P ^ 64 := by
        have := mul_le_mul_of_nonneg_right hcoef (pow_pos hP0 12).le
        rw [hP60eq]
        nlinarith only [this, pow_pos hP0 12]
      have hmul := mul_le_mul_of_nonneg_left hmult hYnn
      calc
        3072 * (Y * P ^ 8) * P ^ 4 = Y * (3072 * P ^ 12) := by ring
        _ ≤ Y * ((1 / 15) * P ^ 64) := hmul
        _ = (1 / 15) * Y * P ^ 64 := by ring
    linarith [hstep, hstep2]
  have hE2 : 3120 * (N : ℝ) ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    have hstep : 3120 * (N : ℝ) ≤ 3120 * R * P ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hN_le_RP4 (by norm_num : (0 : ℝ) ≤ 3120)
      nlinarith only [hmul]
    have hstep2 : 3120 * R * P ^ 4 ≤ (1 / 15) * Y / P ^ 4 := by
      rw [le_div_iff₀ hP4pos]
      have hP8 := hP8_le_R100000
      have hmul : 3120 * R * P ^ 8 ≤ 3120 * R * (R / 100000) :=
        mul_le_mul_of_nonneg_left hP8 (by positivity)
      have hmul' : 3120 * R * (R / 100000) = (3120 / 100000 : ℝ) * R ^ 2 := by ring
      rw [show 3120 * R * P ^ 4 * P ^ 4 = 3120 * R * P ^ 8 by ring, ← hR2]
      nlinarith only [hmul, hmul', sq_nonneg R, hRpos]
    linarith [hstep, hstep2]
  have hE3 : 12288 * (N : ℝ) * R / U ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4, show U = P ^ 32 by rw [hUdef]]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hstep : 12288 * (N : ℝ) * R / P ^ 32 ≤ 12288 * (R * P ^ 4) * R / P ^ 32 := by
      apply div_le_div_of_nonneg_right _ (pow_pos hP0 32).le
      have hmul := mul_le_mul_of_nonneg_left hN_le_RP4 (by norm_num : (0 : ℝ) ≤ 12288)
      nlinarith only [hmul, hRpos]
    have hstep2 : 12288 * (R * P ^ 4) * R / P ^ 32 ≤ (1 / 15) * Y / P ^ 4 := by
      have hRR : 12288 * (R * P ^ 4) * R = 12288 * Y * P ^ 4 := by
        calc
          12288 * (R * P ^ 4) * R = 12288 * R ^ 2 * P ^ 4 := by ring
          _ = 12288 * Y * P ^ 4 := by rw [hR2]
      rw [hRR]
      have hP24big : (184320 : ℝ) ≤ P ^ 24 := by
        have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 24)
        linarith [hP6big, h]
      have hP32eq : P ^ 32 = P ^ 24 * P ^ 8 := by rw [← pow_add]
      rw [div_le_div_iff₀ (pow_pos hP0 32) (pow_pos hP0 4)]
      have hYnn : 0 ≤ Y := hYpos.le
      have hcoef : (12288 : ℝ) * P ^ 8 ≤ (1 / 15) * P ^ 32 := by
        have h60 : (12288 : ℝ) * 15 ≤ P ^ 24 := by nlinarith only [hP24big]
        have hmul := mul_le_mul_of_nonneg_right h60 (pow_pos hP0 8).le
        rw [hP32eq]
        nlinarith only [hmul, pow_pos hP0 8]
      have hmul := mul_le_mul_of_nonneg_left hcoef hYnn
      calc
        12288 * Y * P ^ 4 * P ^ 4 = Y * (12288 * P ^ 8) := by ring
        _ ≤ Y * ((1 / 15) * P ^ 32) := hmul
        _ = (1 / 15) * Y * P ^ 32 := by ring
    linarith [hstep, hstep2]
  have hTermE : 6 * AE ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AE]
    have hexp : 6 * (4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2)) =
        3072 * (N : ℝ) ^ 2 / U ^ 2 + 3120 * (N : ℝ) + 12288 * (N : ℝ) * R / U := by
      ring
    rw [hexp]
    have hsum := add_le_add (add_le_add hE1 hE2) hE3
    calc
      3072 * (N : ℝ) ^ 2 / U ^ 2 + 3120 * (N : ℝ) + 12288 * (N : ℝ) * R / U
          ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) +
            (1 / 15) * (Y * P ^ (-4 : ℤ)) +
            (1 / 15) * (Y * P ^ (-4 : ℤ)) := hsum
      _ = (1 / 5) * (Y * P ^ (-4 : ℤ)) := by ring
  have hTermM : 2 * AM ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AM]
    rw [hzpow4]
    have hP64pos : 0 < P ^ 64 := pow_pos hP0 64
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [show 2 * (2 * (66 * R) ^ 2 / P ^ (64 : ℕ)) =
        4 * (66 * R) ^ 2 / P ^ 64 by ring,
      show (1 / 5) * (Y * (P ^ 4)⁻¹) = (1 / 5) * Y / (P ^ 4) by ring_nf]
    rw [div_le_div_iff₀ hP64pos hP4pos]
    have hRhs : 4 * (66 * R) ^ 2 = 17424 * Y := by
      have h66 : (66 * R) ^ 2 = 4356 * R ^ 2 := by ring
      rw [h66, hR2]
      ring
    rw [hRhs]
    have hP60big : (174240 : ℝ) ≤ P ^ 60 := by
      have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 60)
      linarith [hP6big, h]
    have hP64eq2 : P ^ 64 = P ^ 60 * P ^ 4 := by rw [← pow_add]
    have hYnn : 0 ≤ Y := hYpos.le
    have hcoef : (17424 : ℝ) * P ^ 4 ≤ (1 / 5) * P ^ 64 := by
      have h60 : (17424 : ℝ) * 5 ≤ P ^ 60 := by nlinarith only [hP60big]
      have hmul := mul_le_mul_of_nonneg_right h60 (pow_pos hP0 4).le
      rw [hP64eq2]
      nlinarith only [hmul, pow_pos hP0 4]
    have hmul := mul_le_mul_of_nonneg_left hcoef hYnn
    calc
      17424 * Y * P ^ 4 ≤ Y * ((1 / 5) * P ^ 64) := by
        have : 17424 * Y * P ^ 4 = Y * (17424 * P ^ 4) := by ring
        rw [this]
        exact hmul
      _ = (1 / 5) * Y * P ^ 64 := by ring
  have hfinal_le : (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM ≤ Y * P ^ (-4 : ℤ) := by
    have hsum := add_le_add (add_le_add hTermF hTermD) (add_le_add hTermE hTermM)
    have hDnn : 0 ≤ Y * P ^ (-4 : ℤ) := by
      rw [hzpow4]; positivity
    linarith [hsum, hDnn]
  change (∫ t in Iset, centeredSpectrum X B ε χ t) ≤ Y * P ^ (-4 : ℤ)
  exact hspec_int.trans hfinal_le


set_option maxHeartbeats 200000

/-- LEAF: EASY. P0088 page 4 display 14 and page 5 hypothesis A2.2.
The spectral tail fits in the target for W at least Y to the five eighths. -/
theorem leaf_tail_budget (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      1 ≤ Y ∧ 0 < P ∧ 1 ≤ T ∧
        ∀ W : ℝ, Y ^ (5 / 8 : ℝ) ≤ W →
          Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hPe := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [blockSquareWidth_eventually B ε hB hε, hPe] with X hX hP
  obtain ⟨hX3, hP4, _⟩ := hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let M := Real.sqrt Y
  let H := Y ^ (1 / 8 : ℝ)
  let T := highCutoff Y P
  change 1 ≤ P at hP
  change P ^ 4 ≤ Y ^ (1 / 20 : ℝ) at hP4
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith [hε])
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hM : 0 < M := Real.sqrt_pos.mpr hY0
  have hH : 0 < H := Real.rpow_pos_of_pos hY0 _
  have hPH : P ^ 2 ≤ H := calc
    _ ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
    _ ≤ Y ^ (1 / 20 : ℝ) := hP4
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hHM : H ≤ M := by
    dsimp [M, H]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hT : 1 ≤ T := by
    change 1 ≤ M * P ^ 2 / H
    exact (one_le_div hH).mpr (hHM.trans
      (le_mul_of_one_le_right hM.le (one_le_pow₀ hP)))
  have hratio : M / T = H / P ^ 2 := by
    change M / (M * P ^ 2 / H) = H / P ^ 2
    field_simp
  have hMH : M * H = Y ^ (5 / 8 : ℝ) := by
    dsimp [M, H]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  refine ⟨hY, hP0, hT, ?_⟩
  intro W hW
  change Y * (M / T + (M / T) ^ 2) ≤ _
  rw [hratio]
  have hq : 1 ≤ H / P ^ 2 := (one_le_div (sq_pos_of_pos hP0)).mpr hPH
  have hq2 : H / P ^ 2 ≤ (H / P ^ 2) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq (show (1 : ℕ) ≤ 2 by norm_num)
  calc
    _ ≤ Y * (2 * (H / P ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hY0.le
    _ = 2 * (M * H) ^ 2 * P ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← Real.sq_sqrt hY0.le]
      change M ^ 2 * (2 * (H / P ^ 2) ^ 2) = 2 * (M * H) ^ 2 * (P ^ (4 : ℕ))⁻¹
      field_simp
    _ ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
      have hMW : M * H ≤ W := hMH.trans_le hW
      gcongr

/-- P0088 pages 5 and 15. Assembly of the Mellin bounds for the exact sealed step.
CONDITIONAL ON the open frequency leaves. -/
theorem leaf_block_square_distinct_semiprime_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  classical
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    ((leaf_tail_budget B ε hB hε).and
      ((leaf_centered_coefficient_bound B ε hB hε hε').and
        ((leaf_centered_low B ε hB hε).and
          ((leaf_factor_fourth_moment B ε hB hε).and (leaf_centered_middle B ε hB hε)))))
  refine ⟨8 + 8 * D, X0, by linarith, ?_⟩
  intro X hX W hW _ q hq hqP χ hχ δ hδ _ hδhi
  obtain ⟨⟨hY, hP, hT, hbudget⟩, hcoeff, hlow, hfourth, hmid⟩ := hX0 X hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let F := centeredSpectrum X B ε χ
  let s := Icc (-T) T
  let low := Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hlow' : (∫ t in low, F t) ≤ Y * P ^ (-4 : ℤ) := hlow q hq hqP χ hχ
  have hmid' : (∫ t in s \ low, F t) ≤ Y * P ^ (-4 : ℤ) :=
    hmid q hq hqP χ hχ (hfourth q hq hqP χ hχ)
  have hcont : Continuous F := by
    unfold F centeredSpectrum logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hcont.integrableOn_Icc
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ ∫ t in low, F t :=
    setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hband : (∫ t in s, F t) ≤ 2 * Y * P ^ (-4 : ℤ) := by linarith
  let c := centeredCoefficient X B ε χ
  have hlast := htail Y T hY hT c (hcoeff χ)
  have hDtail : Y * (∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) ≤
      D * (2 * W ^ 2 * P ^ (-4 : ℤ)) := calc
    _ ≤ Y * (D * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) :=
      mul_le_mul_of_nonneg_left hlast hY0.le
    _ = D * (Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget W hW) hD.le
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδhi
  have hbandScaled : Y * (δ ^ 2 * (∫ t in s, F t)) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (δ ^ 2 * (2 * Y * P ^ (-4 : ℤ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hband (sq_nonneg δ)) hY0.le
    _ = 2 * (δ * Y) ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := by gcongr
  change relativeSquareEnergy Y δ c ≤ _
  calc
    _ ≤ 4 * Y * (δ ^ 2 * (∫ t in s, F t) +
        ∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) :=
      leaf_mellin_window hY0 hT0 hδ c
    _ ≤ _ := by linarith

example : logPolynomial {3} (fun _ => 1) 0 = 1 := by
  simp [logPolynomial, LeanLab.PNTPort.LargeSieve.e]

example : 3 ∈ factorSupport 16 (5 / 2) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by norm_num))), ?_, ?_, ?_⟩
  · decide
  · norm_num
  · norm_num

example : highCutoff 256 1 = 8 := by
  have h : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  norm_num [highCutoff, h]

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
