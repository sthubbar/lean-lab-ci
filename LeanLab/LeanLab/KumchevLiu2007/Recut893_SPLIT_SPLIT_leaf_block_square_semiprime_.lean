import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.Gallagher634
import LeanLab.Linnik.HilbertCosecant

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
  ∑ m ∈ S, c m * e (Real.log m * t)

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
          norm_sum_le (s := S) (f := fun m => c m * e (Real.log m * t))) 2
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
      e (Real.log m * t) := by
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
  sorry

/-- LEAF: HARD. P0088 page 15, the high frequency prime input to the semiprime term.
The prime polynomial has a small fourth moment on the enlarged intermediate band.
The explicit formula localizes zero ordinates near the frequency.
Both density ranges of Hugh L. Montgomery, Topics in Multiplicative
Number Theory, LNM 227, Springer, 1971, Theorem 12.2 on page 99,
give a density exponent at most five halves times one minus sigma.
For zeta use M. N. Huxley, On the difference between consecutive primes,
Inventiones Mathematicae 15, 1972, pages 164 to 170, displays 1.5 through 1.8.
https://doi.org/10.1007/BF01418933
Use the Vinogradov Korobov region in the high strip.
Tanmay Khale, An explicit Vinogradov Korobov zero-free region for Dirichlet
L-functions, Theorem 1.1 and page 1 display 1.1. https://arxiv.org/abs/2210.06457
Smooth the prime endpoints on a relative scale P to the minus 32.
The finite mean value estimate for the square of the endpoint polynomial
controls the passage back to the exact set of prime factors. -/
theorem leaf_factor_fourth_moment (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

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
  sorry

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
