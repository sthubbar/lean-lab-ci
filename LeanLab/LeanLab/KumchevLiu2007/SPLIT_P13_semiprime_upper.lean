import LeanLab.KumchevLiu2007.SemiprimeMellinAssembly913
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_semiprime_primitive_energy

/-!
Kumchev and Liu, page 5 hypothesis A2.2 and page 15.
The semiprime term at the upper epsilon range reduces to a prime factor
fourth moment and a pointwise coefficient bound.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.P13

open Real Complex MeasureTheory Set Filter Asymptotics Task556a BlockSplit628
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 7, the display before 27. The cutoff z0 lies between e and the
square root of each member of the square window, for all large X and every
positive epsilon. The proof of BlockSquareCoefficient628 does not use its
upper limit on epsilon. -/
theorem f2_ranges_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ m2 ∈ squareWindow (windowY X ε),
        Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ Real.sqrt (m2 : ℝ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (B * 2) (by norm_num : (0:ℝ) < 7 / 48)).bound
    (by norm_num : (0:ℝ) < 1 / 3)
  have h2 := (tendsto_rpow_atTop hB).eventually_ge_atTop 2
  have h3 := Real.tendsto_log_atTop.eventually (h2)
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (h1.and h3)
  refine ⟨max X1 3, fun X hX m2 hm2 => ?_⟩
  obtain ⟨hA, hP2⟩ := hX1 X (le_trans (le_max_left _ _) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hlog _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP2' : (2 : ℝ) ≤ P := hP2
  have hz : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    rw [zpow_neg]; simp [div_eq_mul_inv]
  have hPsq : P ^ 2 = Real.log X ^ (B * 2) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hY4 : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hA
  have hY4nn : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY.le _
  rw [hz]
  constructor
  · rw [le_div_iff₀ (by positivity), hPsq]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hl0 : 0 ≤ Real.log X ^ (B * 2) := Real.rpow_nonneg hlog.le _
    nlinarith
  · have hm : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.1 hm2).2.1
    have hsq : Real.sqrt Y = (Y ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
    have hlhs : 0 ≤ Y ^ (1 / 4 : ℝ) / P ^ 2 := by positivity
    rw [Real.le_sqrt hlhs (by positivity : (0:ℝ) ≤ m2)]
    have hP4 : (4 : ℝ) ≤ P ^ 2 := by nlinarith
    rw [div_pow]
    have hden : 0 < (P ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have h16 : 16 ≤ (P ^ 2) ^ 2 := by nlinarith
    rw [hsq] at hm
    have hm0 : 0 ≤ (m2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 hm0]


/-- Private helper: the semiprime integral retains the logarithmic span. -/
private theorem f2_integral_le_log_span_m4k9x (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) :
    (∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))) ≤
      (Real.log (Real.sqrt u) - Real.log z0) / (Real.log z0 * Real.log (Real.sqrt u)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  set L := Real.log z0
  set M := Real.log (Real.sqrt u)
  have hLM : 0 < L * M := by nlinarith
  have hpt : ∀ t ∈ Set.Icc z0 (Real.sqrt u),
      1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (L * M) * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    have h1 : L ≤ Real.log t := Real.log_le_log hz0 ht.1
    have hut : Real.sqrt u ≤ u / t := by
      rw [le_div_iff₀ ht0]
      have hs := Real.mul_self_sqrt hu.le
      nlinarith [ht.2]
    have h2 : M ≤ Real.log (u / t) := Real.log_le_log hsu hut
    have hk : t * L * M ≤ t * Real.log t * Real.log (u / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) h2 (by linarith)
        (mul_nonneg ht0.le (by linarith))
    calc 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (t * L * M) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) hk
      _ = 1 / (L * M) * (1 / t) := by field_simp
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (L * M) * (1 / t)) MeasureTheory.volume
      z0 (Real.sqrt u) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hzu] at hx
    exact ne_of_gt (lt_of_lt_of_le hz0 hx.1)
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) =
      (M - L) / (L * M) := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    ring
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans_eq hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg (sub_nonneg.mpr hM) hLM.le

/-- Private helper: the semiprime integral is at most one over log z0. -/
private theorem f2_integral_le_m4k9x (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have hz0 : 0 < z0 := (Real.exp_pos 1).trans_le hz
  have hL : 1 ≤ Real.log z0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hz
  have hM := Real.log_le_log hz0 hzu
  have hden : 0 < Real.log z0 * Real.log (Real.sqrt u) := by
    exact mul_pos (by linarith) (by linarith)
  refine (f2_integral_le_log_span_m4k9x z0 u hz hzu).trans ?_
  rw [div_le_div_iff₀ hden (by linarith : 0 < Real.log z0), one_mul]
  nlinarith

/-- Private helper: f2Weight z0 u is at most two. -/
private theorem f2Weight_le_two_m4k9x (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) : f2Weight z0 u ≤ 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  have h1 : 1 / Real.log u ≤ 1 := by rw [div_le_one (by linarith)]; exact hlu
  have h2 : 1 / Real.log z0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
  have h3 := f2_integral_le_m4k9x z0 u hz hzu
  unfold f2Weight
  linarith

/-- Private helper: f2Weight z0 u is nonnegative. -/
private theorem f2Weight_nonneg_m4k9x (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) : 0 ≤ f2Weight z0 u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  unfold f2Weight
  refine add_nonneg (div_nonneg zero_le_one (by linarith)) ?_
  refine intervalIntegral.integral_nonneg hzu (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
  have h1 : 1 ≤ Real.log t := hL.trans (Real.log_le_log hz0 ht.1)
  have hut : Real.sqrt u ≤ u / t := by
    rw [le_div_iff₀ ht0]
    have hs := Real.mul_self_sqrt hu.le
    nlinarith [ht.2]
  have h2 : 1 ≤ Real.log (u / t) := (hL.trans hM).trans (Real.log_le_log hsu hut)
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))

/-- Private helper: the absolute value of f2Weight is at most two. -/
private theorem abs_f2Weight_le_two_m4k9x (z0 u : ℝ) (hz : Real.exp 1 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) : |f2Weight z0 u| ≤ 2 := by
  rw [abs_of_nonneg (f2Weight_nonneg_m4k9x z0 u hz hzu)]
  exact f2Weight_le_two_m4k9x z0 u hz hzu

/-- LEAF. Class EASY. Use the integral formula for the smooth semiprime model.
On the cutoff range the smooth semiprime model has norm at most three.
The distinct semiprime weight and the character each have norm at most one.
Use `BlockSplit628.abs_f2Weight_le_two` and `DirichletCharacter.norm_le_one`.
The reciprocal logarithm is at most one in the stated cutoff range. -/
theorem leaf_centered_coefficient_of_cutoff (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hz : Real.exp 1 ≤ Task506b.z0 X B ε)
    (hm : Task506b.z0 X B ε ≤ Real.sqrt (m : ℝ)) :
    ‖centeredCoefficient X B ε χ m‖ ≤ 4 := by
  classical
  unfold centeredCoefficient
  have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  have hs : Real.exp 1 ≤ Real.sqrt (m : ℝ) := hz.trans hm
  have hm1 : (1 : ℝ) ≤ m :=
    Real.one_le_sqrt.mp (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog : 1 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _)
      (hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hm1)))
  have hf2 : ‖(if χ = 1 then
      ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
        else 0)‖ ≤ 3 := by
    split_ifs
    · have hf : |f2Weight (Task506b.z0 X B ε) (m : ℝ)| ≤ 2 :=
        abs_f2Weight_le_two_m4k9x _ _ hz hm
      have hrecip : ‖(((1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith))]
        exact (div_le_one (by linarith)).mpr hlog
      have hsub :
          ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ) =
            (f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ) -
              ((1 / Real.log (m : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub]
      rw [hsub]
      calc
        ‖(f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ) -
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖
            ≤ ‖(f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ)‖ +
                ‖(((1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ 2 + 1 := add_le_add
          (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) hrecip
        _ = 3 := by norm_num
    · simp
  rw [norm_mul]
  calc
    ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
        (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)‖ * ‖χ m‖
        ≤ 4 * 1 := mul_le_mul ((norm_sub_le _ _).trans (by linarith))
            (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on the
prime factor fourth moment and on the pointwise centered coefficient leaf.
The Mellin window argument uses the checked low band from task913 and
the existing intermediate-band and tail estimates. -/
theorem distinct_semiprime_energy_upper_of_fourth_moment (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hFourth : type_of% (BlockSplit628.Recut893.leaf_factor_fourth_moment B ε hB hε))
    (hCoefficient : ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε), ‖centeredCoefficient X B ε χ m‖ ≤ 4) :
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
      (hCoefficient.and
        ((Task913.leaf_centered_low_checked B ε hB hε).and
          (hFourth.and (leaf_centered_middle B ε hB hε)))))
  refine ⟨8 + 8 * D, X0, by linarith, ?_⟩
  intro X hX W hW _ q hq hqP χ hχ δ hδ _ hδhi
  obtain ⟨⟨hY, hP, hT, hbudget⟩, hcoeff, hlow, hfourth, hmid⟩ := hX0 X hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let F := centeredSpectrum X B ε χ
  let s : Set ℝ := Set.Icc (-T) T
  let low : Set ℝ := Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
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

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on the
distinct semiprime estimate when B exceeds one half. The existing upper sieve
handles smaller B. The square-supported energy bound controls repeated factors. -/
theorem semiprime_primitive_energy_upper_of_distinct (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hDistinct : 1 / 2 < B →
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
            C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt B (1 / 2) with hSmall | hBig
  · obtain ⟨C, X0, hC, hEnergy⟩ := block_square_semiprime_energy_small_log_power B ε hB hSmall hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _ _ q _ _ χ _ δ hδ hlo hhi
    exact hEnergy X hX W q χ δ hδ hlo hhi
  obtain ⟨C, X₁, hC, henergy⟩ := hDistinct hBig
  obtain ⟨X₂, hparams⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  refine ⟨2 * C + 8, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  obtain ⟨hX₁, hX₂⟩ := max_le_iff.mp hX
  obtain ⟨hX3, hlog, _⟩ := hparams X hX₂
  let Y := windowY X ε
  let P := Real.log X ^ B
  let w := blockSquareSemiprimeWeight X B ε
  let model : ℕ → ℂ := fun m =>
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let distinct := squareCharacterCoefficient χ (fun m => if IsSquare m then 0 else w m) model
  let repeated : ℕ → ℂ := fun m => if IsSquare m then w m * χ m else 0
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYpos : 0 < Y := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  have hW : 0 ≤ W := (Real.rpow_nonneg hYpos.le _).trans hWlo
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) =
      relativeSquareEnergy Y δ (fun m => distinct m + repeated m) := by
    apply relativeSquareEnergy_congr
    intro m _
    unfold distinct repeated squareCharacterCoefficient
    by_cases hm : IsSquare m
    · simp [hm, sub_eq_add_neg, add_comm]
    · simp [hm]
  have hcoeff (m : ℕ) (_ : m ∈ squareWindow Y) : ‖w m * χ m‖ ≤ 1 := by
    have hw : ‖w m‖ ≤ 1 := by
      unfold w blockSquareSemiprimeWeight
      split_ifs <;> simp
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hscale : Real.sqrt Y * P ^ 4 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = Y ^ (11 / 20 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
    _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ ≤ _ := hWlo
  have hrep : relativeSquareEnergy Y δ repeated ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := by
    calc
      _ ≤ 4 * Real.sqrt Y * W := relativeSquareEnergy_square_inputs_le hY hδ.le
        ((le_div_iff₀ hYpos).mp hδhi) hcoeff
      _ ≤ _ := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
        calc
          _ = (4 * W) * (Real.sqrt Y * P ^ 4) := by ring
          _ ≤ (4 * W) * W := mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring
  have hdist : relativeSquareEnergy Y δ distinct ≤ C * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ = relativeSquareEnergy Y δ (fun m =>
        ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) :=
      relativeSquareEnergy_congr fun m _ =>
        squareCharacterCoefficient_eq_paper_of_isPrimitive (by omega) χ hχ _ _ m
    _ ≤ _ := henergy X hX₁ W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) ≤ _
  rw [hsplit]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ distinct + 2 * relativeSquareEnergy Y δ repeated :=
      relativeSquareEnergy_add_le hYpos.le distinct repeated
    _ ≤ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) + 2 * (4 * W ^ 2 * P ^ (-4 : ℤ)) := by
      gcongr
    _ = _ := by ring

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on the cited
prime factor fourth moment and the pointwise centered coefficient leaf.
This is the upper range semiprime step with the original conclusion. -/
theorem semiprime_primitive_energy_upper_of_fourth_moment (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (_hεhi : ε ≤ 5 / 6)
    (hFourth : type_of% (BlockSplit628.Recut893.leaf_factor_fourth_moment B ε hB
      (by linarith : 0 < ε))) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hε : 0 < ε := by linarith
  obtain ⟨Xc, hXc⟩ := f2_ranges_wide B ε hB hε
  have hcoeffWide : ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε), ‖centeredCoefficient X B ε χ m‖ ≤ 4 := by
    filter_upwards [eventually_ge_atTop Xc] with X hX q χ m hm
    obtain ⟨hz, hzm⟩ := hXc X hX m hm
    exact leaf_centered_coefficient_of_cutoff X B ε χ m hz hzm
  exact semiprime_primitive_energy_upper_of_distinct B ε hB hε
    (fun _ => distinct_semiprime_energy_upper_of_fourth_moment B ε hB hε hFourth hcoeffWide)

/-- P0088 page 5 hypothesis A2.2 and page 15. In the upper epsilon range
the existing sieve proves the semiprime estimate for B at most one half. -/
theorem semiprime_primitive_energy_upper_of_small_log_power (B ε : ℝ)
    (hB : 0 < B) (hBsmall : B ≤ 1 / 2) (hεlo : 7 / 18 < ε) (_hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  apply semiprime_primitive_energy_upper_of_distinct B ε hB (by linarith)
  intro hBig
  exact (not_lt_of_ge hBsmall hBig).elim

/-- The elementary upper sieve gives a saving of two logarithmic powers.
For B exceeding one half, the P0088 page 5 target requires a stronger scale. -/
theorem sieve_energy_log_scale_insufficient (B : ℝ) (hB : 1 / 2 < B) :
    ¬ ∃ C X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      1 / Real.log X ^ 2 ≤ C * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rintro ⟨C, X0, h⟩
  have ha : 0 < 4 * B - 2 := by linarith
  have he := ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop).eventually_gt_atTop C
  obtain ⟨X, hc, hX0, hX2⟩ :=
    (he.and ((eventually_ge_atTop X0).and (eventually_ge_atTop (2 : ℝ)))).exists
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h' := h X hX0
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h'
  have hratio := (le_div_iff₀ (pow_pos hP 4)).mp h'
  rw [div_mul_eq_mul_div, one_mul] at hratio
  have hpow : Real.log X ^ (4 * B - 2) = (Real.log X ^ B) ^ 4 / Real.log X ^ 2 := by
    rw [Real.rpow_sub hL, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    rw [mul_comm (4 : ℝ) B]
    norm_num
  rw [← hpow] at hratio
  exact hc.not_ge hratio

end LeanLab.KumchevLiu2007.P13
