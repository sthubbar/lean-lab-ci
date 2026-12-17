import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
A large height range for the numerical step in Iwaniec, pages 101 and 102.
The tolerance in the exponent allows the height to vary within the circle.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The Lemma 7 majorant beats the display 16 target for large log height. -/
theorem iwaniec_lemma7_large_comparison_task855 (l N z σ : ℝ)
    (hl : 0 < l) (hlog : 1000000 ≤ Real.log l) (hN : iwY1122 l ≤ N)
    (hz : 1 / 2 ≤ z) (hheight : z * Real.log N ≤ (60 / 59) * l)
    (hσ : 1 - (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ≤ σ) :
    iwGammaK1129 (200 * z) * N ^ (1 - σ - iwEpsK1129 (600 * z)) ≤
      1 / (3 * l) := by
  let u := Real.log l
  let a := l ^ (1 / 4 : ℝ)
  let b := u ^ (1 / 4 : ℝ)
  have hu : 1000000 ≤ u := hlog
  have hu₀ : 0 < u := by linarith
  have ha₀ : 0 < a := Real.rpow_pos_of_pos hl _
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hu₀ _
  have root_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
      (x ^ (1 / 4 : ℝ)) ^ k = x ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have ha₄ : a ^ 4 = l := by dsimp [a]; rw [root_pow _ hl.le]; norm_num
  have hb₄ : b ^ 4 = u := by dsimp [b]; rw [root_pow _ hu₀.le]; norm_num
  have hl' : u ≤ l := by dsimp [u]; linarith [Real.log_le_sub_one_of_pos hl]
  have ha : 30 ≤ a := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h ha₀.le (by decide : (4 : ℕ) ≠ 0)
    rw [ha₄] at hp
    norm_num at hp
    linarith
  have hb : 30 ≤ b := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hb₀.le (by decide : (4 : ℕ) ≠ 0)
    rw [hb₄] at hp
    norm_num at hp
    linarith
  have hlog₂ : u ≤ Real.log (2 * l) := by
    exact Real.log_le_log hl (by linarith)
  have ha₃ : a ^ 3 = l ^ (3 / 4 : ℝ) := by dsimp [a]; rw [root_pow _ hl.le]; norm_num
  have hb₃ : b ^ 3 = u ^ (3 / 4 : ℝ) := by dsimp [b]; rw [root_pow _ hu₀.le]; norm_num
  have hY₀ : 0 < iwY1122 l := Real.exp_pos _
  have hN₀ : 0 < N := hY₀.trans_le hN
  have hx : 60 * (a ^ 3 * b ^ 3) ≤ Real.log N := by
    calc
      _ = 60 * (l * u) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow hl.le hu₀.le, ha₃, hb₃]
      _ ≤ Real.log (iwY1122 l) := by
        rw [iwY1122, Real.log_exp]
        gcongr
      _ ≤ _ := Real.log_le_log hY₀ hN
  have hz₀ : 0 < z := by linarith
  have hzb : z ≤ a / (59 * b ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have h := (mul_le_mul_of_nonneg_left hx hz₀.le).trans hheight
    rw [← ha₄] at h
    have hh : 60 * (a ^ 3 * (z * (59 * b ^ 3))) ≤ 60 * (a ^ 3 * a) := by
      nlinarith only [h]
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hh (by norm_num)) (by positivity)
  have hza : z ≤ a := by
    apply hzb.trans
    rw [div_le_iff₀ (by positivity)]
    have hb₁ : 1 ≤ b := by linarith
    have hb₃₁ : 1 ≤ b ^ 3 := one_le_pow₀ hb₁
    nlinarith only [mul_nonneg ha₀.le (show 0 ≤ 59 * b ^ 3 - 1 by linarith)]
  have hlog₃₆ : Real.log (3600 * z) ≤ (26 / 100) * b ^ 4 := by
    calc
      _ ≤ Real.log (3600 * a) := Real.log_le_log (by positivity) (by gcongr)
      _ = Real.log 3600 + u / 4 := by
        rw [Real.log_mul (by norm_num) ha₀.ne']
        dsimp [a, u]
        rw [Real.log_rpow hl]
        ring
      _ ≤ _ := by
        rw [hb₄]
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3600)
        linarith
  have hlog₁₂ : Real.log (1200 * z) ≤ (26 / 100) * b ^ 4 :=
    (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hlog₃₆
  have hlogpos : 0 < Real.log (3600 * z) := Real.log_pos (by linarith)
  have hlogpos' : 0 ≤ Real.log (1200 * z) := Real.log_nonneg (by linarith)
  have hgam : 200 * z * Real.log (1200 * z) ^ 2 ≤ (23 / 100) * a * b ^ 5 := by
    calc
      _ ≤ 200 * (a / (59 * b ^ 3)) * ((26 / 100) * b ^ 4) ^ 2 := by gcongr
      _ = (200 / 59 * (26 / 100) ^ 2 : ℝ) * (a * b ^ 5) := by
        field_simp [hb₀.ne']
      _ ≤ _ := by
        rw [mul_assoc (23 / 100 : ℝ)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hden : (1800 * z) ^ 2 * Real.log (3600 * z) ≤ 250 * a ^ 2 / b ^ 2 := by
    calc
      _ ≤ (1800 * (a / (59 * b ^ 3))) ^ 2 * ((26 / 100) * b ^ 4) := by gcongr
      _ = ((1800 / 59 : ℝ) ^ 2 * (26 / 100)) * (a ^ 2 / b ^ 2) := by
        field_simp [hb₀.ne']
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have heps : b ^ 2 / (250 * a ^ 2) ≤ iwEpsK1129 (600 * z) := by
    have hD : 0 < (1800 * z) ^ 2 * Real.log (3600 * z) := by positivity
    unfold iwEpsK1129
    rw [show 3 * (600 * z) = 1800 * z by ring, show 6 * (600 * z) = 3600 * z by ring,
      ← mul_inv, ← one_div]
    simpa only [one_div_div] using one_div_le_one_div_of_le hD hden
  have ha₂ : a ^ 2 = Real.sqrt l := by
    dsimp [a]
    rw [root_pow _ hl.le, Real.sqrt_eq_rpow]
    norm_num
  have heta : (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ≤ b ^ 2 / (10000 * a ^ 2) := by
    have h₁ : a ^ 2 * b ^ 3 ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
      rw [ha₂, hb₃]
      gcongr
    have h₂ : 10000 ≤ b ^ 5 := by
      calc
        _ ≤ (30 : ℝ) ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb _
    calc
      _ ≤ (a ^ 2 * b ^ 3)⁻¹ := inv_anti₀ (by positivity) h₁
      _ ≤ _ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ b ^ 5 - 10000 by linarith)]
  have hdec : 1 - σ - iwEpsK1129 (600 * z) ≤ -((39 / 10000) * b ^ 2 / a ^ 2) := by
    have ht := hσ.trans' (sub_le_sub_left heta 1)
    linarith only [ht, heps, show b ^ 2 / (10000 * a ^ 2) -
        b ^ 2 / (250 * a ^ 2) = -((39 / 10000) * b ^ 2 / a ^ 2) by ring]
  have hshift :
      (1 - σ - iwEpsK1129 (600 * z)) * Real.log N ≤ -(234 / 1000) * a * b ^ 5 := by
    calc
      _ ≤ -((39 / 10000) * b ^ 2 / a ^ 2) * Real.log N :=
        mul_le_mul_of_nonneg_right hdec (le_trans (by positivity) hx)
      _ ≤ -((39 / 10000) * b ^ 2 / a ^ 2) * (60 * (a ^ 3 * b ^ 3)) :=
        mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (by positivity))
      _ = _ := by
        field_simp [ha₀.ne']
        ring
  have htarget : Real.log (3 * l) ≤ (4 / 1000) * a * b ^ 5 := by
    rw [Real.log_mul (by norm_num) hl.ne']
    have hlog3 : Real.log 3 ≤ u := by
      dsimp [u]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hab : 500 ≤ a * b := by nlinarith only [ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have hh := mul_le_mul_of_nonneg_right hab (show 0 ≤ b ^ 4 by positivity)
    change Real.log 3 + u ≤ (4 / 1000) * a * b ^ 5
    rw [← hb₄] at hlog3 ⊢
    nlinarith only [hlog3, hh]
  unfold iwGammaK1129
  rw [show 6 * (200 * z) = 1200 * z by ring, Real.rpow_def_of_pos hN₀, ← Real.exp_add,
    show (1 : ℝ) / (3 * l) = Real.exp (-Real.log (3 * l)) by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]]
  apply Real.exp_le_exp.mpr
  linarith only [hgam, hshift, htarget]

/-- The large height comparison permits either circle ordinate and any positive inducing conductor. -/
theorem iwaniec_lemma7_large_height_task855 (q c N : ℕ) (hc : 1 ≤ c) (hcq : c ≤ q)
    (γ t l σ : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hlog : 1000000 ≤ Real.log l) (hN : iwY1122 l ≤ N) (ht : |t| ≤ 2 * |γ| + 1)
    (hz : 1 / 2 ≤ iwZexp1129 c t N)
    (hσ : 1 - (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ≤ σ) :
    iwGammaK1129 (200 * iwZexp1129 c t N) *
        (N : ℝ) ^ (1 - σ - iwEpsK1129 (600 * iwZexp1129 c t N)) ≤ 1 / (3 * l) := by
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hc.trans hcq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
  have hc₀ : (0 : ℝ) < c := by exact_mod_cast (zero_lt_one.trans_le hc)
  have hl₀ : 0 < l := by
    rw [hl]
    exact Real.log_pos (by nlinarith [abs_nonneg γ, mul_nonneg (sub_nonneg.mpr hq₁) (abs_nonneg γ)])
  have hlBig : 1000000 ≤ l := by linarith [Real.log_le_sub_one_of_pos hl₀]
  have hcq' : (c : ℝ) ≤ q := by exact_mod_cast hcq
  have hlogN : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    refine lt_of_lt_of_le ?_ hN
    unfold iwY1122
    have hlog₂ : 0 < Real.log (2 * l) := Real.log_pos (by linarith)
    exact Real.one_lt_exp_iff.mpr (by positivity)
  refine iwaniec_lemma7_large_comparison_task855 l N (iwZexp1129 c t N) σ hl₀ hlog hN hz ?_ hσ
  rw [iwZexp1129, div_mul_cancel₀ _ hlogN.ne']
  calc
    _ ≤ Real.log (3 * ((q : ℝ) * (|γ| + 3))) := by
      apply Real.log_le_log (by positivity)
      have hsize : |t| + 3 ≤ 3 * (|γ| + 3) := by linarith [abs_nonneg γ]
      calc
        (c : ℝ) * (|t| + 3) ≤ q * (3 * (|γ| + 3)) := by gcongr
        _ = _ := by ring
    _ = Real.log 3 + l := by rw [Real.log_mul (by norm_num) (by positivity), ← hl]
    _ ≤ _ := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]

/-- The same majorant bound throughout both circles, with their original radii. -/
theorem iwaniec_lemma7_large_circle_task855 (q c N : ℕ) (hc : 1 ≤ c) (hcq : c ≤ q)
    (γ τ l η θ r : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hlog : 1000000 ≤ Real.log l)
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : 0 ≤ θ) (hr : r ≤ η) (hτ : |τ| ≤ 2 * |γ|)
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) r)
    (hN : iwY1122 l ≤ N) (hz : 1 / 2 ≤ iwZexp1129 c s.im N) :
    iwGammaK1129 (200 * iwZexp1129 c s.im N) *
        (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 c s.im N)) ≤ 1 / (3 * l) := by
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hc.trans hcq
  have hl₀ : 0 < l := by
    rw [hl]
    exact Real.log_pos (by nlinarith [abs_nonneg γ, mul_nonneg (sub_nonneg.mpr hq₁) (abs_nonneg γ)])
  have hlBig : 1000000 ≤ l := by linarith [Real.log_le_sub_one_of_pos hl₀]
  have hη₁ : η ≤ 1 := by
    rw [hη]
    have h₁ : 1 ≤ Real.sqrt l := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ l by linarith)
    have h₂ : 1 ≤ Real.log (2 * l) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    rw [← one_div, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le h₁ (Real.one_le_rpow h₂ (by norm_num))
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hσ : |s.re - (1 + 5 * θ)| ≤ r := calc
    _ = |(s - (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).re| := by simp
    _ ≤ _ := (Complex.abs_re_le_norm _).trans hs.le
  have him : |s.im - τ| ≤ r := calc
    _ = |(s - (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im| := by simp
    _ ≤ _ := (Complex.abs_im_le_norm _).trans hs.le
  have ht : |s.im| ≤ 2 * |γ| + 1 := by
    linarith [abs_sub_abs_le_abs_sub s.im τ]
  apply iwaniec_lemma7_large_height_task855 q c N hc hcq γ s.im l s.re hl hlog hN ht hz
  rw [← hη]
  linarith [(abs_le.mp hσ).1]

/-- The half open version of Lemma 7 also admits a block with one term. -/
theorem iwaniec_lemma7_single_term_task855 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (z : ℝ) (hz : 1 / 2 ≤ z) (N : ℕ) (hN : 1 ≤ N) :
    ‖iwPart1122 χ s N (N + 1)‖ ≤
      iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hlog : 1 ≤ Real.log (6 * (600 * z)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have heps : iwEpsK1129 (600 * z) ≤ 1 := by
    unfold iwEpsK1129
    have hsq : 1 ≤ (3 * (600 * z)) ^ 2 := one_le_pow₀ (by linarith)
    rw [← mul_inv]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hsq hlog)
  have hgam : 1 ≤ iwGammaK1129 (200 * z) := by
    unfold iwGammaK1129
    exact Real.one_le_exp (by positivity)
  rw [iwPart1122, Nat.Ico_succ_singleton, Finset.sum_singleton, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hN₀, Complex.neg_re]
  calc
    _ ≤ (N : ℝ) ^ (-s.re) :=
      mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)
    _ ≤ (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hgam

#print axioms iwaniec_lemma7_large_comparison_task855
#print axioms iwaniec_lemma7_large_height_task855
#print axioms iwaniec_lemma7_large_circle_task855
#print axioms iwaniec_lemma7_single_term_task855

end LeanLab.LPZ2007
