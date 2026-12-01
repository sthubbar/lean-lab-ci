import LeanLab.HelfgottMajor.ZetaHorizontal746
import LeanLab.HelfgottMajor.BacklundPath746
import LeanLab.HelfgottMajor.SPLIT_zero_count_tall_band_low

/-!
The exact conductor one endpoint count in Helfgott arXiv page 38 display 4.26.
The upper bound uses the horizontal argument check and the count formula in Helfgott Part I
pages 72 and 73. The lower bound uses the nine Hardy signs.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.HardySample746
open Complex Real
open ZeroCount1623 BookZeroS1127 Backlund746
open scoped ComplexConjugate

private theorem band_height_lt_contour : (2 : ℝ) * π * Real.exp 1 * Real.exp 1 < 93 / 2 := by
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_lt_d4
  have he0 := Real.exp_pos 1
  have h1 : π * Real.exp 1 < 3.1416 * 2.7182818286 :=
    mul_lt_mul hp he.le he0 (by norm_num)
  have h2 : π * Real.exp 1 * Real.exp 1 < 3.1416 * 2.7182818286 * 2.7182818286 :=
    mul_lt_mul h1 he.le he0 (by norm_num)
  linarith

private theorem contour_off_ordinate (ρ : ℂ) (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.im ≠ 93 / 2 := by
  intro him
  have hright {z : ℂ} (hz0 : riemannZeta z = 0) (hr : 1 / 2 ≤ z.re) (hr' : z.re ≤ 2)
      (hi : z.im = 93 / 2) : False := by
    have he : z = (z.re : ℂ) + (93 / 2 : ℂ) * I := by
      apply Complex.ext
      · norm_num [Complex.mul_re]
      · norm_num [Complex.mul_im, hi]
    have hp := zeta_re_pos_at_horizontal z.re hr hr'
    rw [← he, hz0, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  rcases le_or_gt (1 / 2 : ℝ) ρ.re with h | h
  · exact hright hz h (by linarith) him
  · have hw : riemannZeta (1 - conj ρ) = 0 := ZetaFirstZero1123.zeta_zero_one_sub
      (ZetaFirstZero1123.zeta_zero_conj hz) (by rwa [conj_re]) (by rwa [conj_re])
    exact hright hw (by simp only [sub_re, one_re, conj_re]; linarith)
      (by simp only [sub_re, one_re, conj_re]; linarith) (by simp [him])

private theorem count_at_contour_is_nat (χ : DirichletCharacter ℂ 1) :
    ∃ n : ℕ, bookCount χ (93 / 2) = (n : ℝ) := by
  classical
  let Z := (stripZeros_finite χ (93 / 2)).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  refine ⟨∑ ρ ∈ Z, mult χ ρ, ?_⟩
  rw [Nat.cast_sum, bookCount]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hmem := (stripZeros_finite χ (93 / 2)).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
  obtain ⟨hz, h0, h1, _⟩ := hmem
  have hz' : riemannZeta ρ = 0 := by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  have h0' : ρ.im ≠ 0 := by
    intro hi
    have he : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    exact zeta_ne_zero_of_real_wired h0 h1 (he ▸ hz')
  have hT' := contour_off_ordinate ρ hz' h0 h1
  simp [halfWeight, h0', hT']

private theorem book_main_lt_at_contour : bookMain 1 (93 / 2) < 15 / 2 := by
  let T : ℝ := 93 / 2
  have he := Real.exp_one_gt_d9
  have hp := Real.pi_gt_d4
  have he0 := Real.exp_pos 1
  have h1 : (3.1415 : ℝ) * 2.7182818283 < π * Real.exp 1 :=
    mul_lt_mul hp he.le (by norm_num) Real.pi_pos.le
  have h2 : (3.1415 : ℝ) * 2.7182818283 * 2.7182818283 < π * Real.exp 1 * Real.exp 1 :=
    mul_lt_mul h1 he.le (by norm_num) (by positivity)
  have hRatio : T / (2 * π * Real.exp 1 * Real.exp 1) ≤ 101 / 100 := by
    apply (div_le_iff₀ (by positivity)).2
    dsimp [T]
    linarith [h2]
  have hRatioPos : 0 < T / (2 * π * Real.exp 1 * Real.exp 1) := by positivity
  have hlog : Real.log (T / (2 * π * Real.exp 1)) ≤ 101 / 100 := by
    rw [show T / (2 * π * Real.exp 1) =
        Real.exp 1 * (T / (2 * π * Real.exp 1 * Real.exp 1)) by field_simp,
      Real.log_mul he0.ne' hRatioPos.ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos hRatioPos]
  have hfactor : T / (2 * π) ≤ 741 / 100 := by
    apply (div_le_iff₀ (by positivity)).2
    dsimp [T]
    linarith
  change bookMain 1 T < _
  unfold bookMain
  rw [Nat.cast_one, one_mul]
  calc
    _ ≤ T / (2 * π) * (101 / 100) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (741 / 100 : ℝ) * (101 / 100) := mul_le_mul_of_nonneg_right hfactor (by norm_num)
    _ < _ := by norm_num

private theorem book_count_at_contour_le_eight (χ : DirichletCharacter ℂ 1) :
    bookCount χ (93 / 2) ≤ 8 := by
  have hS : |zetaS (93 / 2)| < 1 / 2 := by
    apply zetaS_abs_lt_half_of_re_pos (by norm_num)
    intro σ hσ hσ'
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      zeta_re_pos_at_horizontal σ hσ hσ'
  have hweak := book_362_weak_wired χ (by norm_num : (14 : ℝ) ≤ 93 / 2) contour_off_ordinate
  have hE : (5 : ℝ) / (48 * π * (93 / 2)) + 0.068 / (93 / 2 : ℝ) ^ 3 ≤ 1 / 100 := by
    calc
      _ ≤ 5 / (48 * 3 * (93 / 2)) + 0.068 / (93 / 2 : ℝ) ^ 3 := by
        exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith [Real.pi_gt_three])) le_rfl
      _ ≤ _ := by norm_num
  have hc : bookCount χ (93 / 2) < 9 := by
    linarith [book_main_lt_at_contour, (abs_le.mp hweak).2, le_abs_self (zetaS (93 / 2))]
  obtain ⟨n, hn⟩ := count_at_contour_is_nat χ
  rw [hn] at hc ⊢
  have h : n < 9 := by exact_mod_cast hc
  exact_mod_cast (show n ≤ 8 by omega)

private theorem zero_count_at_contour_le_sixteen :
    Decomp388a.zeroCount (1 : DirichletCharacter ℂ 1) (93 / 2) ≤ 16 := by
  let χ : DirichletCharacter ℂ 1 := 1
  let T : ℝ := 93 / 2
  have hT : 0 < T := by norm_num [T]
  have hgap : ∀ ρ ∈ stripZeros χ T, |ρ.im| ≠ T := by
    intro ρ hρ habs
    obtain ⟨hz, h0, h1, _⟩ := hρ
    have hz' : riemannZeta ρ = 0 := by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    rcases le_or_gt 0 ρ.im with h | h
    · rw [abs_of_nonneg h] at habs
      exact contour_off_ordinate ρ hz' h0 h1 habs
    · rw [abs_of_neg h] at habs
      exact contour_off_ordinate (conj ρ) (ZetaFirstZero1123.zeta_zero_conj hz')
        (by rwa [conj_re]) (by rwa [conj_re]) (by simpa [conj_im] using habs)
  have hsum := two_sided_split χ hT hgap
  have hinv : χ⁻¹ = χ := inv_one
  rw [hinv] at hsum
  have he : Decomp388a.zeroCount χ T = ∑' ρ : ZeroIdx χ T, (mult χ ρ.val : ℝ) := by
    unfold Decomp388a.zeroCount Decomp388a.zeroWeight
    exact (tsum_subtype _ _).symm
  rw [tsum_zeroIdx χ T (fun ρ => (mult χ ρ : ℝ)), hsum] at he
  have hc := book_count_at_contour_le_eight χ
  change Decomp388a.zeroCount χ T ≤ _
  rw [he]
  change bookCount χ (93 / 2) + bookCount χ (93 / 2) ≤ _
  linarith

/-- The multiplicity weighted count at the first-band endpoint for conductor one is sixteen. -/
theorem band_endpoint_count_eq_sixteen :
    Decomp388a.zeroCount (1 : DirichletCharacter ℂ 1)
      (2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)) = 16 := by
  refine le_antisymm ?_ band_endpoint_count_ge_sixteen
  have h : 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ) ≤ (93 / 2 : ℝ) := by
    simpa using band_height_lt_contour.le
  exact (Decomp388a.leaf_band_zero_count_mono 1 (1 : DirichletCharacter ℂ 1) h).trans
    zero_count_at_contour_le_sixteen

/-- The paper upper budget has floor 17.7 on the first tall band.
Helfgott arXiv pages 37 and 38, displays 4.25 and 4.26. -/
theorem band_budget_at_least_error_constant (q : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hlo : 2 * π * Real.exp 1 ≤ q * t) :
    17.7 ≤ t / π * Real.log (q * t / (2 * π * Real.exp 1)) + 0.5 * Real.log (q * t) + 17.7 := by
  have hratio : 1 ≤ q * t / (2 * π * Real.exp 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using hlo
  have hunit : (1 : ℝ) ≤ q * t := by
    apply le_trans _ hlo
    nlinarith [Real.pi_gt_d4, Real.exp_one_gt_d9]
  have hm : 0 ≤ t / π * Real.log (q * t / (2 * π * Real.exp 1)) :=
    mul_nonneg (div_nonneg ht Real.pi_pos.le) (Real.log_nonneg hratio)
  linarith [Real.log_nonneg hunit]

/-- The original height-dependent budget holds throughout the first tall band at conductor one.
Helfgott arXiv pages 37 and 38, displays 4.25 and 4.26. -/
theorem band_upper_level_one_verified (χ : DirichletCharacter ℂ 1) {t : ℝ} (ht : 1 ≤ t)
    (hlo : 2 * π * Real.exp 1 ≤ t) (hhi : t ≤ 2 * π * Real.exp 1 * Real.exp 1) :
    Decomp388a.zeroCount χ t ≤ t / π * Real.log (t / (2 * π * Real.exp 1)) +
      0.5 * Real.log t + 17.7 := by
  rw [DirichletCharacter.level_one χ]
  have hc : Decomp388a.zeroCount (1 : DirichletCharacter ℂ 1) t ≤ 16 := by
    have htop : t ≤ 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ) := by simpa using hhi
    exact (Decomp388a.leaf_band_zero_count_mono 1 (1 : DirichletCharacter ℂ 1) htop).trans
      band_endpoint_count_eq_sixteen.le
  have hb := band_budget_at_least_error_constant 1 t (by linarith)
    (by simpa using hlo)
  simp only [Nat.cast_one, one_mul] at hb
  linarith

/-- The conductor one endpoint zeros are simple critical line zeros above absolute height fourteen. -/
theorem band_endpoint_zeros_classified
    (ρ : ℂ) (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (ht : |ρ.im| ≤ 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)) :
    ρ.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta ρ = 1 ∧ 14 < |ρ.im| := by
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  let H : ℝ := 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)
  let w := Decomp388a.zeroWeight χ H
  obtain ⟨γ, hlower, hupper, hzero⟩ := critical_ordinates_witness_above_fourteen
  obtain ⟨Z, hcard, hZ⟩ := Decomp388a.band_endpoint_critical_set_above_of_zeta_zeros
    14 (by norm_num) γ hlower hupper hzero
  have hsum : Summable w :=
    summable_of_hasFiniteSupport ((ZeroCount1623.stripZeros_finite χ H).subset
      Set.support_indicator_subset)
  have hnonneg (z : ℂ) : 0 ≤ w z :=
    Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) z
  have htotal : ∑' z, w z = 16 := band_endpoint_count_eq_sixteen
  have hge : 16 ≤ ∑ z ∈ Z, w z := by
    calc
      _ = ∑ z ∈ Z, (1 : ℝ) := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum (fun z hz => (hZ z hz).2.2)
  have hsumZ : ∑ z ∈ Z, w z = 16 := by
    apply le_antisymm _ hge
    rw [← htotal]
    exact hsum.sum_le_tsum _ (fun z _ => hnonneg z)
  have hL : DirichletCharacter.LFunction χ = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hmem : ρ ∈ stripZeros χ H := ⟨by rw [hL]; exact hz, h0, h1, ht⟩
  have hne : ρ ≠ 1 := by intro h; rw [h, Complex.one_re] at h1; exact (lt_irrefl 1) h1
  have hweight : w ρ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    unfold stripZeros at hmem
    unfold w Decomp388a.zeroWeight
    rw [Set.indicator_of_mem hmem, hL]
  have hpositive : 1 ≤ w ρ := by
    rw [hweight]
    exact_mod_cast Decomp388a.RefuteLevelOne.one_le_order_zeta hz hne
  have hρZ : ρ ∈ Z := by
    by_contra h
    have hle := hsum.sum_le_tsum (insert ρ Z) (fun z _ => hnonneg z)
    rw [Finset.sum_insert h, hsumZ, htotal] at hle
    linarith
  have hdiff : (∑ z ∈ Z, (w z - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hsumZ]
    simp [hcard]
  have hle := Finset.single_le_sum (f := fun z => w z - 1)
    (fun z hz => sub_nonneg.mpr (hZ z hz).2.2) hρZ
  rw [hdiff] at hle
  have horder : w ρ = 1 := by linarith
  rw [hweight] at horder
  exact ⟨(hZ ρ hρZ).1, by exact_mod_cast horder, (hZ ρ hρZ).2.1⟩

/-- Every zero counted at the conductor one endpoint is on the critical line and is simple. -/
theorem band_endpoint_zeros_simple_and_critical
    (ρ : ℂ) (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (ht : |ρ.im| ≤ 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ)) :
    ρ.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta ρ = 1 := by
  obtain ⟨hre, horder, _⟩ := band_endpoint_zeros_classified ρ hz h0 h1 ht
  exact ⟨hre, horder⟩

/-- Every nontrivial zeta zero has absolute ordinate above fourteen.
Helfgott arXiv page 56 and Edwards chapter 6 page 96. -/
theorem zeta_abs_im_gt_fourteen {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : 14 < |ρ.im| := by
  by_contra! h
  have hH : (46 : ℝ) < 2 * π * Real.exp 1 * Real.exp 1 / ((1 : ℕ) : ℝ) :=
    Decomp388a.RefuteLevelOne.top_height_gt_46
  have ht := (h.trans (by norm_num : (14 : ℝ) ≤ 46)).trans hH.le
  exact (not_lt_of_ge h) (band_endpoint_zeros_classified ρ hz h0 h1 ht).2.2

/-- Exact supply for the zeta zero exclusion from height four through fourteen.
Helfgott arXiv page 56. -/
theorem zeta_zero_free_four_fourteen_wired (ρ : ℂ) (h0 : riemannZeta ρ = 0)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (him : 4 < ρ.im) : 14 < ρ.im := by
  have h := zeta_abs_im_gt_fourteen h0 hre0 hre1
  rwa [abs_of_pos (by linarith : 0 < ρ.im)] at h

/-- The zeta critical line is zero-free through absolute height fourteen.
Helfgott arXiv page 56 and Edwards chapter 6 page 96. -/
theorem riemannZeta_critical_line_ne_zero_le_fourteen {t : ℝ} (ht : |t| ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  intro hz
  have h0 : 0 < ((1 / 2 : ℂ) + t * I).re := by norm_num
  have h1 : ((1 / 2 : ℂ) + t * I).re < 1 := by norm_num
  have h := zeta_abs_im_gt_fourteen hz h0 h1
  exact (not_lt_of_ge ht) (by simpa using h)

/-- Exact supply for the critical line from 33 over 4 through ten. -/
theorem riemannZeta_critical_line_ne_zero_33_4_ten_wired {t : ℝ}
    (ht0 : 33 / 4 < t) (ht : t ≤ 10) : riemannZeta (1 / 2 + t * I) ≠ 0 :=
  riemannZeta_critical_line_ne_zero_le_fourteen
    (by rw [abs_of_pos (by linarith : 0 < t)]; linarith)

/-- Exact supply for the critical line from ten through twelve. -/
theorem riemannZeta_critical_line_ne_zero_ten_twelve_wired {t : ℝ}
    (ht0 : 10 < t) (ht : t ≤ 12) : riemannZeta (1 / 2 + t * I) ≠ 0 :=
  riemannZeta_critical_line_ne_zero_le_fourteen
    (by rw [abs_of_pos (by linarith : 0 < t)]; linarith)

/-- Exact supply for the critical line from twelve through thirteen. -/
theorem riemannZeta_critical_line_ne_zero_twelve_thirteen_wired {t : ℝ}
    (ht0 : 12 < t) (ht : t ≤ 13) : riemannZeta (1 / 2 + t * I) ≠ 0 :=
  riemannZeta_critical_line_ne_zero_le_fourteen
    (by rw [abs_of_pos (by linarith : 0 < t)]; linarith)

/-- Exact supply for the critical line from thirteen through fourteen. -/
theorem riemannZeta_critical_line_ne_zero_thirteen_fourteen_wired {t : ℝ}
    (ht0 : 13 < t) (ht : t ≤ 14) : riemannZeta (1 / 2 + t * I) ≠ 0 :=
  riemannZeta_critical_line_ne_zero_le_fourteen
    (by rw [abs_of_pos (by linarith : 0 < t)]; linarith)

#print axioms band_height_lt_contour
#print axioms contour_off_ordinate
#print axioms count_at_contour_is_nat
#print axioms book_main_lt_at_contour
#print axioms book_count_at_contour_le_eight
#print axioms zero_count_at_contour_le_sixteen

end LeanLab.HelfgottMajor.HardySample746
