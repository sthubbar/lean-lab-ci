import LeanLab.HelfgottMajor.ZetaAnchorSum748

/-! Zeta in the strip containing its first positive zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- Uniform sixth order Euler Maclaurin error across the right half of the first zero strip. -/
theorem zeta_ten_term_error_in_first_strip (s : ℂ) (hr : 1/3 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 14 ≤ s.im) (hu : s.im ≤ 14.2) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n‖ ≤ 0.00045 := by
  have hne : s ≠ 1 := by intro he; norm_num [he] at hl
  have h := zeta_em6_at_cutoff (N := 10) (by decide) (by linarith : 0 < s.re) hne
  let B := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
    1/2*(Int.fract x)^2 + 1/42)/360
  let J := ∫ x in Ioi (10 : ℝ), (B x : ℂ) * (x:ℂ)^(-s-6)
  have hJ : ‖J‖ ≤ 1/15120 * (10:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
    ZetaLineEMN1129.norm_weight_int_le_N (N := 10) (by decide) (by fun_prop)
      SplitZetaEM6.abs_B6_le (by simp; linarith)
  have hp : (10:ℝ)^(-s.re-5) ≤ 0.000005 := by
    have hb : (10:ℝ)^(-(1/3:ℝ)) ≤ 1/2 := by
      apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0:ℝ)<3)).mp
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    calc _ ≤ (10:ℝ)^(-(1/3:ℝ)-5) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = 10^(-(1/3:ℝ)) / 100000 := by rw [Real.rpow_sub (by norm_num)]; norm_num
         _ ≤ _ := by linarith only [hb]
  have hJ' : ‖J‖ ≤ 1/15120 * 0.000005 / 5.3 := by
    norm_num [sub_re] at hJ
    rw [show -s.re-6+1 = -s.re-5 by ring] at hJ
    refine hJ.trans ?_
    gcongr <;> linarith
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 6) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.5 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.5)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 6+z.re by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 14.2+s.im by linarith)]
  have hs : s ≠ 0 := by intro he; norm_num [he] at hl
  have hsum : (∑ n ∈ Finset.range (10+1), 1/(n:ℂ)^s) =
      (∑ n ∈ Finset.Icc 1 9, zetaTenTerm s n) + (10:ℂ)^(-s) := by
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, zetaTenTerm, Complex.cpow_neg, hs,
      Complex.zero_cpow, one_div]
  have hp1 : (10:ℂ)^(1-s) = 10*(10:ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_one]
  have hsub (k : ℕ) : (10:ℂ)^(-s-(k:ℂ)) = (10:ℂ)^(-s)/10^k := by
    rw [Complex.cpow_sub _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_natCast]
  have eq : riemannZeta s - (∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n) =
      -(s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * J) := by
    rw [Finset.sum_Icc_succ_top (show 1 ≤ 9+1 by decide)]
    norm_num only [Nat.reduceAdd] at *
    rw [h, hsum]
    norm_num only [Nat.cast_ofNat] at *
    rw [hp1]
    have h1 := hsub 1
    have h3 := hsub 3
    have h5 := hsub 5
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5
    rw [h1,h3,h5]
    simp only [zetaTenTerm, ite_true, Nat.cast_ofNat, zetaTenBoundary]
    dsimp only [J,B]
    ring
  rw [eq,norm_neg]
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  calc _ ≤ (15.5:ℝ)*15.5*15.5*15.5*15.5*15.5/2 * (1/15120*0.000005/5.3) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [add_re,add_im] <;> linarith
       _ ≤ _ := by norm_num


/-- The second through fourth logarithmic coefficients of the anchored Dirichlet
sum have norms at most one, six fifths and twelve fifths before factorial division. -/
theorem zeta_anchor_higher_coefficients :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let D := fun k : ℕ => ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)^k
    ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let z := fun n : ℕ => (n:ℂ)^(-a)
  have hmul (m n : ℕ) : z (m*n) = z m * z n := by
    dsimp only [z]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hlog (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
      Real.log ((m*n:ℕ):ℝ) = Real.log (m:ℝ) + Real.log (n:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
  have hb : (zetaTenBoundary a).re ∈ Icc 0.48057224 0.48057226 ∧
      (zetaTenBoundary a).im ∈ Icc (-0.58490412) (-0.58490409) := by
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply,Set.mem_Icc]
  obtain ⟨hbR,hbI⟩ := hb
  have b2 := zeta_anchor_prime_boxes 0
  change |(z 2).re-(-0.65870003)| ≤ 0.000004 ∧ |(z 2).im-(0.25712694)| ≤ 0.000004 ∧ |Real.log 2-(0.69314718)| ≤ 0.00000001 at b2
  obtain ⟨br,bi,bl⟩ := b2
  rw [abs_le] at br bi bl
  have hR2 : (z 2).re ∈ Icc (-0.65870404) (-0.65869602) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI2 : (z 2).im ∈ Icc (0.25712293) (0.25713095) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL2 : Real.log 2 ∈ Icc (0.69314716) (0.69314720) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b3 := zeta_anchor_prime_boxes 1
  change |(z 3).re-(-0.56800410)| ≤ 0.000004 ∧ |(z 3).im-(-0.10346341)| ≤ 0.000004 ∧ |Real.log 3-(1.09861229)| ≤ 0.00000001 at b3
  obtain ⟨br,bi,bl⟩ := b3
  rw [abs_le] at br bi bl
  have hR3 : (z 3).re ∈ Icc (-0.56800811) (-0.56800009) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI3 : (z 3).im ∈ Icc (-0.10346742) (-0.10345940) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL3 : Real.log 3 ∈ Icc (1.09861227) (1.09861231) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b5 := zeta_anchor_prime_boxes 2
  change |(z 5).re-(-0.32518777)| ≤ 0.000004 ∧ |(z 5).im-(0.30700637)| ≤ 0.000004 ∧ |Real.log 5-(1.60943791)| ≤ 0.00000001 at b5
  obtain ⟨br,bi,bl⟩ := b5
  rw [abs_le] at br bi bl
  have hR5 : (z 5).re ∈ Icc (-0.32519178) (-0.32518376) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI5 : (z 5).im ∈ Icc (0.30700236) (0.30701038) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL5 : Real.log 5 ∈ Icc (1.60943789) (1.60943793) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b7 := zeta_anchor_prime_boxes 3
  change |(z 7).re-(-0.27112366)| ≤ 0.000004 ∧ |(z 7).im-(-0.26334218)| ≤ 0.000004 ∧ |Real.log 7-(1.94591015)| ≤ 0.00000001 at b7
  obtain ⟨br,bi,bl⟩ := b7
  rw [abs_le] at br bi bl
  have hR7 : (z 7).re ∈ Icc (-0.27112767) (-0.27111965) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI7 : (z 7).im ∈ Icc (-0.26334619) (-0.26333817) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL7 : Real.log 7 ∈ Icc (1.94591013) (1.94591017) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have h4 := hmul 2 2
  norm_num only [Nat.reduceMul] at h4
  have g4 := hlog 2 2 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g4
  have hR4 : (z 4).re ∈ Icc (0.36776347) (0.36777947) := by
    rw [h4,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI4 : (z 4).im ∈ Icc (-0.33874705) (-0.33873105) := by
    rw [h4,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL4 : Real.log 4 ∈ Icc (1.38629426) (1.38629446) := by
    rw [g4]
    constructor <;> linarith only [hL2.1,hL2.2,hL2.1,hL2.2]
  have h6 := hmul 2 3
  norm_num only [Nat.reduceMul] at h6
  have g6 := hlog 2 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g6
  have hR6 : (z 6).re ∈ Icc (0.40073955) (0.40075555) := by
    rw [h6,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI6 : (z 6).im ∈ Icc (-0.07790580) (-0.07788980) := by
    rw [h6,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL6 : Real.log 6 ∈ Icc (1.79175937) (1.79175957) := by
    rw [g6]
    constructor <;> linarith only [hL2.1,hL2.2,hL3.1,hL3.2]
  have h8 := hmul 2 4
  norm_num only [Nat.reduceMul] at h8
  have g8 := hlog 2 4 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g8
  have hR8 : (z 8).re ∈ Icc (-0.15516914) (-0.15513514) := by
    rw [h8,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI8 : (z 8).im ∈ Icc (0.31767438) (0.31770838) := by
    rw [h8,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL8 : Real.log 8 ∈ Icc (2.07944134) (2.07944174) := by
    rw [g8]
    constructor <;> linarith only [hL2.1,hL2.2,hL4.1,hL4.2]
  have h9 := hmul 3 3
  norm_num only [Nat.reduceMul] at h9
  have g9 := hlog 3 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g9
  have hR9 : (z 9).re ∈ Icc (0.31191698) (0.31193098) := by
    rw [h9,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI9 : (z 9).im ∈ Icc (0.11752829) (0.11754229) := by
    rw [h9,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL9 : Real.log 9 ∈ Icc (2.19722448) (2.19722468) := by
    rw [g9]
    constructor <;> linarith only [hL3.1,hL3.2,hL3.1,hL3.2]
  have h10 := hmul 2 5
  norm_num only [Nat.reduceMul] at h10
  have g10 := hlog 2 5 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g10
  have hR10 : (z 10).re ∈ Icc (0.13525359) (0.13526959) := by
    rw [h10,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI10 : (z 10).im ∈ Icc (-0.28584764) (-0.28583164) := by
    rw [h10,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL10 : Real.log 10 ∈ Icc (2.30258499) (2.30258519) := by
    rw [g10]
    constructor <;> linarith only [hL2.1,hL2.2,hL5.1,hL5.2]
  have hCR : (z 10 * zetaTenBoundary a).re ∈ Icc (-0.10220182) (-0.10216982) := by
    rw [mul_re]
    dyadic_interval +kernel [prec := 32]
  have hCI : (z 10 * zetaTenBoundary a).im ∈ Icc (-0.21649766) (-0.21646566) := by
    rw [mul_im]
    dyadic_interval +kernel [prec := 32]
  let D := fun k : ℕ => ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)^k
  have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  have h2R_2 : (z 2).re*(Real.log 2)^2 ∈ Icc (-0.3172744) (-0.3156744) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_3 : (z 3).re*(Real.log 3)^2 ∈ Icc (-0.6863520) (-0.6847520) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_4 : (z 4).re*(Real.log 4)^2 ∈ Icc (0.7059876) (0.7075876) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_5 : (z 5).re*(Real.log 5)^2 ∈ Icc (-0.8431308) (-0.8415308) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_6 : (z 6).re*(Real.log 6)^2 ∈ Icc (1.2857607) (1.2873607) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_7 : (z 7).re*(Real.log 7)^2 ∈ Icc (-1.0274277) (-1.0258277) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_8 : (z 8).re*(Real.log 8)^2 ∈ Icc (-0.6716898) (-0.6700898) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_9 : (z 9).re*(Real.log 9)^2 ∈ Icc (1.5051053) (1.5067053) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^2 ∈ Icc (-0.5425788) (-0.5409788) := by
    dyadic_interval +kernel [prec := 30]
  have b2R : |(D 2).re| ≤ 0.59340 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^2+(z 3).re*(Real.log 3)^2+(z 4).re*(Real.log 4)^2+(z 5).re*(Real.log 5)^2+(z 6).re*(Real.log 6)^2+(z 7).re*(Real.log 7)^2+(z 8).re*(Real.log 8)^2+(z 9).re*(Real.log 9)^2+(z 10*zetaTenBoundary a).re*(Real.log 10)^2| ≤ 2967/5000
    rw [abs_le]
    constructor
    · linarith only [h2R_2.1,h2R_3.1,h2R_4.1,h2R_5.1,h2R_6.1,h2R_7.1,h2R_8.1,h2R_9.1,h2R_10.1]
    · linarith only [h2R_2.2,h2R_3.2,h2R_4.2,h2R_5.2,h2R_6.2,h2R_7.2,h2R_8.2,h2R_9.2,h2R_10.2]
  have h2I_2 : (z 2).im*(Real.log 2)^2 ∈ Icc (0.1227374) (0.1243374) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_3 : (z 3).im*(Real.log 3)^2 ∈ Icc (-0.1256751) (-0.1240751) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_4 : (z 4).im*(Real.log 4)^2 ∈ Icc (-0.6517928) (-0.6501928) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_5 : (z 5).im*(Real.log 5)^2 ∈ Icc (0.7944357) (0.7960357) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_6 : (z 6).im*(Real.log 6)^2 ∈ Icc (-0.2508833) (-0.2492833) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_7 : (z 7).im*(Real.log 7)^2 ∈ Icc (-0.9979626) (-0.9963626) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_8 : (z 8).im*(Real.log 8)^2 ∈ Icc (1.3729220) (1.3745220) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_9 : (z 9).im*(Real.log 9)^2 ∈ Icc (0.5666364) (0.5682364) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^2 ∈ Icc (-1.1485637) (-1.1469637) := by
    dyadic_interval +kernel [prec := 30]
  have b2I : |(D 2).im| ≤ 0.31995 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^2+(z 3).im*(Real.log 3)^2+(z 4).im*(Real.log 4)^2+(z 5).im*(Real.log 5)^2+(z 6).im*(Real.log 6)^2+(z 7).im*(Real.log 7)^2+(z 8).im*(Real.log 8)^2+(z 9).im*(Real.log 9)^2+(z 10*zetaTenBoundary a).im*(Real.log 10)^2| ≤ 6399/20000
    rw [abs_le]
    constructor
    · linarith only [h2I_2.1,h2I_3.1,h2I_4.1,h2I_5.1,h2I_6.1,h2I_7.1,h2I_8.1,h2I_9.1,h2I_10.1]
    · linarith only [h2I_2.2,h2I_3.2,h2I_4.2,h2I_5.2,h2I_6.2,h2I_7.2,h2I_8.2,h2I_9.2,h2I_10.2]
  have h3R_2 : (z 2).re*(Real.log 2)^3 ∈ Icc (-0.2201633) (-0.2185633) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_3 : (z 3).re*(Real.log 3)^3 ∈ Icc (-0.7539558) (-0.7523558) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_4 : (z 4).re*(Real.log 4)^3 ∈ Icc (0.9790157) (0.9806157) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_5 : (z 5).re*(Real.log 5)^3 ∈ Icc (-1.3564791) (-1.3548791) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_6 : (z 6).re*(Real.log 6)^3 ∈ Icc (2.3044074) (2.3060074) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_7 : (z 7).re*(Real.log 7)^3 ∈ Icc (-1.9985253) (-1.9969253) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_8 : (z 8).re*(Real.log 8)^3 ∈ Icc (-1.3958762) (-1.3942762) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_9 : (z 9).re*(Real.log 9)^3 ∈ Icc (3.3080121) (3.3096121) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^3 ∈ Icc (-1.2482918) (-1.2466918) := by
    dyadic_interval +kernel [prec := 30]
  have b3R : |(D 3).re| ≤ 0.38366 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^3+(z 3).re*(Real.log 3)^3+(z 4).re*(Real.log 4)^3+(z 5).re*(Real.log 5)^3+(z 6).re*(Real.log 6)^3+(z 7).re*(Real.log 7)^3+(z 8).re*(Real.log 8)^3+(z 9).re*(Real.log 9)^3+(z 10*zetaTenBoundary a).re*(Real.log 10)^3| ≤ 19183/50000
    rw [abs_le]
    constructor
    · linarith only [h3R_2.1,h3R_3.1,h3R_4.1,h3R_5.1,h3R_6.1,h3R_7.1,h3R_8.1,h3R_9.1,h3R_10.1]
    · linarith only [h3R_2.2,h3R_3.2,h3R_4.2,h3R_5.2,h3R_6.2,h3R_7.2,h3R_8.2,h3R_9.2,h3R_10.2]
  have h3I_2 : (z 2).im*(Real.log 2)^3 ∈ Icc (0.0848296) (0.0864296) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_3 : (z 3).im*(Real.log 3)^3 ∈ Icc (-0.1379893) (-0.1363893) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_4 : (z 4).im*(Real.log 4)^3 ∈ Icc (-0.9032676) (-0.9016676) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_5 : (z 5).im*(Real.log 5)^3 ∈ Icc (1.2790824) (1.2806824) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_6 : (z 6).im*(Real.log 6)^3 ∈ Icc (-0.4488891) (-0.4472891) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_7 : (z 7).im*(Real.log 7)^3 ∈ Icc (-1.9411889) (-1.9395889) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_8 : (z 8).im*(Real.log 8)^3 ∈ Icc (2.8557746) (2.8573746) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_9 : (z 9).im*(Real.log 9)^3 ∈ Icc (1.2459851) (1.2475851) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^3 ∈ Icc (-2.6436236) (-2.6420236) := by
    dyadic_interval +kernel [prec := 30]
  have b3I : |(D 3).im| ≤ 0.61109 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^3+(z 3).im*(Real.log 3)^3+(z 4).im*(Real.log 4)^3+(z 5).im*(Real.log 5)^3+(z 6).im*(Real.log 6)^3+(z 7).im*(Real.log 7)^3+(z 8).im*(Real.log 8)^3+(z 9).im*(Real.log 9)^3+(z 10*zetaTenBoundary a).im*(Real.log 10)^3| ≤ 61109/100000
    rw [abs_le]
    constructor
    · linarith only [h3I_2.1,h3I_3.1,h3I_4.1,h3I_5.1,h3I_6.1,h3I_7.1,h3I_8.1,h3I_9.1,h3I_10.1]
    · linarith only [h3I_2.2,h3I_3.2,h3I_4.2,h3I_5.2,h3I_6.2,h3I_7.2,h3I_8.2,h3I_9.2,h3I_10.2]
  have h4R_2 : (z 2).re*(Real.log 2)^4 ∈ Icc (-0.1528511) (-0.1512511) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_3 : (z 3).re*(Real.log 3)^4 ∈ Icc (-0.8282262) (-0.8266262) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_4 : (z 4).re*(Real.log 4)^4 ∈ Icc (1.3575130) (1.3591130) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_5 : (z 5).re*(Real.log 5)^4 ∈ Icc (-2.1826813) (-2.1810813) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_6 : (z 6).re*(Real.log 6)^4 ∈ Icc (4.1295771) (4.1311771) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_7 : (z 7).re*(Real.log 7)^4 ∈ Icc (-3.8881939) (-3.8865939) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_8 : (z 8).re*(Real.log 8)^4 ∈ Icc (-2.9017794) (-2.9001794) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_9 : (z 9).re*(Real.log 9)^4 ∈ Icc (7.2694033) (7.2710033) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^4 ∈ Icc (-2.8732559) (-2.8716559) := by
    dyadic_interval +kernel [prec := 30]
  have b4R : |(D 4).re| ≤ 0.07229 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^4+(z 3).re*(Real.log 3)^4+(z 4).re*(Real.log 4)^4+(z 5).re*(Real.log 5)^4+(z 6).re*(Real.log 6)^4+(z 7).re*(Real.log 7)^4+(z 8).re*(Real.log 8)^4+(z 9).re*(Real.log 9)^4+(z 10*zetaTenBoundary a).re*(Real.log 10)^4| ≤ 7229/100000
    rw [abs_le]
    constructor
    · linarith only [h4R_2.1,h4R_3.1,h4R_4.1,h4R_5.1,h4R_6.1,h4R_7.1,h4R_8.1,h4R_9.1,h4R_10.1]
    · linarith only [h4R_2.2,h4R_3.2,h4R_4.2,h4R_5.2,h4R_6.2,h4R_7.2,h4R_8.2,h4R_9.2,h4R_10.2]
  have h4I_2 : (z 2).im*(Real.log 2)^4 ∈ Icc (0.0585539) (0.0601539) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_3 : (z 3).im*(Real.log 3)^4 ∈ Icc (-0.1515178) (-0.1499178) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_4 : (z 4).im*(Real.log 4)^4 ∈ Icc (-1.2518858) (-1.2502858) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_5 : (z 5).im*(Real.log 5)^4 ∈ Icc (2.0590913) (2.0606913) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_6 : (z 6).im*(Real.log 6)^4 ∈ Icc (-0.8036678) (-0.8020678) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_7 : (z 7).im*(Real.log 7)^4 ∈ Icc (-3.7766224) (-3.7750224) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_8 : (z 8).im*(Real.log 8)^4 ∈ Icc (5.9392800) (5.9408800) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_9 : (z 9).im*(Real.log 9)^4 ∈ Icc (2.7386669) (2.7402669) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^4 ∈ Icc (-6.0861262) (-6.0845262) := by
    dyadic_interval +kernel [prec := 30]
  have b4I : |(D 4).im| ≤ 1.27603 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^4+(z 3).im*(Real.log 3)^4+(z 4).im*(Real.log 4)^4+(z 5).im*(Real.log 5)^4+(z 6).im*(Real.log 6)^4+(z 7).im*(Real.log 7)^4+(z 8).im*(Real.log 8)^4+(z 9).im*(Real.log 9)^4+(z 10*zetaTenBoundary a).im*(Real.log 10)^4| ≤ 127603/100000
    rw [abs_le]
    constructor
    · linarith only [h4I_2.1,h4I_3.1,h4I_4.1,h4I_5.1,h4I_6.1,h4I_7.1,h4I_8.1,h4I_9.1,h4I_10.1]
    · linarith only [h4I_2.2,h4I_3.2,h4I_4.2,h4I_5.2,h4I_6.2,h4I_7.2,h4I_8.2,h4I_9.2,h4I_10.2]
  change ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4
  refine ⟨?_,?_,?_⟩
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 2),b2R,b2I]
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 3),b3R,b3I]
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 4),b4R,b4I]

end LeanLab.HelfgottMajor
