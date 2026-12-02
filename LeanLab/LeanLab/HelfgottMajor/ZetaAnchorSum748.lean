import LeanLab.HelfgottMajor.ZetaTenCutoff748

/-! Critical line estimates near the first zeta zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- The ten anchored terms have small norm in sum and explicit signed Taylor coefficients. -/
theorem zeta_ten_anchor_estimates :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ 0.00085) ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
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
  have s2 : (z 2).re * Real.log 2 ≤ -0.4563761 := by
    dyadic_interval +kernel [prec := 32]
  have c2 : -(z 2).im * (Real.log 2)^2 / 2 ≤ -0.0614687 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s3 : (z 3).re * Real.log 3 ≤ -0.6238163 := by
    dyadic_interval +kernel [prec := 32]
  have c3 : -(z 3).im * (Real.log 3)^2 / 2 ≤ 0.0627375 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s4 : (z 4).re * Real.log 4 ≤ 0.5100395 := by
    dyadic_interval +kernel [prec := 32]
  have c4 : -(z 4).im * (Real.log 4)^2 / 2 ≤ 0.3257964 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s5 : (z 5).re * Real.log 5 ≤ -0.5231695 := by
    dyadic_interval +kernel [prec := 32]
  have c5 : -(z 5).im * (Real.log 5)^2 / 2 ≤ -0.3973178 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s6 : (z 6).re * Real.log 6 ≤ 0.7182432 := by
    dyadic_interval +kernel [prec := 32]
  have c6 : -(z 6).im * (Real.log 6)^2 / 2 ≤ 0.1253416 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s7 : (z 7).re * Real.log 7 ≤ -0.5273823 := by
    dyadic_interval +kernel [prec := 32]
  have c7 : -(z 7).im * (Real.log 7)^2 / 2 ≤ 0.4988813 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s8 : (z 8).re * Real.log 8 ≤ -0.3224298 := by
    dyadic_interval +kernel [prec := 32]
  have c8 : -(z 8).im * (Real.log 8)^2 / 2 ≤ -0.6865610 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s9 : (z 9).re * Real.log 9 ≤ 0.6855670 := by
    dyadic_interval +kernel [prec := 32]
  have c9 : -(z 9).im * (Real.log 9)^2 / 2 ≤ -0.2834182 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s10 : (z 10 * zetaTenBoundary a).re * Real.log 10 ≤ -0.2350915 := by
    dyadic_interval +kernel [prec := 32]
  have c10 : -(z 10 * zetaTenBoundary a).im * (Real.log 10)^2 / 2 ≤ 0.5741819 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  constructor
  · change ‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ _
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [re_sum, im_sum]
    norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
      zetaTenTerm, Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
      Nat.cast_ofNat, one_im, one_re, zero_add]
    change |1+(z 2).re+(z 3).re+(z 4).re+(z 5).re+(z 6).re+(z 7).re+(z 8).re+(z 9).re+(z 10*zetaTenBoundary a).re|+
      |(z 2).im+(z 3).im+(z 4).im+(z 5).im+(z 6).im+(z 7).im+(z 8).im+(z 9).im+(z 10*zetaTenBoundary a).im| ≤ 17/20000
    rw [abs_of_nonneg (by linarith only [hR2.1,hR3.1,hR4.1,hR5.1,hR6.1,hR7.1,hR8.1,hR9.1,hCR.1]),abs_of_nonpos (by linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2])]
    linarith only [hR2.2,hR3.2,hR4.2,hR5.2,hR6.2,hR7.2,hR8.2,hR9.2,hCR.2,hI2.1,hI3.1,hI4.1,hI5.1,hI6.1,hI7.1,hI8.1,hI9.1,hCI.1]
  change (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3
  norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
    zetaTenTerm,Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
    Nat.cast_ofNat, one_im, one_re, Real.log_one, mul_zero, zero_pow, zero_div, neg_zero,
    zero_add, zero_mul]
  change (z 2).im + (z 3).im + (z 4).im + (z 5).im + (z 6).im + (z 7).im + (z 8).im + (z 9).im + (z 10 * zetaTenBoundary a).im ≤ -(7/20000) ∧
    (z 2).re*Real.log 2 + (z 3).re*Real.log 3 + (z 4).re*Real.log 4 + (z 5).re*Real.log 5 + (z 6).re*Real.log 6 + (z 7).re*Real.log 7 + (z 8).re*Real.log 8 + (z 9).re*Real.log 9 + (z 10 * zetaTenBoundary a).re*Real.log 10 ≤ -(3/4) ∧
    -(z 2).im*(Real.log 2)^2/2 + -(z 3).im*(Real.log 3)^2/2 + -(z 4).im*(Real.log 4)^2/2 + -(z 5).im*(Real.log 5)^2/2 + -(z 6).im*(Real.log 6)^2/2 + -(z 7).im*(Real.log 7)^2/2 + -(z 8).im*(Real.log 8)^2/2 + -(z 9).im*(Real.log 9)^2/2 + -(z 10 * zetaTenBoundary a).im*(Real.log 10)^2/2 ≤ 3/10
  refine ⟨?_,?_,?_⟩
  · linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2]
  · linarith only [s2,s3,s4,s5,s6,s7,s8,s9,s10]
  · linarith only [c2,c3,c4,c5,c6,c7,c8,c9,c10]

/-- The imaginary part, slope and quadratic Taylor coefficient of the ten
anchored terms have explicit one sided bounds. -/
theorem zeta_ten_anchor_coefficients :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
  exact zeta_ten_anchor_estimates.2

end LeanLab.HelfgottMajor
