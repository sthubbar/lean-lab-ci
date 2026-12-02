import LeanLab.HelfgottMajor.ZetaTenCutoff748

/-! A cutoff twelve evaluation at the upper endpoint of the first zero box.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- The twelve term endpoint evaluation has error at most one ten thousandth. -/
theorem zeta_twelve_endpoint_error :
    let s : ℂ := 1/2+(14.135:ℂ)*I
    let B : ℂ := 12/(s-1)+1/2+s/144-s*(s+1)*(s+2)/(720*12^3)+s*(s+1)*(s+2)*(s+3)*(s+4)/(30240*12^5)
    ‖riemannZeta s-(∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1))‖ ≤ 0.0001 := by
  let s : ℂ := 1/2+(14.135:ℂ)*I
  let B : ℂ := 12/(s-1)+1/2+s/144-s*(s+1)*(s+2)/(720*12^3)+s*(s+1)*(s+2)*(s+3)*(s+4)/(30240*12^5)
  have hr : s.re=1/2 := by norm_num [s]
  have hi : s.im=14.135 := by norm_num [s]
  have hne : s ≠ 1 := by intro he; simp [he] at hr
  have h := zeta_em6_at_cutoff (N := 12) (by decide) (by linarith : 0 < s.re) hne
  let K := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
    1/2*(Int.fract x)^2 + 1/42)/360
  let J := ∫ x in Ioi (12 : ℝ), (K x : ℂ) * (x:ℂ)^(-s-6)
  have hJ : ‖J‖ ≤ 1/15120 * (12:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
    ZetaLineEMN1129.norm_weight_int_le_N (N := 12) (by decide) (by fun_prop)
      SplitZetaEM6.abs_B6_le (by simp; linarith)
  have hp : (12:ℝ)^(-(11/2:ℝ)) ≤ 0.00000119 := by
    rw [show -(11/2:ℝ) = -(5+(1/2:ℝ)) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
    have hroot : 3.4 ≤ Real.sqrt 12 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have he := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3.4) hroot)
    rw [one_div] at he
    linarith only [he]
  have hJ' : ‖J‖ ≤ 1/15120 * 0.00000119 / (11/2) := by
    norm_num [sub_re,hr] at hJ
    convert hJ.trans _ using 1
    gcongr
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 5.5) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.3)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 5.5+z.re by linarith),
      mul_nonneg (show 0 ≤ 14.135-s.im by linarith) (show 0 ≤ 14.135+s.im by linarith)]
  have hs : s ≠ 0 := by intro he; simp [he] at hr
  have hsum : (∑ n ∈ Finset.range (12+1), 1/(n:ℂ)^s) =
      (∑ n ∈ Finset.Icc (1:ℕ) 11, (n:ℂ)^(-s)*(if n=12 then B else 1)) + (12:ℂ)^(-s) := by
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, Complex.cpow_neg, hs,
      Complex.zero_cpow, one_div]
  have hp1 : (12:ℂ)^(1-s) = 12*(12:ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (12:ℂ) ≠ 0), Complex.cpow_one]
  have hsub (k : ℕ) : (12:ℂ)^(-s-(k:ℂ)) = (12:ℂ)^(-s)/12^k := by
    rw [Complex.cpow_sub _ _ (by norm_num : (12:ℂ) ≠ 0), Complex.cpow_natCast]
  have eq : riemannZeta s - (∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1)) =
      -(s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * J) := by
    rw [Finset.sum_Icc_succ_top (show 1 ≤ 11+1 by decide)]
    norm_num only [Nat.reduceAdd] at *
    rw [h, hsum]
    norm_num only [Nat.cast_ofNat] at *
    rw [hp1]
    have h1 := hsub 1
    have h3 := hsub 3
    have h5 := hsub 5
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5
    rw [h1,h3,h5]
    simp only [ ite_true, Nat.cast_ofNat, B]
    dsimp only [J,K,B]
    ring
  change ‖riemannZeta s-(∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1))‖ ≤ 0.0001
  rw [eq,norm_neg]
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  calc _ ≤ (15.3:ℝ)*15.3*15.3*15.3*15.3*15.3/2 * (1/15120*0.00000119/(11/2)) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [hr,add_re,add_im]
       _ ≤ _ := by norm_num


/-- Certified coordinates of the five prime powers at height 14.135.
Every integer up to twelve factors over these primes. -/
theorem zeta_endpoint_prime_boxes :
    let s : ℂ := 1/2 + (14.135:ℂ)*I
    let p : Fin 5 → ℕ := ![2, 3, 5, 7, 11]
    let R : Fin 5 → ℝ := ![-0.65852165, -0.56811742, -0.32469325, -0.27163559, -0.23758594]
    let S : Fin 5 → ℝ := ![0.25758346, -0.10283933, 0.30752934, -0.26281410, -0.18563947]
    let L : Fin 5 → ℝ := ![0.69314718, 1.09861229, 1.60943791, 1.94591015, 2.39789527]
    ∀ j, |(((p j : ℕ):ℂ)^(-s)).re - R j| ≤ 0.000002 ∧
      |(((p j : ℕ):ℂ)^(-s)).im - S j| ≤ 0.000002 ∧
      |Real.log (p j) - L j| ≤ 0.00000001 := by
  let s : ℂ := 1/2 + (14.135:ℂ)*I
  have h7 := (zeta_anchor_prime_boxes 3).2.2
  change |Real.log 7-1.94591015| ≤ 0.00000001 at h7
  have h11 : |Real.log 11-2.39789527| ≤ 0.00000001 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1/12) (by norm_num) 10
    norm_num [Finset.sum_range_succ] at h
    have he : Real.log 11 = Real.log (11/12) + Real.log 3 + 2*Real.log 2 := by
      rw [show (11:ℝ)=11/12*3*2^2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
      norm_num
    rw [abs_le] at *
    rw [he]
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_three_lt_d9]
  have hpi : Real.pi ∈ Icc 3.14159265358 3.14159265360 :=
    ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩
  let P := fun z : ℝ => 362880 - 181440*z^2 + 15120*z^4 - 504*z^6 + 9*z^8
  let Q := fun z : ℝ => 362880*z - 60480*z^3 + 3024*z^5 - 72*z^7 + z^9
  have evaluate (n k : ℕ) (hn : 0 < n) (hk : (-1:ℝ)^k = -1)
      (l r v dl dh al ah : ℝ) (hlog : |Real.log n-l| ≤ 0.00000001)
      (hangle : ∀ z b : ℝ, |z-l| ≤ 0.00000001 → b ∈ Icc 3.14159265358 3.14159265360 →
        14.135*z-k*b ∈ Icc dl dh)
      (hd : -1 ≤ dl ∧ dh ≤ 1) (ha : 0 ≤ al ∧ 0 ≤ ah ∧ al^2*n ≤ 1 ∧ 1 ≤ ah^2*n)
      (hnum : ∀ d a e f : ℝ, d ∈ Icc dl dh → a ∈ Icc al ah → |e| ≤ 0.11 → |f| ≤ 0.11 →
        |-a*(P d + e) - 362880*r| ≤ 362880*0.000002 ∧
        |a*(Q d + f) - 362880*v| ≤ 362880*0.000002) :
      |((n:ℂ)^(-s)).re-r| ≤ 0.000002 ∧ |((n:ℂ)^(-s)).im-v| ≤ 0.000002 ∧
        |Real.log n-l| ≤ 0.00000001 := by
    let a := (n:ℝ)^(-(1/2:ℝ))
    let d := 14.135*Real.log n-k*Real.pi
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hapos : 0 ≤ a := by dsimp [a]; positivity
    have hasq : a^2*n = 1 := by
      dsimp [a]
      rw [Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow]
      field_simp
      nlinarith [Real.sq_sqrt hn'.le]
    have hA : a ∈ Icc al ah := by
      rcases ha with ⟨ha,hb,ha',hb'⟩
      exact ⟨(sq_le_sq₀ ha hapos).mp ((mul_le_mul_iff_left₀ hn').mp (ha'.trans hasq.ge)),
        (sq_le_sq₀ hapos hb).mp ((mul_le_mul_iff_left₀ hn').mp (hasq.le.trans hb'))⟩
    have hD : d ∈ Icc dl dh := hangle _ _ hlog hpi
    obtain ⟨hco,hsi⟩ := zeta_phase_taylor_nine
      (d := d) (abs_le.mpr ⟨hd.1.trans hD.1, hD.2.trans hd.2⟩)
    obtain ⟨hr,hi⟩ := hnum d a _ _ hD hA hco hsi
    change _ ≤ _ at hr hi
    have hcs : Real.cos d = -Real.cos (14.135*Real.log n) := by
      dsimp [d]; rw [Real.cos_sub_nat_mul_pi, hk, neg_one_mul]
    have hss : Real.sin d = -Real.sin (14.135*Real.log n) := by
      dsimp [d]; rw [Real.sin_sub_nat_mul_pi, hk, neg_one_mul]
    have hv := ZetaLineEMN1129.cpow_neg_line (x := n) hn' 14.135
    rw [Complex.ofReal_natCast] at hv
    change (n:ℂ)^(-s) = _ at hv
    rw [hv]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, neg_zero,
      mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add, mul_neg]
    dsimp only [P,Q] at hr hi
    rw [hcs] at hr
    rw [hss] at hi
    change |a*_ -r| ≤ _ ∧ |-(a*_) -v| ≤ _ ∧ _
    rw [abs_le] at hr hi
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,hlog⟩ <;> linarith only [hr.1,hr.2,hi.1,hi.2]
  dsimp only
  intro i
  fin_cases i
  · refine evaluate 2 3 (by decide) (by norm_num) (0.69314718) (-0.65852165) (0.25758346) (0.37285719) (0.37285769) (0.70710673) (0.70710683) ?_ ?_ ?_ ?_ ?_
    · rw [abs_le]; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    · intro z b hz hb
      rw [abs_le] at hz
      have hz' : z ∈ Icc (0.69314718-0.00000001) (0.69314718+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
    · norm_num
    · norm_num
    · intro d a e f hd ha he hf
      rw [abs_le] at he hf
      have he' : e ∈ Icc (-0.11) 0.11 := he
      have hf' : f ∈ Icc (-0.11) 0.11 := hf
      dsimp only [P,Q]
      dyadic_interval +kernel [prec := 30]
  · refine evaluate 3 5 (by decide) (by norm_num) (1.09861229) (-0.56811742) (-0.10283933) (-0.17907882) (-0.17907832) (0.57735022) (0.57735032) ?_ ?_ ?_ ?_ ?_
    · rw [abs_le]; constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]
    · intro z b hz hb
      rw [abs_le] at hz
      have hz' : z ∈ Icc (1.09861229-0.00000001) (1.09861229+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
    · norm_num
    · norm_num
    · intro d a e f hd ha he hf
      rw [abs_le] at he hf
      have he' : e ∈ Icc (-0.11) 0.11 := he
      have hf' : f ∈ Icc (-0.11) 0.11 := hf
      dsimp only [P,Q]
      dyadic_interval +kernel [prec := 30]
  · refine evaluate 5 7 (by decide) (by norm_num) (1.60943791) (-0.32469325) (0.30752934) (0.75825607) (0.75825657) (0.44721355) (0.44721365) ?_ ?_ ?_ ?_ ?_
    · rw [abs_le]; constructor <;> linarith [Real.log_five_gt_d9, Real.log_five_lt_d9]
    · intro z b hz hb
      rw [abs_le] at hz
      have hz' : z ∈ Icc (1.60943791-0.00000001) (1.60943791+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
    · norm_num
    · norm_num
    · intro d a e f hd ha he hf
      rw [abs_le] at he hf
      have he' : e ∈ Icc (-0.11) 0.11 := he
      have hf' : f ∈ Icc (-0.11) 0.11 := hf
      dsimp only [P,Q]
      dyadic_interval +kernel [prec := 30]
  · refine evaluate 7 9 (by decide) (by norm_num) (1.94591015) (-0.27163559) (-0.26281410) (-0.76889418) (-0.76889368) (0.37796442) (0.37796452) ?_ ?_ ?_ ?_ ?_
    · exact h7
    · intro z b hz hb
      rw [abs_le] at hz
      have hz' : z ∈ Icc (1.94591015-0.00000001) (1.94591015+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
    · norm_num
    · norm_num
    · intro d a e f hd ha he hf
      rw [abs_le] at he hf
      have he' : e ∈ Icc (-0.11) 0.11 := he
      have hf' : f ∈ Icc (-0.11) 0.11 := hf
      dsimp only [P,Q]
      dyadic_interval +kernel [prec := 30]
  · refine evaluate 11 11 (by decide) (by norm_num) (2.39789527) (-0.23758594) (-0.18563947) (-0.66326976) (-0.66326926) (0.30151129) (0.30151139) ?_ ?_ ?_ ?_ ?_
    · exact h11
    · intro z b hz hb
      rw [abs_le] at hz
      have hz' : z ∈ Icc (2.39789527-0.00000001) (2.39789527+0.00000001) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [hz.1,hz.2,hb.1,hb.2]
    · norm_num
    · norm_num
    · intro d a e f hd ha he hf
      rw [abs_le] at he hf
      have he' : e ∈ Icc (-0.11) 0.11 := he
      have hf' : f ∈ Icc (-0.11) 0.11 := hf
      dsimp only [P,Q]
      dyadic_interval +kernel [prec := 30]

/-- The imaginary part of the twelve term endpoint approximation is at least 0.00015. -/
theorem zeta_twelve_endpoint_im_lower :
    let s : ℂ := 1/2+(14.135:ℂ)*I
    let B : ℂ := 12/(s-1)+1/2+s/144-s*(s+1)*(s+2)/(720*12^3)+s*(s+1)*(s+2)*(s+3)*(s+4)/(30240*12^5)
    0.00015 ≤ (∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1)).im := by
  let s : ℂ := 1/2+(14.135:ℂ)*I
  let B : ℂ := 12/(s-1)+1/2+s/144-s*(s+1)*(s+2)/(720*12^3)+s*(s+1)*(s+2)*(s+3)*(s+4)/(30240*12^5)
  let z := fun n : ℕ => (n:ℂ)^(-s)
  have hmul (m n : ℕ) : z (m*n) = z m*z n := by
    dsimp only [z]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  have hBR : B.re ∈ Icc (0.47426373) (0.47426379) := by norm_num [s,B,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,Complex.normSq_apply,Set.mem_Icc]
  have hBI : B.im ∈ Icc (-0.74747766) (-0.74747760) := by norm_num [s,B,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,Complex.normSq_apply,Set.mem_Icc]
  have b2 := zeta_endpoint_prime_boxes 0
  change |(z 2).re-(-0.65852165)| ≤ 0.000002 ∧ |(z 2).im-(0.25758346)| ≤ 0.000002 ∧ _ at b2
  have hR2 : (z 2).re ∈ Icc (-0.65852366) (-0.65851964) := by
    have hv := abs_le.mp b2.1
    constructor <;> linarith only [hv.1,hv.2]
  have hI2 : (z 2).im ∈ Icc (0.25758145) (0.25758547) := by
    have hv := abs_le.mp b2.2.1
    constructor <;> linarith only [hv.1,hv.2]
  have b3 := zeta_endpoint_prime_boxes 1
  change |(z 3).re-(-0.56811742)| ≤ 0.000002 ∧ |(z 3).im-(-0.10283933)| ≤ 0.000002 ∧ _ at b3
  have hR3 : (z 3).re ∈ Icc (-0.56811943) (-0.56811541) := by
    have hv := abs_le.mp b3.1
    constructor <;> linarith only [hv.1,hv.2]
  have hI3 : (z 3).im ∈ Icc (-0.10284134) (-0.10283732) := by
    have hv := abs_le.mp b3.2.1
    constructor <;> linarith only [hv.1,hv.2]
  have b5 := zeta_endpoint_prime_boxes 2
  change |(z 5).re-(-0.32469325)| ≤ 0.000002 ∧ |(z 5).im-(0.30752934)| ≤ 0.000002 ∧ _ at b5
  have hR5 : (z 5).re ∈ Icc (-0.32469526) (-0.32469124) := by
    have hv := abs_le.mp b5.1
    constructor <;> linarith only [hv.1,hv.2]
  have hI5 : (z 5).im ∈ Icc (0.30752733) (0.30753135) := by
    have hv := abs_le.mp b5.2.1
    constructor <;> linarith only [hv.1,hv.2]
  have b7 := zeta_endpoint_prime_boxes 3
  change |(z 7).re-(-0.27163559)| ≤ 0.000002 ∧ |(z 7).im-(-0.26281410)| ≤ 0.000002 ∧ _ at b7
  have hR7 : (z 7).re ∈ Icc (-0.27163760) (-0.27163358) := by
    have hv := abs_le.mp b7.1
    constructor <;> linarith only [hv.1,hv.2]
  have hI7 : (z 7).im ∈ Icc (-0.26281611) (-0.26281209) := by
    have hv := abs_le.mp b7.2.1
    constructor <;> linarith only [hv.1,hv.2]
  have b11 := zeta_endpoint_prime_boxes 4
  change |(z 11).re-(-0.23758594)| ≤ 0.000002 ∧ |(z 11).im-(-0.18563947)| ≤ 0.000002 ∧ _ at b11
  have hR11 : (z 11).re ∈ Icc (-0.23758795) (-0.23758393) := by
    have hv := abs_le.mp b11.1
    constructor <;> linarith only [hv.1,hv.2]
  have hI11 : (z 11).im ∈ Icc (-0.18564148) (-0.18563746) := by
    have hv := abs_le.mp b11.2.1
    constructor <;> linarith only [hv.1,hv.2]
  have h4 := hmul 2 2
  norm_num only [Nat.reduceMul] at h4
  have hR4 : (z 4).re ∈ Icc (0.36729753) (0.36730553) := by
    rw [h4,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI4 : (z 4).im ∈ Icc (-0.33925257) (-0.33924457) := by
    rw [h4,mul_im]
    dyadic_interval +kernel [prec := 36]
  have h6 := hmul 2 3
  norm_num only [Nat.reduceMul] at h6
  have hR6 : (z 6).re ∈ Icc (0.40060333) (0.40061133) := by
    rw [h6,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI6 : (z 6).im ∈ Icc (-0.07861972) (-0.07861172) := by
    rw [h6,mul_im]
    dyadic_interval +kernel [prec := 36]
  have h8 := hmul 2 4
  norm_num only [Nat.reduceMul] at h8
  have hR8 : (z 8).re ∈ Icc (-0.15449869) (-0.15448369) := by
    rw [h8,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI8 : (z 8).im ∈ Icc (0.31800582) (0.31802082) := by
    rw [h8,mul_im]
    dyadic_interval +kernel [prec := 36]
  have h9 := hmul 3 3
  norm_num only [Nat.reduceMul] at h9
  have hR9 : (z 9).re ∈ Icc (0.31217798) (0.31218498) := by
    rw [h9,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI9 : (z 9).im ∈ Icc (0.11684613) (0.11685313) := by
    rw [h9,mul_im]
    dyadic_interval +kernel [prec := 36]
  have h10 := hmul 2 5
  norm_num only [Nat.reduceMul] at h10
  have hR10 : (z 10).re ∈ Icc (0.13459906) (0.13460706) := by
    rw [h10,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI10 : (z 10).im ∈ Icc (-0.28615434) (-0.28614634) := by
    rw [h10,mul_im]
    dyadic_interval +kernel [prec := 36]
  have h12 := hmul 3 4
  norm_num only [Nat.reduceMul] at h12
  have hR12 : (z 12).re ∈ Icc (-0.24356449) (-0.24355249) := by
    rw [h12,mul_re]
    dyadic_interval +kernel [prec := 36]
  have hI12 : (z 12).im ∈ Icc (0.15495398) (0.15496598) := by
    rw [h12,mul_im]
    dyadic_interval +kernel [prec := 36]
  have hC : (z 12*B).im ∈ Icc (0.25553842) (0.25555442) := by
    rw [mul_im]
    dyadic_interval +kernel [prec := 36]
  have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  change 0.00015 ≤ (∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1)).im
  simp only [im_sum]
  norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
    Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
    Nat.cast_ofNat, one_im, zero_add]
  change 3/20000 ≤ (z 2).im+(z 3).im+(z 4).im+(z 5).im+(z 6).im+(z 7).im+(z 8).im+(z 9).im+(z 10).im+(z 11).im+(z 12*B).im
  linarith only [hI2.1,hI3.1,hI4.1,hI5.1,hI6.1,hI7.1,hI8.1,hI9.1,hI10.1,hI11.1,hC.1]

/-- The imaginary part of zeta is positive at the right endpoint of the first zero box. -/
theorem zeta_upper_endpoint_im_pos :
    0 < (riemannZeta (1/2+(14.135:ℂ)*I)).im := by
  let s : ℂ := 1/2+(14.135:ℂ)*I
  let B : ℂ := 12/(s-1)+1/2+s/144-s*(s+1)*(s+2)/(720*12^3)+
    s*(s+1)*(s+2)*(s+3)*(s+4)/(30240*12^5)
  let M := ∑ n ∈ Finset.Icc (1:ℕ) 12, (n:ℂ)^(-s)*(if n=12 then B else 1)
  have he : ‖riemannZeta s-M‖ ≤ 0.0001 := zeta_twelve_endpoint_error
  have hm : 0.00015 ≤ M.im := zeta_twelve_endpoint_im_lower
  have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans he)).1
  rw [sub_im] at hi
  change 0 < (riemannZeta s).im
  linarith only [hm,hi]

end LeanLab.HelfgottMajor
