import LeanLab.HelfgottMajor.ZetaLineEMN1129

/-! Explicit zeta estimates near the first zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor

open Complex Set MeasureTheory
open Feed1122ZetaEM4

/-- The three term Euler Maclaurin formula for zeta with any positive integer cutoff.
Two integrations by parts expose the sixth Bernoulli remainder. -/
theorem zeta_em6_at_cutoff {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) +
      s*(s+1)*(s+2)*(s+3)*(s+4)/30240 * (N:ℂ)^(-s-5) -
      s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
          1/2*(Int.fract x)^2 + 1/42)/360 : ℝ) : ℂ) * (x : ℂ)^(-s-6) := by
  have hfive :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
          (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
        (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
          5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
    have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
      have := ContinuousOn.comp_fract''
        (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
        (by fun_prop) (by norm_num)
      exact this
    have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 -
        5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
        (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
        (Ioi x) x := by
      intro x
      have hf := hasDerivWithinAt_fract x
      have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
        ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
      convert this using 1
      simp
      ring
    have h := ZetaLineEMN1129.ibp_genN hN hc hd (by fun_prop) (by fun_prop) SplitZetaEM6.abs_B5_le Feed1122ZetaEM4.abs_B4_le
      (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
    have e : (-s - 4 - 1) = -s - 5 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  have hsix :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
          5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
        -(N:ℂ)^(-s-5) / 15120 + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 -
          3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
          1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
    have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
        5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
      have := ContinuousOn.comp_fract''
        (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
        (by fun_prop) (by norm_num)
      exact this
    have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 -
        3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
        1 / 42) / 360)
        (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 -
          1 / 6 * Int.fract x) / 60) (Ioi x) x := by
      intro x
      have hf := hasDerivWithinAt_fract x
      have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
        ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
        (1 / 42 : ℝ))).div_const 360
      convert this using 1
      simp
      ring
    have h := ZetaLineEMN1129.ibp_genN hN hc hd (by fun_prop) (by fun_prop) SplitZetaEM6.abs_B6_le SplitZetaEM6.abs_B5_le
      (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
    have e : (-s - 5 - 1) = -s - 6 := by ring
    rw [e] at h
    push_cast at h ⊢
    linear_combination h
  rw [ZetaLineEMN1129.riemannZeta_eq_EM4N hN hs h1, hfive, hsix]
  ring

/-- The Taylor polynomials through degree nine enclose both trigonometric
coordinates with error at most one millionth for arguments of magnitude at most one. -/
theorem zeta_phase_taylor_nine {d : ℝ} (hd : |d| ≤ 1) :
    |362880*Real.cos d - (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)| ≤ 0.11 ∧
    |362880*Real.sin d - (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)| ≤ 0.11 := by
  let z := (d:ℂ)*I
  have hz : ‖z‖ ≤ 1 := by simpa [z] using hd
  have h := Complex.exp_bound hz (by decide : 0 < 10)
  have hbound : ‖Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial‖ ≤ 11/36288000 := by
    have hpow := pow_le_one₀ (norm_nonneg z) hz (n := 10)
    norm_num only [Nat.factorial] at h
    convert h.trans (mul_le_mul_of_nonneg_right hpow (by positivity)) using 1 <;> norm_num
  have hr := (Complex.abs_re_le_norm _).trans hbound
  have hi := (Complex.abs_im_le_norm _).trans hbound
  have hcos : (Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial).re =
      (362880*Real.cos d - (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8))/362880 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_re, mul_re, mul_im, add_re, sub_re]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsin : (Complex.exp z - ∑ m ∈ Finset.range 10, z^m / m.factorial).im =
      (362880*Real.sin d - (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9))/362880 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_im, mul_re, mul_im, add_im, sub_im]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 362880)] at hr
  rw [hsin,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 362880)] at hi
  exact ⟨by linarith only [hr], by linarith only [hi]⟩

/-- Certified coordinates of the four prime powers at height 14.134.
Every composite up to ten factors over these four primes. -/
theorem zeta_anchor_prime_boxes :
    let s : ℂ := 1/2 + (14.134:ℂ)*I
    let p : Fin 4 → ℕ := ![2, 3, 5, 7]
    let R : Fin 4 → ℝ := ![-0.65870003, -0.56800410, -0.32518777, -0.27112366]
    let S : Fin 4 → ℝ := ![0.25712694, -0.10346341, 0.30700637, -0.26334218]
    let L : Fin 4 → ℝ := ![0.69314718, 1.09861229, 1.60943791, 1.94591015]
    ∀ j, |(((p j : ℕ):ℂ)^(-s)).re - R j| ≤ 0.000004 ∧
      |(((p j : ℕ):ℂ)^(-s)).im - S j| ≤ 0.000004 ∧
      |Real.log (p j) - L j| ≤ 0.00000001 := by
  let s : ℂ := 1/2 + (14.134:ℂ)*I
  have h7 : |Real.log 7 - 1.94591015| ≤ 0.00000001 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1/8) (by norm_num) 10
    norm_num [Finset.sum_range_succ] at h
    have he : Real.log 7 = Real.log (7/8) + 3*Real.log 2 := by
      rw [show (7:ℝ) = 7/8*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [abs_le] at *
    rw [he]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hpi : Real.pi ∈ Icc 3.14159265358 3.14159265360 :=
    ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩
  let P := fun z : ℝ => 362880 - 181440*z^2 + 15120*z^4 - 504*z^6 + 9*z^8
  let Q := fun z : ℝ => 362880*z - 60480*z^3 + 3024*z^5 - 72*z^7 + z^9
  have evaluate (n k : ℕ) (hn : 0 < n) (hk : (-1:ℝ)^k = -1)
      (l r v dl dh al ah : ℝ) (hlog : |Real.log n-l| ≤ 0.00000001)
      (hangle : ∀ z b : ℝ, |z-l| ≤ 0.00000001 → b ∈ Icc 3.14159265358 3.14159265360 →
        14.134*z-k*b ∈ Icc dl dh)
      (hd : -1 ≤ dl ∧ dh ≤ 1) (ha : 0 ≤ al ∧ 0 ≤ ah ∧ al^2*n ≤ 1 ∧ 1 ≤ ah^2*n)
      (hnum : ∀ d a e f : ℝ, d ∈ Icc dl dh → a ∈ Icc al ah → |e| ≤ 0.11 → |f| ≤ 0.11 →
        |-a*(P d + e) - 362880*r| ≤ 362880*0.000004 ∧
        |a*(Q d + f) - 362880*v| ≤ 362880*0.000004) :
      |((n:ℂ)^(-s)).re-r| ≤ 0.000004 ∧ |((n:ℂ)^(-s)).im-v| ≤ 0.000004 ∧
        |Real.log n-l| ≤ 0.00000001 := by
    let a := (n:ℝ)^(-(1/2:ℝ))
    let d := 14.134*Real.log n-k*Real.pi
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
    have hcs : Real.cos d = -Real.cos (14.134*Real.log n) := by
      dsimp [d]; rw [Real.cos_sub_nat_mul_pi, hk, neg_one_mul]
    have hss : Real.sin d = -Real.sin (14.134*Real.log n) := by
      dsimp [d]; rw [Real.sin_sub_nat_mul_pi, hk, neg_one_mul]
    have hv := ZetaLineEMN1129.cpow_neg_line (x := n) hn' 14.134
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
  · refine evaluate 2 3 (by decide) (by norm_num) (0.69314718) (-0.65870003) (0.25712694) (0.37216404) (0.37216454) (0.70710673) (0.70710683) ?_ ?_ ?_ ?_ ?_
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
  · refine evaluate 3 5 (by decide) (by norm_num) (1.09861229) (-0.56800410) (-0.10346341) (-0.18017743) (-0.18017693) (0.57735022) (0.57735032) ?_ ?_ ?_ ?_ ?_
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
  · refine evaluate 5 7 (by decide) (by norm_num) (1.60943791) (-0.32518777) (0.30700637) (0.75664663) (0.75664713) (0.44721355) (0.44721365) ?_ ?_ ?_ ?_ ?_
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
  · refine evaluate 7 9 (by decide) (by norm_num) (1.94591015) (-0.27112366) (-0.26334218) (-0.77084009) (-0.77083959) (0.37796442) (0.37796452) ?_ ?_ ?_ ?_ ?_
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

/-- Euler Maclaurin boundary coefficient at cutoff ten including the endpoint sum. -/
noncomputable def zetaTenBoundary (s : ℂ) : ℂ :=
  10/(s-1) + 1/2 + s/120 - s*(s+1)*(s+2)/720000 +
    s*(s+1)*(s+2)*(s+3)*(s+4)/3024000000

/-- The ten terms sum the first nine Dirichlet terms and the corrected endpoint. -/
noncomputable def zetaTenTerm (s : ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)^(-s) * (if n = 10 then zetaTenBoundary s else 1)

/-- The sixth Bernoulli remainder at cutoff ten is smaller than one four-thousandth. -/
theorem zeta_ten_term_em6_error (s : ℂ) (hr : s.re = 1/2) (hl : 14 ≤ s.im)
    (hu : s.im ≤ 14.134) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n‖ ≤ 0.00025 := by
  have hne : s ≠ 1 := by intro he; simp [he] at hr
  have h := zeta_em6_at_cutoff (N := 10) (by decide) (by linarith : 0 < s.re) hne
  let B := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
    1/2*(Int.fract x)^2 + 1/42)/360
  let J := ∫ x in Ioi (10 : ℝ), (B x : ℂ) * (x:ℂ)^(-s-6)
  have hJ : ‖J‖ ≤ 1/15120 * (10:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
    ZetaLineEMN1129.norm_weight_int_le_N (N := 10) (by decide) (by fun_prop)
      SplitZetaEM6.abs_B6_le (by simp; linarith)
  have hp : (10:ℝ)^(-(11/2:ℝ)) ≤ 0.00000317 := by
    rw [show -(11/2:ℝ) = -(5+(1/2:ℝ)) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
    have hroot : 3.16 ≤ Real.sqrt 10 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have he := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3.16) hroot)
    rw [one_div] at he
    linarith only [he]
  have hJ' : ‖J‖ ≤ 1/15120 * 0.00000317 / (11/2) := by
    norm_num [sub_re,hr] at hJ
    convert hJ.trans _ using 1
    gcongr
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 5.5) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.2)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 5.5+z.re by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 14.134+s.im by linarith)]
  have hs : s ≠ 0 := by intro he; simp [he] at hr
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
  calc _ ≤ (15.2:ℝ)*15.2*15.2*15.2*15.2*15.2/2 * (1/15120*0.00000317/(11/2)) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [hr,add_re,add_im]
       _ ≤ _ := by norm_num

end LeanLab.HelfgottMajor
