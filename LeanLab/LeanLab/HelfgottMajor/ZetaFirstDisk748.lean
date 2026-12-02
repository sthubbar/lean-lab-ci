import LeanLab.HelfgottMajor.ZetaFirstInterval748
import LeanLab.HelfgottMajor.QuarterWindowDisk748

/-! A local affine estimate at the first zeta zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- Uniform sixth order Euler Maclaurin error near the first zero. -/
theorem zeta_em6_first_zero_rectangle (s : ℂ) (hr : 1/3 ≤ s.re) (hr' : s.re ≤ 0.6)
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
  have hJ' : ‖J‖ ≤ 1/15120 * 0.000005 / 5 := by
    norm_num [sub_re] at hJ
    rw [show -s.re-6+1 = -s.re-5 by ring] at hJ
    refine hJ.trans ?_
    gcongr <;> linarith
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 5.6) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.3)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 5.6+z.re by linarith),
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
  calc _ ≤ (15.3:ℝ)*15.3*15.3*15.3*15.3*15.3/2 * (1/15120*0.000005/5) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [add_re,add_im] <;> linarith
       _ ≤ _ := by norm_num


/-- The cutoff correction varies by at most 0.065 times distance to the anchor. -/
theorem zeta_first_disk_boundary_variation (s : ℂ) (hr : 0 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 14 ≤ s.im) (hu : s.im ≤ 14.2) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*‖s-a‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := ‖s-a‖
  have hy : 0 ≤ y := norm_nonneg _
  have hdiff : ‖s-a‖=y := rfl
  have hsize (z : ℂ) (hr : 0 ≤ z.re) (hr' : z.re ≤ 1) (hi : 14 ≤ z.im) (hi' : z.im ≤ 14.2)
      (k : ℕ) (hk : k ≤ 4) : ‖z+(k:ℂ)‖ ≤ 20 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 20)).mp
    have hh : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero]
    nlinarith [mul_nonneg (show 0 ≤ 5-(z.re+(k:ℝ)) by linarith) (show 0 ≤ 5+(z.re+(k:ℝ)) by positivity),
      mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 14.2+z.im by linarith)]
  have hs (k : ℕ) (hk : k ≤ 4) := hsize s hr hr' hl hu k hk
  have ha (k : ℕ) (hk : k ≤ 4) := hsize a (by norm_num [a]) (by norm_num [a])
    (by norm_num [a]) (by norm_num [a]) k hk
  have hlo : 14 ≤ ‖s-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simpa [abs_of_nonneg (by linarith : 0 ≤ s.im)] using hl
  have hlo' : 14 ≤ ‖a-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    norm_num [a]
  have hs1 : s-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo; linarith
  have ha1 : a-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo'; linarith
  have hinv : ‖10/(s-1)-10/(a-1)‖ ≤ 10/196*y := by
    rw [show (10:ℂ)/(s-1)-10/(a-1) = -10*(s-a)/((s-1)*(a-1)) by
      field_simp [hs1,ha1]; ring]
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,hdiff]
    apply (div_le_iff₀ (by positivity)).mpr
    calc 10*y = 10/196*y*(14*14) := by ring
         _ ≤ _ := by gcongr
  have hstep (P Q u v : ℂ) (A D : ℝ) (hp : ‖P-Q‖ ≤ D*y) (hq : ‖Q‖ ≤ A)
      (hu : ‖u‖ ≤ 20) (hv : ‖u-v‖ = y) :
      ‖P*u-Q*v‖ ≤ (20*D+A)*y := by
    rw [show P*u-Q*v = (P-Q)*u+Q*(u-v) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,hv]
    have hDy : 0 ≤ D*y := (norm_nonneg _).trans hp
    calc _ ≤ (D*y)*20+A*y := by gcongr
         _ = _ := by ring
  have ha1 : ‖a‖ ≤ 20 := by
    simpa using ha 0 (by decide)
  have h2 : ‖s*(s+1)-a*(a+1)‖ ≤ 40*y := by
    have h := hstep (s) (a) (s+1) (a+1) 20 1 (by simpa using hdiff.le) ha1
      (by simpa using hs 1 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha2 : ‖a*(a+1)‖ ≤ 400 := by
    rw [norm_mul]
    exact (mul_le_mul ha1 (by simpa using ha 1 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : ‖s*(s+1)*(s+2)-a*(a+1)*(a+2)‖ ≤ 1200*y := by
    have h := hstep (s*(s+1)) (a*(a+1)) (s+2) (a+2) 400 40 h2 ha2
      (by simpa using hs 2 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha3 : ‖a*(a+1)*(a+2)‖ ≤ 8000 := by
    rw [norm_mul]
    exact (mul_le_mul ha2 (by simpa using ha 2 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 : ‖s*(s+1)*(s+2)*(s+3)-a*(a+1)*(a+2)*(a+3)‖ ≤ 32000*y := by
    have h := hstep (s*(s+1)*(s+2)) (a*(a+1)*(a+2)) (s+3) (a+3) 8000 1200 h3 ha3
      (by simpa using hs 3 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha4 : ‖a*(a+1)*(a+2)*(a+3)‖ ≤ 160000 := by
    rw [norm_mul]
    exact (mul_le_mul ha3 (by simpa using ha 3 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4)‖ ≤ 800000*y := by
    have h := hstep (s*(s+1)*(s+2)*(s+3)) (a*(a+1)*(a+2)*(a+3)) (s+4) (a+4) 160000 32000 h4 ha4
      (by simpa using hs 4 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y
  rw [show zetaTenBoundary s-zetaTenBoundary a = (10/(s-1)-10/(a-1)) + (s-a)/120 -
      (s*(s+1)*(s+2)-a*(a+1)*(a+2))/720000 +
      (s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4))/3024000000 by
        dsimp [zetaTenBoundary]; ring]
  have hfour (A B C D : ℂ) : ‖A+B-C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
    calc _ ≤ ‖A+B-C‖+‖D‖ := norm_add_le _ _
         _ ≤ (‖A+B‖+‖C‖)+‖D‖ := by gcongr; exact norm_sub_le _ _
         _ ≤ _ := by gcongr; exact norm_add_le _ _
  apply (hfour _ _ _ _).trans
  simp only [norm_div,Complex.norm_ofNat,hdiff]
  linarith only [hinv,h3,h5,hy]


/-- The absolute sum of the logarithmic second order weights at the anchor is at most eighteen. -/
theorem zeta_anchor_weighted_log_square :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (∑ n ∈ Finset.Icc 1 10, ‖zetaTenTerm a n‖*(Real.log n)^2) ≤ 18 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  have ha : ‖zetaTenBoundary a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply]
  have hlog3 := (zeta_anchor_prime_boxes 1).2.2
  change |Real.log 3-1.09861229| ≤ 0.00000001 at hlog3
  have hlog7 := (zeta_anchor_prime_boxes 3).2.2
  change |Real.log 7-1.94591015| ≤ 0.00000001 at hlog7
  have hlog10 : Real.log 10 ≤ 2.31 := by
    have h2 := (zeta_anchor_prime_boxes 0).2.2
    have h5 := (zeta_anchor_prime_boxes 2).2.2
    change |Real.log 2-0.69314718| ≤ 0.00000001 at h2
    change |Real.log 5-1.60943791| ≤ 0.00000001 at h5
    rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [(abs_le.mp h2).2,(abs_le.mp h5).2]
  let B (n : ℕ) : ℝ := if n=1 then 0 else if n≤3 then 1.21 else if n≤7 then 2 else 2.14
  have h (n : ℕ) (hn : n ∈ Finset.Icc 1 10) :
      ‖zetaTenTerm a n‖*(Real.log n)^2 ≤ B n := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hh : ‖zetaTenTerm a n‖ ≤ 1/Real.sqrt n := by
      simp only [zetaTenTerm,norm_mul]
      have hb : ‖(if n=10 then zetaTenBoundary a else 1)‖ ≤ 1 := by split_ifs <;> simp_all only [norm_one,le_refl]
      refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
      rw [mul_one,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      norm_num [a, Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow,one_div]
    dsimp [B]
    split_ifs with h1 h3 h7
    · simp [h1]
    · have hs : 1 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by norm_num; exact_mod_cast hn1)
      have hn' : ‖zetaTenTerm a n‖ ≤ 1 := hh.trans ((div_le_one (Real.sqrt_pos.mpr hn0)).mpr hs)
      have hL' : Real.log n ≤ 1.1 := (Real.log_le_log hn0 (show (n:ℝ) ≤ 3 by exact_mod_cast h3)).trans
        (by linarith [(abs_le.mp hlog3).2])
      calc _ ≤ (1:ℝ)*1.1^2 := by gcongr
           _ = _ := by norm_num
    · have hs : 2 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by norm_num; exact_mod_cast (show 4≤n by omega))
      have hn' : ‖zetaTenTerm a n‖ ≤ 0.5 := hh.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith))
      have hL' : Real.log n ≤ 2 := (Real.log_le_log hn0 (show (n:ℝ) ≤ 7 by exact_mod_cast h7)).trans
        (by linarith [(abs_le.mp hlog7).2])
      calc _ ≤ (0.5:ℝ)*2^2 := by gcongr
           _ = _ := by norm_num
    · have hs : 2.5 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by
          have ht : (8:ℝ) ≤ n := by exact_mod_cast (show 8≤n by omega)
          linarith)
      have hn' : ‖zetaTenTerm a n‖ ≤ 0.4 := hh.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith))
      have hL' : Real.log n ≤ 2.31 := (Real.log_le_log hn0 (by exact_mod_cast hn2)).trans hlog10
      calc _ ≤ (0.4:ℝ)*2.31^2 := by gcongr
           _ ≤ _ := by norm_num
  refine (Finset.sum_le_sum h).trans ?_
  norm_num [B,Finset.sum_Icc_succ_top]

/-- A complex affine approximation at height 14.134 controls the whole small disk.
The quadratic coefficient uses the actual logarithmic weights of the ten terms. -/
theorem zeta_first_disk_affine (s : ℂ) (h : ‖s-(1/2+(14.134:ℂ)*I)‖ ≤ 0.022) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖riemannZeta s - (P-(s-a)*C)‖ ≤ 13.5*‖s-a‖^2+0.065*‖s-a‖+0.00045 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := ‖s-a‖
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let W := fun n : ℕ => -(s-a)*(L n:ℂ)
  let S := Finset.Icc 1 10
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ 0.022 := h
  have hr := (Complex.abs_re_le_norm (s-a)).trans h
  have hi := (Complex.abs_im_le_norm (s-a)).trans h
  norm_num [a,sub_re,sub_im,abs_le] at hr hi
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have rot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*Complex.exp (W n) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [show -s = -a+(-(s-a)) by ring,Complex.cpow_add _ _ hnC]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hnC,← Complex.ofReal_natCast n,← Complex.ofReal_log hn0.le]
    dsimp only [W,L]
    ring_nf
  have hb (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n - A n*Complex.exp (W n)‖ ≤ if n=10 then 0.065*y else 0 := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * Complex.exp (W 10) = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have hh := rot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at hh
        rw [hh]
        ring
      have hp : ‖(10:ℂ)^(-s)‖ ≤ 1 := by
        change ‖((10:ℝ):ℂ)^(-s)‖ ≤ 1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith [hr.1])
      have hv := zeta_first_disk_boundary_variation s (by linarith [hr.1]) (by linarith [hr.2])
        (by linarith [hi.1]) (by linarith [hi.2])
      rw [hid,norm_mul]
      simpa only [one_mul] using mul_le_mul hp hv (norm_nonneg _) zero_le_one
    · simp only [A,zetaTenTerm,he,ite_false,mul_one,rot n hn',sub_self,norm_zero,le_refl]
  have ht (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n-A n*(1+W n)‖ ≤
        0.75*(‖A n‖*(L n)^2)*y^2+(if n=10 then 0.065*y else 0) := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL' : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    have hw : ‖W n‖ = y*L n := by simp only [W,y,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
    have he := Complex.exp_bound (x := W n) (by rw [hw]; calc
      _ ≤ (0.022:ℝ)*2.31 := by gcongr
      _ ≤ 1 := by norm_num) (by decide : 0<2)
    norm_num [Finset.sum_range_succ,Nat.factorial,hw] at he
    have he' : ‖A n*(Complex.exp (W n) - (1+W n))‖ ≤ 0.75*(‖A n‖*(L n)^2)*y^2 := by
      rw [norm_mul]
      calc _ ≤ ‖A n‖*((y*L n)^2*(3/4)) := by gcongr
           _ = _ := by ring
    calc _ = ‖A n*(Complex.exp (W n)-(1+W n)) + (zetaTenTerm s n-A n*Complex.exp (W n))‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add he' (hb n hn))
  have hs : ‖(∑ n ∈ S, zetaTenTerm s n) - ∑ n ∈ S, A n*(1+W n)‖ ≤
      13.5*y^2+0.065*y := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
    have hm : 10 ∈ S := by decide
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_ite_eq',hm,ite_true]
    have hb := zeta_anchor_weighted_log_square
    change (∑ n ∈ S, ‖A n‖*(L n)^2) ≤ 18 at hb
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg y)]
  have hpoly : (∑ n ∈ S, A n*(1+W n)) = (∑ n ∈ S, A n) - (s-a)*(∑ n ∈ S, A n*(L n:ℂ)) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [W]
    ring
  rw [hpoly] at hs
  have hem := zeta_em6_first_zero_rectangle s (by linarith [hr.1]) (by linarith [hr.2])
    (by linarith [hi.1]) (by linarith [hi.2])
  change ‖riemannZeta s-∑ n ∈ S, zetaTenTerm s n‖ ≤ 0.00045 at hem
  change ‖riemannZeta s-((∑ n ∈ S, A n)-(s-a)*∑ n ∈ S, A n*(L n:ℂ))‖ ≤ 13.5*y^2+0.065*y+0.00045
  calc _ ≤ ‖riemannZeta s-∑ n ∈ S, zetaTenTerm s n‖ +
      ‖(∑ n ∈ S, zetaTenTerm s n)-((∑ n ∈ S, A n)-(s-a)*∑ n ∈ S, A n*(L n:ℂ))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hs,hem]

/-- The finite slope at the anchor has norm at least three quarters. -/
theorem zeta_first_slope_norm :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    0.75 ≤ ‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have h := zeta_ten_anchor_coefficients.2.1
  have hc : C.re ≤ -0.75 := by
    simpa only [C,re_sum,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using h
  have hn := (abs_le.mp (Complex.abs_re_le_norm C)).1
  change 0.75 ≤ ‖C‖
  linarith only [hc,hn]

/-- Cauchy's estimate controls the zeta derivative on the smaller disk. -/
theorem zeta_first_disk_derivative (s : ℂ) (hs : ‖s-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖deriv riemannZeta s+C‖ ≤ 0.7 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  let F := fun z : ℂ => riemannZeta z - (P-(z-a)*C)
  have hrad (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) : ‖z-a‖ ≤ 0.021 := by
    calc _ ≤ ‖z-s‖+‖s-a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ _ := by change ‖s-a‖ ≤ 0.009 at hs; linarith
  have hne (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) : z ≠ 1 := by
    intro he
    have h := (Complex.abs_im_le_norm (z-a)).trans (hrad z hz)
    norm_num [he,a] at h
  have hd (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) :
      HasDerivAt F (deriv riemannZeta z+C) z := by
    have h := (differentiableAt_riemannZeta (hne z hz)).hasDerivAt.sub
      ((hasDerivAt_const z P).sub (((hasDerivAt_id' z).sub_const a).mul_const C))
    simpa [F,Pi.sub_def,Pi.add_def] using h
  have hf : DiffContOnCl ℂ F (Metric.ball s 0.012) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (hd z (by simpa only [Metric.mem_closedBall,dist_eq_norm] using
      Metric.closure_ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<0.012) hf (C := 0.0084) (fun z hz => by
      have hr := hrad z (by rw [Metric.mem_sphere,dist_eq_norm] at hz; exact hz.le)
      have hh := zeta_first_disk_affine z (hr.trans (by norm_num))
      change ‖F z‖ ≤ 13.5*‖z-a‖^2+0.065*‖z-a‖+0.00045 at hh
      calc ‖F z‖ ≤ _ := hh
           _ ≤ (13.5:ℝ)*0.021^2+0.065*0.021+0.00045 := by gcongr
           _ ≤ _ := by norm_num)
  rw [(hd s (by norm_num)).deriv] at hc
  exact hc.trans (by norm_num)

/-- The zeta increment differs from the affine increment by at most 0.7 times the distance. -/
theorem zeta_first_disk_increment {x y : ℂ}
    (hx : ‖x-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) (hy : ‖y-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ 0.7*‖y-x‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  let F := fun z : ℂ => riemannZeta z+z*C
  have hmem (z : ℂ) : z ∈ Metric.closedBall a 0.009 ↔ ‖z-a‖ ≤ 0.009 := by
    rw [Metric.mem_closedBall,dist_eq_norm]
  have hf (z : ℂ) (hz : z ∈ Metric.closedBall a 0.009) :
      HasDerivAt F (deriv riemannZeta z+C) z := by
    have hne : z≠1 := by
      intro hh
      have him := (Complex.abs_im_le_norm (z-a)).trans ((hmem z).mp hz)
      norm_num [hh,a] at him
    simpa [F,Pi.sub_def,Pi.add_def] using (differentiableAt_riemannZeta hne).hasDerivAt.add ((hasDerivAt_id' z).mul_const C)
  have hm := (convex_closedBall a 0.009).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt)
    (fun z hz => by rw [(hf z hz).deriv]; exact zeta_first_disk_derivative z ((hmem z).mp hz))
    ((hmem x).mpr hx) ((hmem y).mpr hy)
  change ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ _
  convert hm using 2
  dsimp only [F]
  ring

/-- The disk of radius 0.009 contains at most one zeta zero. -/
theorem zeta_first_disk_unique {x y : ℂ}
    (hx : ‖x-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) (hy : ‖y-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    (h0 : riemannZeta x=0) (h1 : riemannZeta y=0) : x=y := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hm := zeta_first_disk_increment hx hy
  change ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ 0.7*‖y-x‖ at hm
  simp only [h0,h1,sub_zero,zero_add,norm_mul] at hm
  have hc : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  by_contra hxy
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  nlinarith only [hm,mul_lt_mul_of_pos_left (by linarith : (0.7:ℝ)<‖C‖) hp]

/-- A positive height zeta zero lies inside the disk of radius 0.008. -/
theorem zeta_first_disk_contains_zero :
    ∃ z ∈ Metric.ball (1/2+(14.134:ℂ)*I) 0.008, riemannZeta z=0 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hP : ‖P‖ ≤ 0.00085 := zeta_ten_anchor_estimates.1
  have hC : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  have he := zeta_ten_term_em6_error a (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hcenter : ‖riemannZeta a‖ ≤ 0.0011 := by
    change ‖riemannZeta a-P‖ ≤ 0.00025 at he
    linarith only [norm_le_insert' (riemannZeta a) P,he,hP]
  apply exists_zero_in_ball_of_norm_lt_on_sphere (by norm_num)
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro heq
    have hh := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hh
    have hi := (Complex.abs_im_le_norm (z-a)).trans hh
    norm_num [heq,a] at hi
  · intro z hz
    rw [Metric.mem_sphere,dist_eq_norm] at hz
    change ‖z-a‖=0.008 at hz
    have hh := zeta_first_disk_affine z (hz.le.trans (by norm_num))
    change ‖riemannZeta z-(P-(z-a)*C)‖ ≤ 13.5*‖z-a‖^2+0.065*‖z-a‖+0.00045 at hh
    have hv := norm_sub_le (P-(z-a)*C) P
    rw [show P-(z-a)*C-P = -((z-a)*C) by ring,norm_neg,norm_mul,hz] at hv
    have hf := norm_le_insert' (P-(z-a)*C) (riemannZeta z)
    rw [norm_sub_rev (P-(z-a)*C) (riemannZeta z)] at hf
    rw [hz] at hh
    change ‖riemannZeta a‖ < ‖riemannZeta z‖
    linarith only [hh,hP,hC,hv,hf,hcenter]

end LeanLab.HelfgottMajor
