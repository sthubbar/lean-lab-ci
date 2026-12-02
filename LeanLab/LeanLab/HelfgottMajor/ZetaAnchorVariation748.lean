import LeanLab.HelfgottMajor.ZetaTenCutoff748

/-! Critical line estimates near the first zeta zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- A Lipschitz bound for the endpoint coefficient on the short vertical segment. -/
theorem zeta_ten_boundary_variation {t : ℝ} (hl : 14 ≤ t) (hu : t ≤ 14.134) :
    ‖zetaTenBoundary (1/2+(t:ℂ)*I) - zetaTenBoundary (1/2+(14.134:ℂ)*I)‖ ≤
      0.065*(14.134-t) := by
  let s : ℂ := 1/2+(t:ℂ)*I
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y : ℝ := 14.134-t
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hdiff : ‖s-a‖ = y := by
    have he : s-a = ((t-14.134:ℝ):ℂ)*I := by dsimp [s,a]; push_cast; ring
    rw [he,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    dsimp [y]
    ring
  have hsize (z : ℂ) (hr : z.re = 1/2) (hi : 14 ≤ z.im) (hi' : z.im ≤ 14.134)
      (k : ℕ) (hk : k ≤ 4) : ‖z+(k:ℂ)‖ ≤ 20 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 20)).mp
    have hh : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero,hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5+(k:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 14.134+z.im by linarith)]
  have hs (k : ℕ) (hk : k ≤ 4) := hsize s (by norm_num [s]) (by simpa [s] using hl)
    (by simpa [s] using hu) k hk
  have ha (k : ℕ) (hk : k ≤ 4) := hsize a (by norm_num [a]) (by norm_num [a])
    (by norm_num [a]) k hk
  have hlo : 14 ≤ ‖s-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simpa [s,abs_of_nonneg (by linarith : 0 ≤ t)] using hl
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

/-- The imaginary part of each rotating Dirichlet term has a cubic Taylor error. -/
theorem zeta_rotating_term_im_le (A : ℂ) (hA : ‖A‖ ≤ 1) {l y : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 2.31) (hy : 0 ≤ y) (hy' : y ≤ 0.134) :
    (A * Complex.exp (((l*y:ℝ):ℂ)*I)).im ≤
      A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 + 2.75*y^3 := by
  let z := ((l*y:ℝ):ℂ)*I
  have hz : ‖z‖ = l*y := by simp [z,abs_of_nonneg hl,abs_of_nonneg hy]
  have hsmall : ‖z‖ ≤ 1 := by
    rw [hz]
    exact (mul_le_mul hl' hy' hy (by norm_num)).trans (by norm_num)
  have he := Complex.exp_bound hsmall (by decide : 0 < 3)
  let p : ℂ := 1 + z + z^2/2
  have hp : (∑ k ∈ Finset.range 3, z^k/k.factorial) = p := by
    norm_num [Finset.sum_range_succ, Nat.factorial,p]
  rw [hp,hz] at he
  have hnorm : ‖A*(Complex.exp z-p)‖ ≤ 2.75*y^3 := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖Complex.exp z-p‖ := by gcongr
         _ ≤ 1 * ((l*y)^3 * (2/9)) := by
               gcongr
               convert he using 1 <;> norm_num [Nat.factorial] <;> ring
         _ = (l^3*(2/9))*y^3 := by ring
         _ ≤ 2.75*y^3 := by
           gcongr
           calc _ ≤ (2.31:ℝ)^3*(2/9) := by gcongr
                _ ≤ _ := by norm_num
  have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)
  rw [mul_sub,sub_im] at hi
  have him : (A*p).im = A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 := by
    dsimp only [p,z]
    simp [mul_im,mul_re,add_im,add_re,pow_two,div_im,div_re]
    ring
  rw [him] at hi
  linarith only [hi]

end LeanLab.HelfgottMajor
