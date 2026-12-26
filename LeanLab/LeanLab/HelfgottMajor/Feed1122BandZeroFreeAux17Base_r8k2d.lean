import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGenericQ17_r8k2d
/-!
# Helper module for Feed1122BandZeroFree: conductor seventeen base (tag r8k2d)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000
lemma U_bound_all_seventeen_r8k2d (b : ℕ) (hb52 : 52 ≤ b) (hb68 : b ≤ 68) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 52 then (((2667:ℚ)/(1000000))) else if b = 53 then (((81:ℚ)/(31250))) else if b = 54 then (((2521:ℚ)/(1000000))) else if b = 55 then (((613:ℚ)/(250000))) else if b = 56 then (((2387:ℚ)/(1000000))) else if b = 57 then (((581:ℚ)/(250000))) else if b = 58 then (((283:ℚ)/(125000))) else if b = 59 then (((2207:ℚ)/(1000000))) else if b = 60 then (((269:ℚ)/(125000))) else if b = 61 then (((2099:ℚ)/(1000000))) else if b = 62 then (((2049:ℚ)/(1000000))) else if b = 63 then (((1:ℚ)/(500))) else if b = 64 then (((977:ℚ)/(500000))) else if b = 65 then (((1909:ℚ)/(1000000))) else if b = 66 then (((933:ℚ)/(500000))) else if b = 67 then (((57:ℚ)/(31250))) else if b = 68 then (((223:ℚ)/(125000))) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_r8k2d 52 (by norm_num) (((2667:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 53 (by norm_num) (((81:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 54 (by norm_num) (((2521:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 55 (by norm_num) (((613:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 56 (by norm_num) (((2387:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 57 (by norm_num) (((581:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 58 (by norm_num) (((283:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 59 (by norm_num) (((2207:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 60 (by norm_num) (((269:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 61 (by norm_num) (((2099:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 62 (by norm_num) (((2049:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 63 (by norm_num) (((1:ℚ)/(500))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 64 (by norm_num) (((977:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 65 (by norm_num) (((1909:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 66 (by norm_num) (((933:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 67 (by norm_num) (((57:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_r8k2d 68 (by norm_num) (((223:ℚ)/(125000))) (by norm_num) (by norm_num)
lemma sum_norm_rpow_le_seventeen_r8k2d (χ : DirichletCharacter ℂ 17) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), ‖χ a‖ * ((3*17 + a : ℕ) : ℝ)^(-sre-1) ≤ ((37051/1000000 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 52 then (((2667:ℚ)/(1000000))) else if b = 53 then (((81:ℚ)/(31250))) else if b = 54 then (((2521:ℚ)/(1000000))) else if b = 55 then (((613:ℚ)/(250000))) else if b = 56 then (((2387:ℚ)/(1000000))) else if b = 57 then (((581:ℚ)/(250000))) else if b = 58 then (((283:ℚ)/(125000))) else if b = 59 then (((2207:ℚ)/(1000000))) else if b = 60 then (((269:ℚ)/(125000))) else if b = 61 then (((2099:ℚ)/(1000000))) else if b = 62 then (((2049:ℚ)/(1000000))) else if b = 63 then (((1:ℚ)/(500))) else if b = 64 then (((977:ℚ)/(500000))) else if b = 65 then (((1909:ℚ)/(1000000))) else if b = 66 then (((933:ℚ)/(500000))) else if b = 67 then (((57:ℚ)/(31250))) else if b = 68 then (((223:ℚ)/(125000))) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 17 : Finset ℕ),
      ‖χ a‖ * ((3*17 + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (51+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_r8k2d χ a (51+a) (by omega) sre hsre (U (51+a))
      (U_bound_all_seventeen_r8k2d (51+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a)) = (37051/1000000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a)) ≤ (37051/1000000 : ℚ) := by rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a) : ℚ) : ℝ) ≤ ((37051/1000000 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), ((U (51+a) : ℚ) : ℝ)) ≤ ((37051/1000000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR
lemma sqrt2_half_close_lo_r8k2d (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/2) :
    |y - ((7071067:ℝ)/10000000)| ≤ 1/1000000 := by
  have hsqr_lo : (((7071067:ℝ)/10000000) - 1/1000000)^2 < 1/2 := by norm_num
  have hsqr2 : 1/2 < ((((7071067:ℝ)/10000000)) + 1/1000000)^2 := by norm_num
  have hyup : y < (7071067:ℝ)/10000000 + 1/1000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7071067:ℝ)/10000000 + 1/1000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (7071067:ℝ)/10000000 - 1/1000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
lemma sqrt2_half_close_hi_r8k2d (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/2) :
    |y - ((7071068:ℝ)/10000000)| ≤ 1/1000000 := by
  have hsqr_lo : (((7071068:ℝ)/10000000) - 1/1000000)^2 < 1/2 := by norm_num
  have hsqr2 : 1/2 < ((((7071068:ℝ)/10000000)) + 1/1000000)^2 := by norm_num
  have hyup : y < (7071068:ℝ)/10000000 + 1/1000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7071068:ℝ)/10000000 + 1/1000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (7071068:ℝ)/10000000 - 1/1000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
lemma sqrt2_half_close_neg_lo_r8k2d (y : ℝ) (hy0 : y ≤ 0) (hy : y^2 = 1/2) :
    |y - ((-7071067:ℝ)/10000000)| ≤ 1/1000000 := by
  have h := sqrt2_half_close_lo_r8k2d (-y) (by linarith) (by simpa using hy)
  have h2 : -y - (7071067:ℝ)/10000000 = -(y - ((-7071067:ℝ)/10000000)) := by ring
  rw [h2, abs_neg] at h; exact h
lemma sqrt2_half_close_neg_hi_r8k2d (y : ℝ) (hy0 : y ≤ 0) (hy : y^2 = 1/2) :
    |y - ((-7071068:ℝ)/10000000)| ≤ 1/1000000 := by
  have h := sqrt2_half_close_hi_r8k2d (-y) (by linarith) (by simpa using hy)
  have h2 : -y - (7071068:ℝ)/10000000 = -(y - ((-7071068:ℝ)/10000000)) := by ring
  rw [h2, abs_neg] at h; exact h
lemma sqrt_eighth_close_r8k2d (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/8) :
    |y - ((3535534:ℝ)/10000000)| ≤ 3/10000000 := by
  have hsqr_lo : (((3535534:ℝ)/10000000) - 3/10000000)^2 < 1/8 := by norm_num
  have hsqr2 : 1/8 < ((((3535534:ℝ)/10000000)) + 3/10000000)^2 := by norm_num
  have hyup : y < (3535534:ℝ)/10000000 + 3/10000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (3535534:ℝ)/10000000 + 3/10000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (3535534:ℝ)/10000000 - 3/10000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
lemma quartic_root_close_pos_r8k2d (x : ℝ) (hx0 : 0 ≤ x) (h : 8*x^4 - 8*x^2 + 1 = 0) :
    (x^2 ≤ 1/2 ∧ |x - ((3826834:ℝ)/10000000)| ≤ 1/1000000) ∨
    (1/2 < x^2 ∧ |x - ((9238795:ℝ)/10000000)| ≤ 1/1000000) := by
  have hv2 : (x^2 - 1/2)^2 = 1/8 := by
    have e : (x^2 - 1/2)^2 = (8*x^4 - 8*x^2 + 1)/8 + 1/8 := by ring
    rw [e, h]; norm_num
  have hvc := sqrt_eighth_close_r8k2d |x^2 - 1/2| (abs_nonneg _) (by rw [sq_abs]; exact hv2)
  rcases le_or_gt (x^2) (1/2) with hle | hgt
  · left
    have hv_eq : |x^2 - 1/2| = 1/2 - x^2 := by rw [abs_of_nonpos (by linarith : x^2 - 1/2 ≤ 0)]; ring
    rw [hv_eq] at hvc
    have hvc' := abs_le.mp hvc
    have hx2lo : (1:ℝ)/2 - 3535537/10000000 ≤ x^2 := by linarith [hvc'.2]
    have hx2hi : x^2 ≤ (1:ℝ)/2 - 3535531/10000000 := by linarith [hvc'.1]
    refine ⟨hle, ?_⟩
    have hnum1 : ((3826834:ℝ)/10000000 - 1/1000000)^2 < (1:ℝ)/2 - 3535537/10000000 := by norm_num
    have hnum2 : (1:ℝ)/2 - 3535531/10000000 < ((3826834:ℝ)/10000000 + 1/1000000)^2 := by norm_num
    rw [abs_le]; constructor
    · by_contra hlt; push_neg at hlt
      have hlt' : x < (3826834:ℝ)/10000000 - 1/1000000 := by linarith
      have hp := pow_le_pow_left₀ hx0 (le_of_lt hlt') 2
      nlinarith
    · by_contra hge; push_neg at hge
      have hge' : (3826834:ℝ)/10000000 + 1/1000000 < x := by linarith
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3826834:ℝ)/10000000 + 1/1000000) (le_of_lt hge') 2
      nlinarith
  · right
    have hv_eq : |x^2 - 1/2| = x^2 - 1/2 := abs_of_pos (by linarith)
    rw [hv_eq] at hvc
    have hvc' := abs_le.mp hvc
    have hx2lo : (1:ℝ)/2 + 3535531/10000000 ≤ x^2 := by linarith [hvc'.1]
    have hx2hi : x^2 ≤ (1:ℝ)/2 + 3535537/10000000 := by linarith [hvc'.2]
    refine ⟨hgt, ?_⟩
    have hnum1 : ((9238795:ℝ)/10000000 - 1/1000000)^2 < (1:ℝ)/2 + 3535531/10000000 := by norm_num
    have hnum2 : (1:ℝ)/2 + 3535537/10000000 < ((9238795:ℝ)/10000000 + 1/1000000)^2 := by norm_num
    rw [abs_le]; constructor
    · by_contra hlt; push_neg at hlt
      have hlt' : x < (9238795:ℝ)/10000000 - 1/1000000 := by linarith
      have hp := pow_le_pow_left₀ hx0 (le_of_lt hlt') 2
      nlinarith
    · by_contra hge; push_neg at hge
      have hge' : (9238795:ℝ)/10000000 + 1/1000000 < x := by linarith
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (9238795:ℝ)/10000000 + 1/1000000) (le_of_lt hge') 2
      nlinarith
lemma quartic_root_close_neg_r8k2d (x : ℝ) (hx0 : x ≤ 0) (h : 8*x^4 - 8*x^2 + 1 = 0) :
    (x^2 ≤ 1/2 ∧ |x - ((-3826834:ℝ)/10000000)| ≤ 1/1000000) ∨
    (1/2 < x^2 ∧ |x - ((-9238795:ℝ)/10000000)| ≤ 1/1000000) := by
  have h' : 8*(-x)^4 - 8*(-x)^2 + 1 = 0 := by
    have e : 8*(-x)^4 - 8*(-x)^2 + 1 = 8*x^4 - 8*x^2 + 1 := by ring
    rw [e]; exact h
  have hpos := quartic_root_close_pos_r8k2d (-x) (by linarith) h'
  rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by simpa using h1, ?_⟩
    have e : -x - (3826834:ℝ)/10000000 = -(x - ((-3826834:ℝ)/10000000)) := by ring
    rw [e, abs_neg] at h2; exact h2
  · right
    refine ⟨by simpa using h1, ?_⟩
    have e : -x - (9238795:ℝ)/10000000 = -(x - ((-9238795:ℝ)/10000000)) := by ring
    rw [e, abs_neg] at h2; exact h2
lemma norm_pow_sub_pow_le_r8k2d (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k : ℕ, ‖u^k - v^k‖ ≤ (k:ℝ) * ‖u - v‖ := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u^(k+1) - v^(k+1) = u*(u^k - v^k) + (u - v)*v^k := by ring
    have h1 : ‖u * (u^k - v^k)‖ ≤ (k:ℝ)*‖u-v‖ := by
      rw [norm_mul]
      calc ‖u‖*‖u^k-v^k‖ ≤ 1*((k:ℝ)*‖u-v‖) := mul_le_mul hu ih (norm_nonneg _) (by norm_num)
        _ = (k:ℝ)*‖u-v‖ := by ring
    have h2 : ‖(u-v)*v^k‖ ≤ ‖u-v‖ := by
      rw [norm_mul]
      have hvk : ‖v^k‖ ≤ 1 := by
        rw [norm_pow]
        calc ‖v‖^k ≤ 1^k := pow_le_pow_left₀ (norm_nonneg v) hv k
          _ = 1 := by simp
      calc ‖u-v‖*‖v^k‖ ≤ ‖u-v‖*1 := mul_le_mul_of_nonneg_left hvk (norm_nonneg _)
        _ = ‖u-v‖ := by ring
    calc ‖u^(k+1)-v^(k+1)‖ ≤ ‖u*(u^k - v^k)‖ + ‖(u - v)*v^k‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (k:ℝ)*‖u-v‖ + ‖u-v‖ := add_le_add h1 h2
      _ = ((k+1:ℕ):ℝ)*‖u-v‖ := by push_cast; ring
lemma norm_le_one_of_sq_le_r8k2d (z : ℂ) (h : ‖z‖^2 ≤ 1) : ‖z‖ ≤ 1 := by
  nlinarith [norm_nonneg z]
lemma close_norm_r8k2d (y : ℂ) (re im : ℝ)
    (hre : |y.re - re| ≤ 1/1000000) (him : |y.im - im| ≤ 1/1000000) :
    ‖y - ((re:ℂ) + (im:ℂ) * Complex.I)‖ ≤ 2/1000000 := by
  have hn := Complex.norm_le_abs_re_add_abs_im (y - ((re:ℂ) + (im:ℂ) * Complex.I))
  have h1 : (y - ((re:ℂ) + (im:ℂ) * Complex.I)).re = y.re - re := by simp
  have h2 : (y - ((re:ℂ) + (im:ℂ) * Complex.I)).im = y.im - im := by simp
  rw [h1, h2] at hn
  have hre' := abs_le.mp hre; have him' := abs_le.mp him
  linarith
lemma complex_sq_re_im_r8k2d (y : ℂ) : (y^2).re = y.re^2 - y.im^2 ∧ (y^2).im = 2*y.re*y.im := by
  constructor <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
lemma re_sq_add_im_sq_of_norm_eq_one_r8k2d (y : ℂ) (h : ‖y‖ = 1) : y.re^2 + y.im^2 = 1 := by
  have h2 : ‖y‖^2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith
lemma re_pow_four_r8k2d (y : ℂ) : (y^4).re = y.re^4 - 6*y.re^2*y.im^2 + y.im^4 := by
  have h4 : y^4 = (y^2)^2 := by ring
  rw [h4, (complex_sq_re_im_r8k2d (y^2)).1, (complex_sq_re_im_r8k2d y).1, (complex_sq_re_im_r8k2d y).2]
  ring
lemma kmap_le_r8k2d (a : ℕ) (ha1 : 1 ≤ a) (ha16 : a ≤ 16) : (if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) ≤ 15 := by
  interval_cases a <;> norm_num

lemma wOf17_gap_r8k2d (j : Fin 16) (a : Fin 16) :
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1);
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2);
    let gnorm2 := fun z : ℚ × ℚ => z.1^2 + z.2^2;
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0;
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    gnorm2 (gsub (wOf j.val (a.val+1)) (gpow (wOf j.val 3) (kmap (a.val+1)))) ≤ ((1:ℚ)/500000)^2 := by
  intro gmul gpow gsub gnorm2 kmap wOf
  fin_cases j <;> fin_cases a <;> decide +kernel
lemma base_norm_r8k2d (j : Fin 16) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ‖TC (wOf j.val 3)‖ ≤ 1 := by
  intro TC wOf
  fin_cases j <;>
    (apply norm_le_one_of_sq_le_r8k2d
     rw [Complex.sq_norm, Complex.normSq_apply]; simp [TC, wOf]; try norm_num)
lemma gap_norm_r8k2d (j : Fin 16) (a : Fin 16) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ‖TC (wOf j.val (a.val + 1)) - (TC (wOf j.val 3)) ^ (kmap (a.val + 1))‖ ≤ 1 / 500000 := by
  intro TC kmap wOf
  let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
  let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
  let gnorm2 := fun z : ℚ × ℚ => z.1^2 + z.2^2
  have hrat : gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) ≤ ((1:ℚ)/500000)^2 := by
    have h := wOf17_gap_r8k2d j a
    exact h
  have heq1 : TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
      = TC (wOf j.val (a.val + 1)) - TC (gpow (wOf j.val 3) (kmap (a.val + 1))) := by
    simpa [TC, gsub] using (pair_sub_toC_r8k2d (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
  have heq2 : TC (gpow (wOf j.val 3) (kmap (a.val + 1))) = (TC (wOf j.val 3)) ^ (kmap (a.val + 1)) := by
    simpa [TC, gpow, gmul] using (pair_pow_toC_r8k2d (wOf j.val 3) (kmap (a.val + 1)))
  have hcy : TC (wOf j.val (a.val + 1)) - (TC (wOf j.val 3)) ^ (kmap (a.val + 1))
      = TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) := by
    rw [heq1, heq2]
  have hnorm_sq : ‖TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))‖^2
      = ((gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) : ℚ) : ℝ) := by
    simpa [TC, gnorm2] using TC_norm_sq_r8k2d (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
  have hleR : ((gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) : ℚ) : ℝ)
      ≤ (((1:ℚ)/500000)^2 : ℚ) := Rat.cast_le.mpr hrat
  have hrhs : ((((1:ℚ)/500000)^2 : ℚ) : ℝ) = (1/500000 : ℝ)^2 := by push_cast; ring
  rw [hrhs] at hleR
  have hsq : ‖TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))‖^2 ≤ (1/500000 : ℝ)^2 := by
    rw [hnorm_sq]; exact hleR
  have hpos : (0:ℝ) ≤ 1/500000 := by norm_num
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  rw [hcy]; exact hsqrt
lemma row_bound_from_close_r8k2d (χ : DirichletCharacter ℂ 17) (j : Fin 16) (y : ℂ) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    (∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ (kmap a))) →
    ‖y - TC (wOf j.val 3)‖ ≤ 2 / 1000000 →
    ‖TC (wOf j.val 3)‖ ≤ 1 →
    ‖y‖ ≤ 1 →
    ∀ a ∈ Finset.Icc 1 17, ‖TC (wOf j.val a) - χ a‖ ≤ 1 / 25000 := by
  intro TC kmap wOf hval hv hvnorm hyn a ha
  obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
  by_cases ha17eq : a = 17
  · subst ha17eq
    have hw0 : TC (wOf j.val 17) = 0 := by simp [TC, wOf]
    have hch0 : χ (17:ℕ) = 0 := by
      have h := hval 17 (by simp [Finset.mem_Icc])
      simpa using h
    rw [hw0, hch0]; simp
  · have ha16 : a ≤ 16 := by omega
    have hχ : χ (a:ℕ) = y ^ (kmap a) := by
      have h := hval a (Finset.mem_Icc.mpr ⟨ha1, ha17⟩)
      simpa [ha17eq] using h
    have hm15 : (kmap a) ≤ 15 := by
      have hka : kmap a = (if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) := rfl
      rw [hka]; exact kmap_le_r8k2d a ha1 ha16
    have hg := gap_norm_r8k2d j ⟨a - 1, by omega⟩
    change ‖TC (wOf j.val (a - 1 + 1)) - (TC (wOf j.val 3)) ^ (kmap (a - 1 + 1))‖ ≤ 1/500000 at hg
    have hsub : a - 1 + 1 = a := by omega
    have hgap : ‖TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)‖ ≤ 1/500000 := by
      rw [hsub] at hg; exact hg
    have hpow : ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖ ≤ 15 * (2 / 1000000) := by
      calc ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖
          = ‖y ^ (kmap a) - (TC (wOf j.val 3)) ^ (kmap a)‖ := norm_sub_rev _ _
        _ ≤ ((kmap a : ℕ) : ℝ) * ‖y - TC (wOf j.val 3)‖ := norm_pow_sub_pow_le_r8k2d y (TC (wOf j.val 3)) hyn hvnorm (kmap a)
        _ ≤ 15 * (2 / 1000000) := by
          have hmR : ((kmap a : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hm15
          exact mul_le_mul hmR hv (norm_nonneg _) (by norm_num)
    have htri : ‖TC (wOf j.val a) - χ a‖ ≤
        ‖TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)‖ +
        ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖ := by
      rw [hχ]
      have e : TC (wOf j.val a) - y ^ (kmap a) =
          (TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)) +
          ((TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)) := by ring
      rw [e]; exact norm_add_le _ _
    linarith

lemma height_seventeen_le_r8k2d : 2 * Real.pi * Real.exp 1 / (17 : ℝ) ≤ 101/100 := by
  have h := two_pi_exp_le_r8k2d
  norm_num at h ⊢
  linarith
lemma character_row_seventeen_r8k2d (χ : DirichletCharacter ℂ 17) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ∃ j : Fin 16, ∀ a ∈ Finset.Icc 1 17,
      ‖TC (wOf j.val a) - χ a‖ ≤ 1/25000 := by
  intro TC kmap wOf
  let y : ℂ := χ (3:ℕ)
  have h1 : χ (1:ℕ) = 1 := by simpa using map_one χ
  have hzero17 : χ (17:ℕ) = 0 := by
    rw [show ((17:ℕ):ZMod 17) = 0 by decide]
    exact χ.map_zero' (by decide)
  have hpow0 : χ (1:ℕ) = y^0 := by rw [pow_zero]; exact h1
  have hpow1 : χ (3:ℕ) = y^1 := by rw [pow_one]
  have hm2 := map_mul χ (((3:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul2 : (((3:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((9:ℕ)) : ZMod 17) := by decide
  have hpow2 : χ (9:ℕ) = y^2 := by
    calc χ (9:ℕ) = χ (3:ℕ) * χ (3:ℕ) := by
          rw [hmul2] at hm2; exact hm2
      _ = y * y := by rw [hpow1, pow_one]
      _ = y^2 := by ring
  have hm3 := map_mul χ (((9:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul3 : (((9:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((10:ℕ)) : ZMod 17) := by decide
  have hpow3 : χ (10:ℕ) = y^3 := by
    calc χ (10:ℕ) = χ (9:ℕ) * χ (3:ℕ) := by
          rw [hmul3] at hm3; exact hm3
      _ = y^2 * y := by rw [hpow2]
      _ = y^3 := by ring
  have hm4 := map_mul χ (((10:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul4 : (((10:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((13:ℕ)) : ZMod 17) := by decide
  have hpow4 : χ (13:ℕ) = y^4 := by
    calc χ (13:ℕ) = χ (10:ℕ) * χ (3:ℕ) := by
          rw [hmul4] at hm4; exact hm4
      _ = y^3 * y := by rw [hpow3]
      _ = y^4 := by ring
  have hm5 := map_mul χ (((13:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul5 : (((13:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((5:ℕ)) : ZMod 17) := by decide
  have hpow5 : χ (5:ℕ) = y^5 := by
    calc χ (5:ℕ) = χ (13:ℕ) * χ (3:ℕ) := by
          rw [hmul5] at hm5; exact hm5
      _ = y^4 * y := by rw [hpow4]
      _ = y^5 := by ring
  have hm6 := map_mul χ (((5:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul6 : (((5:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((15:ℕ)) : ZMod 17) := by decide
  have hpow6 : χ (15:ℕ) = y^6 := by
    calc χ (15:ℕ) = χ (5:ℕ) * χ (3:ℕ) := by
          rw [hmul6] at hm6; exact hm6
      _ = y^5 * y := by rw [hpow5]
      _ = y^6 := by ring
  have hm7 := map_mul χ (((15:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul7 : (((15:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((11:ℕ)) : ZMod 17) := by decide
  have hpow7 : χ (11:ℕ) = y^7 := by
    calc χ (11:ℕ) = χ (15:ℕ) * χ (3:ℕ) := by
          rw [hmul7] at hm7; exact hm7
      _ = y^6 * y := by rw [hpow6]
      _ = y^7 := by ring
  have hm8 := map_mul χ (((11:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul8 : (((11:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((16:ℕ)) : ZMod 17) := by decide
  have hpow8 : χ (16:ℕ) = y^8 := by
    calc χ (16:ℕ) = χ (11:ℕ) * χ (3:ℕ) := by
          rw [hmul8] at hm8; exact hm8
      _ = y^7 * y := by rw [hpow7]
      _ = y^8 := by ring
  have hm9 := map_mul χ (((16:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul9 : (((16:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((14:ℕ)) : ZMod 17) := by decide
  have hpow9 : χ (14:ℕ) = y^9 := by
    calc χ (14:ℕ) = χ (16:ℕ) * χ (3:ℕ) := by
          rw [hmul9] at hm9; exact hm9
      _ = y^8 * y := by rw [hpow8]
      _ = y^9 := by ring
  have hm10 := map_mul χ (((14:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul10 : (((14:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((8:ℕ)) : ZMod 17) := by decide
  have hpow10 : χ (8:ℕ) = y^10 := by
    calc χ (8:ℕ) = χ (14:ℕ) * χ (3:ℕ) := by
          rw [hmul10] at hm10; exact hm10
      _ = y^9 * y := by rw [hpow9]
      _ = y^10 := by ring
  have hm11 := map_mul χ (((8:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul11 : (((8:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((7:ℕ)) : ZMod 17) := by decide
  have hpow11 : χ (7:ℕ) = y^11 := by
    calc χ (7:ℕ) = χ (8:ℕ) * χ (3:ℕ) := by
          rw [hmul11] at hm11; exact hm11
      _ = y^10 * y := by rw [hpow10]
      _ = y^11 := by ring
  have hm12 := map_mul χ (((7:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul12 : (((7:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((4:ℕ)) : ZMod 17) := by decide
  have hpow12 : χ (4:ℕ) = y^12 := by
    calc χ (4:ℕ) = χ (7:ℕ) * χ (3:ℕ) := by
          rw [hmul12] at hm12; exact hm12
      _ = y^11 * y := by rw [hpow11]
      _ = y^12 := by ring
  have hm13 := map_mul χ (((4:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul13 : (((4:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((12:ℕ)) : ZMod 17) := by decide
  have hpow13 : χ (12:ℕ) = y^13 := by
    calc χ (12:ℕ) = χ (4:ℕ) * χ (3:ℕ) := by
          rw [hmul13] at hm13; exact hm13
      _ = y^12 * y := by rw [hpow12]
      _ = y^13 := by ring
  have hm14 := map_mul χ (((12:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul14 : (((12:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((2:ℕ)) : ZMod 17) := by decide
  have hpow14 : χ (2:ℕ) = y^14 := by
    calc χ (2:ℕ) = χ (12:ℕ) * χ (3:ℕ) := by
          rw [hmul14] at hm14; exact hm14
      _ = y^13 * y := by rw [hpow13]
      _ = y^14 := by ring
  have hm15 := map_mul χ (((2:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul15 : (((2:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((6:ℕ)) : ZMod 17) := by decide
  have hpow15 : χ (6:ℕ) = y^15 := by
    calc χ (6:ℕ) = χ (2:ℕ) * χ (3:ℕ) := by
          rw [hmul15] at hm15; exact hm15
      _ = y^14 * y := by rw [hpow14]
      _ = y^15 := by ring
  have hm16 := map_mul χ (((6:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul16 : (((6:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((1:ℕ)) : ZMod 17) := by decide
  have hpow16 : χ (1:ℕ) = y^16 := by
    calc χ (1:ℕ) = χ (6:ℕ) * χ (3:ℕ) := by
          rw [hmul16] at hm16; exact hm16
      _ = y^15 * y := by rw [hpow15]
      _ = y^16 := by ring
  have hval : ∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ (kmap a)) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simpa [kmap] using hpow0
    · simpa [kmap] using hpow14
    · simpa [kmap] using hpow1
    · simpa [kmap] using hpow12
    · simpa [kmap] using hpow5
    · simpa [kmap] using hpow15
    · simpa [kmap] using hpow11
    · simpa [kmap] using hpow10
    · simpa [kmap] using hpow2
    · simpa [kmap] using hpow3
    · simpa [kmap] using hpow7
    · simpa [kmap] using hpow13
    · simpa [kmap] using hpow4
    · simpa [kmap] using hpow9
    · simpa [kmap] using hpow6
    · simpa [kmap] using hpow8
    · simpa [kmap] using hzero17
  have hy16 : y^16 = 1 := by rw [← hpow16]; exact h1
  have hync : ‖y‖ = 1 := by
    have h6n : ‖y‖^16 = 1 := by rw [← norm_pow, hy16, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) (by norm_num : 16 ≠ 0)).mp h6n
  have hyn : ‖y‖ ≤ 1 := le_of_eq hync
  have hfactor : (y - 1) * ((y + 1) * ((y^2 + 1) * ((y^4 + 1) * (y^8 + 1)))) = 0 := by
    have e : (y - 1) * ((y + 1) * ((y^2 + 1) * ((y^4 + 1) * (y^8 + 1)))) = y^16 - 1 := by ring
    rw [e, hy16]; ring
  rcases mul_eq_zero.mp hfactor with hcase1 | hrest1
  · -- y = 1
    have hy : y = 1 := by linear_combination hcase1
    have hre : |y.re - ((1:ℝ)/(1))| ≤ 1/1000000 := by
      rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
    have him : |y.im - ((0:ℝ)/(1))| ≤ 1/1000000 := by
      rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
    refine ⟨0, ?_⟩
    refine row_bound_from_close_r8k2d χ ⟨0, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨0, by decide⟩) hyn
    have hdef : TC (wOf 0 3) = ((((1:ℝ)/(1)) : ℝ) : ℂ) + ((((0:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
    change ‖y - TC (wOf 0 3)‖ ≤ 2 / 1000000
    rw [hdef]
    exact close_norm_r8k2d y (((1:ℝ)/(1))) (((0:ℝ)/(1))) hre him
  · rcases mul_eq_zero.mp hrest1 with hcase2 | hrest2
    · -- y = -1
      have hy : y = -1 := by linear_combination hcase2
      have hre : |y.re - ((-1:ℝ)/(1))| ≤ 1/1000000 := by
        rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
      have him : |y.im - ((0:ℝ)/(1))| ≤ 1/1000000 := by
        rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
      refine ⟨8, ?_⟩
      refine row_bound_from_close_r8k2d χ ⟨8, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨8, by decide⟩) hyn
      have hdef : TC (wOf 8 3) = ((((-1:ℝ)/(1)) : ℝ) : ℂ) + ((((0:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
      change ‖y - TC (wOf 8 3)‖ ≤ 2 / 1000000
      rw [hdef]
      exact close_norm_r8k2d y (((-1:ℝ)/(1))) (((0:ℝ)/(1))) hre him
    · rcases mul_eq_zero.mp hrest2 with hcase3 | hrest3
      · -- y^2 = -1
        have hfac2 : (y - Complex.I) * (y + Complex.I) = 0 := by
          have e : (y - Complex.I) * (y + Complex.I) = y^2 + 1 := by
            calc (y - Complex.I) * (y + Complex.I) = y^2 - Complex.I^2 := by ring
              _ = y^2 + 1 := by rw [Complex.I_sq]; ring
          rw [e]; exact hcase3
        rcases mul_eq_zero.mp hfac2 with hyI | hymI
        · have hy : y = Complex.I := by linear_combination hyI
          have hre : |y.re - ((0:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          have him : |y.im - ((1:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          refine ⟨4, ?_⟩
          refine row_bound_from_close_r8k2d χ ⟨4, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨4, by decide⟩) hyn
          have hdef : TC (wOf 4 3) = ((((0:ℝ)/(1)) : ℝ) : ℂ) + ((((1:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
          change ‖y - TC (wOf 4 3)‖ ≤ 2 / 1000000
          rw [hdef]
          exact close_norm_r8k2d y (((0:ℝ)/(1))) (((1:ℝ)/(1))) hre him
        · have hy : y = -Complex.I := by linear_combination hymI
          have hre : |y.re - ((0:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          have him : |y.im - ((-1:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          refine ⟨12, ?_⟩
          refine row_bound_from_close_r8k2d χ ⟨12, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨12, by decide⟩) hyn
          have hdef : TC (wOf 12 3) = ((((0:ℝ)/(1)) : ℝ) : ℂ) + ((((-1:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
          change ‖y - TC (wOf 12 3)‖ ≤ 2 / 1000000
          rw [hdef]
          exact close_norm_r8k2d y (((0:ℝ)/(1))) (((-1:ℝ)/(1))) hre him
      · rcases mul_eq_zero.mp hrest3 with hcase4 | hcase5
        · -- y^4 = -1
          have hfac4 : (y^2 - Complex.I) * (y^2 + Complex.I) = 0 := by
            have e : (y^2 - Complex.I) * (y^2 + Complex.I) = y^4 + 1 := by
              calc (y^2 - Complex.I) * (y^2 + Complex.I) = (y^2)^2 - Complex.I^2 := by ring
                _ = y^4 + 1 := by rw [Complex.I_sq]; ring
            rw [e]; exact hcase4
          rcases mul_eq_zero.mp hfac4 with hy2I | hy2mI
          · -- y^2 = I
            have hy2eq : y^2 = Complex.I := by linear_combination hy2I
            have hre_eq : y.re^2 - y.im^2 = 0 := by
              have h := congrArg Complex.re hy2eq
              rw [(complex_sq_re_im_r8k2d y).1] at h
              simpa using h
            have him_eq : 2*y.re*y.im = 1 := by
              have h := congrArg Complex.im hy2eq
              rw [(complex_sq_re_im_r8k2d y).2] at h
              simpa using h
            have hnorm2x : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
            have hx2 : y.re^2 = 1/2 := by linarith
            have hz2 : y.im^2 = 1/2 := by linarith
            have hprod : y.re * y.im = 1/2 := by linarith
            rcases lt_trichotomy y.re 0 with hxneg | hxzero | hxpos
            · have hzneg : y.im < 0 := by
                by_contra h; push_neg at h
                have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hxneg) h
                nlinarith [hprod]
              have hre : |y.re - ((-7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_lo_r8k2d y.re (le_of_lt hxneg) hx2
              have him : |y.im - ((-7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_hi_r8k2d y.im (le_of_lt hzneg) hz2
              refine ⟨10, ?_⟩
              refine row_bound_from_close_r8k2d χ ⟨10, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨10, by decide⟩) hyn
              have hdef : TC (wOf 10 3) = ((((-7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 10 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_r8k2d y (((-7071067:ℝ)/(10000000))) (((-7071068:ℝ)/(10000000))) hre him
            · exfalso; rw [hxzero] at hx2; norm_num at hx2
            · have hzpos : 0 < y.im := by
                by_contra h; push_neg at h
                have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxpos) h
                nlinarith [hprod]
              have hre : |y.re - ((7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_lo_r8k2d y.re (le_of_lt hxpos) hx2
              have him : |y.im - ((7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_hi_r8k2d y.im (le_of_lt hzpos) hz2
              refine ⟨2, ?_⟩
              refine row_bound_from_close_r8k2d χ ⟨2, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨2, by decide⟩) hyn
              have hdef : TC (wOf 2 3) = ((((7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 2 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_r8k2d y (((7071067:ℝ)/(10000000))) (((7071068:ℝ)/(10000000))) hre him
          · -- y^2 = -I
            have hy2eq : y^2 = -Complex.I := by linear_combination hy2mI
            have hre_eq : y.re^2 - y.im^2 = 0 := by
              have h := congrArg Complex.re hy2eq
              rw [(complex_sq_re_im_r8k2d y).1] at h
              simpa using h
            have him_eq : 2*y.re*y.im = -1 := by
              have h := congrArg Complex.im hy2eq
              rw [(complex_sq_re_im_r8k2d y).2] at h
              simpa using h
            have hnorm2x : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
            have hx2 : y.re^2 = 1/2 := by linarith
            have hz2 : y.im^2 = 1/2 := by linarith
            have hprod : y.re * y.im = -1/2 := by linarith
            rcases lt_trichotomy y.re 0 with hxneg | hxzero | hxpos
            · have hzpos : 0 < y.im := by
                by_contra h; push_neg at h
                have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hxneg) h
                nlinarith [hprod]
              have hre : |y.re - ((-7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_lo_r8k2d y.re (le_of_lt hxneg) hx2
              have him : |y.im - ((7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_hi_r8k2d y.im (le_of_lt hzpos) hz2
              refine ⟨6, ?_⟩
              refine row_bound_from_close_r8k2d χ ⟨6, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨6, by decide⟩) hyn
              have hdef : TC (wOf 6 3) = ((((-7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 6 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_r8k2d y (((-7071067:ℝ)/(10000000))) (((7071068:ℝ)/(10000000))) hre him
            · exfalso; rw [hxzero] at hx2; norm_num at hx2
            · have hzneg : y.im < 0 := by
                by_contra h; push_neg at h
                have := mul_nonneg (le_of_lt hxpos) h
                nlinarith [hprod]
              have hre : |y.re - ((7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_lo_r8k2d y.re (le_of_lt hxpos) hx2
              have him : |y.im - ((-7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_hi_r8k2d y.im (le_of_lt hzneg) hz2
              refine ⟨14, ?_⟩
              refine row_bound_from_close_r8k2d χ ⟨14, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨14, by decide⟩) hyn
              have hdef : TC (wOf 14 3) = ((((7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 14 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_r8k2d y (((7071067:ℝ)/(10000000))) (((-7071068:ℝ)/(10000000))) hre him
        · -- y^8 = -1
          have hy8eq : y^8 = -1 := by linear_combination hcase5
          have hfac8 : (y^4 - Complex.I) * (y^4 + Complex.I) = 0 := by
            have e : (y^4 - Complex.I) * (y^4 + Complex.I) = y^8 + 1 := by
              calc (y^4 - Complex.I) * (y^4 + Complex.I) = (y^4)^2 - Complex.I^2 := by ring
                _ = y^8 + 1 := by rw [Complex.I_sq]; ring
            rw [e]; exact hcase5
          rcases mul_eq_zero.mp hfac8 with hy4I | hy4mI
          · have hy4eq : y^4 = Complex.I := by linear_combination hy4I
            have hre4zero : (y^4).re = 0 := by rw [hy4eq]; simp
            have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by rw [← re_pow_four_r8k2d y]; exact hre4zero
            have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
            have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
              linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
            have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
              linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
            rcases le_or_gt 0 y.re with hxge | hxneg
            · have hxcase := quartic_root_close_pos_r8k2d y.re hxge hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.2, hxge]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨3, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨3, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨3, by decide⟩) hyn
                    have hdef : TC (wOf 3 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 3 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨13, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨13, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨13, by decide⟩) hyn
                    have hdef : TC (wOf 13 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 13 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨1, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨1, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨1, by decide⟩) hyn
                    have hdef : TC (wOf 1 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 1 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨15, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨15, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨15, by decide⟩) hyn
                    have hdef : TC (wOf 15 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 15 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
            · have hxcase := quartic_root_close_neg_r8k2d y.re (le_of_lt hxneg) hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.1, hxneg]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨5, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨5, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨5, by decide⟩) hyn
                    have hdef : TC (wOf 5 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 5 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨11, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨11, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨11, by decide⟩) hyn
                    have hdef : TC (wOf 11 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 11 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨7, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨7, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨7, by decide⟩) hyn
                    have hdef : TC (wOf 7 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 7 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨9, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨9, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨9, by decide⟩) hyn
                    have hdef : TC (wOf 9 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 9 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
          · have hy4eq : y^4 = -Complex.I := by linear_combination hy4mI
            have hre4zero : (y^4).re = 0 := by rw [hy4eq]; simp
            have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by rw [← re_pow_four_r8k2d y]; exact hre4zero
            have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
            have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
              linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
            have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
              linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
            rcases le_or_gt 0 y.re with hxge | hxneg
            · have hxcase := quartic_root_close_pos_r8k2d y.re hxge hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.2, hxge]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨3, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨3, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨3, by decide⟩) hyn
                    have hdef : TC (wOf 3 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 3 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨13, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨13, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨13, by decide⟩) hyn
                    have hdef : TC (wOf 13 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 13 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨1, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨1, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨1, by decide⟩) hyn
                    have hdef : TC (wOf 1 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 1 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨15, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨15, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨15, by decide⟩) hyn
                    have hdef : TC (wOf 15 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 15 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
            · have hxcase := quartic_root_close_neg_r8k2d y.re (le_of_lt hxneg) hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.1, hxneg]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨5, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨5, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨5, by decide⟩) hyn
                    have hdef : TC (wOf 5 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 5 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨11, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨11, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨11, by decide⟩) hyn
                    have hdef : TC (wOf 11 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 11 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_r8k2d y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨7, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨7, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨7, by decide⟩) hyn
                    have hdef : TC (wOf 7 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 7 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_r8k2d y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨9, ?_⟩
                    refine row_bound_from_close_r8k2d χ ⟨9, by decide⟩ y hval ?_ (base_norm_r8k2d ⟨9, by decide⟩) hyn
                    have hdef : TC (wOf 9 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 9 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_r8k2d y (((-9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17
