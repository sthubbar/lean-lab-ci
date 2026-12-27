import LeanLab.HelfgottMajor.SPLIT_leaf_saddle_bound

namespace LeanLab.HelfgottMajor.Decomp511a
open Real MeasureTheory Set Filter
open scoped Topology

private theorem Rt_99_lt_1e6_q9m3 :
    LeanLab.HelfgottMajor.BookL1523.Rt (99 / 100) < (1000000 : ℝ) := by
  unfold LeanLab.HelfgottMajor.BookL1523.Rt
  norm_num

private theorem E_ge_783_q9m3 :
    (0.783 : ℝ) ≤ LeanLab.HelfgottMajor.BookE.E 1000000 := by
  have hE := LeanLab.HelfgottMajor.BookE.E_lower
    (r := 1000000) (rL := 1000000) (rU := 1000000)
    (sL := 1000000) (sU := 1000001) (XL := 700) (uU := 708)
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have htan : Real.arctan 700 = π / 2 - Real.arctan ((700 : ℝ)⁻¹) := by
    have h := Real.arctan_inv_of_pos (x := (700 : ℝ)) (by norm_num)
    linarith
  have hat : Real.arctan ((700 : ℝ)⁻¹) ≤ (700 : ℝ)⁻¹ :=
    Real.arctan_le_self (by positivity)
  have hpi : (3.14 : ℝ) < π := by linarith [LeanLab.HelfgottMajor.BookE.pi_lo]
  have h1 : (0.783 : ℝ) ≤ Real.arctan 700 / 2 - (708 - 1) / 1000000 := by
    rw [htan]
    norm_num at hat ⊢
    linarith
  exact h1.trans hE

private theorem c0_div_c1_ge_700_q9m3 :
    (700 : ℝ) ≤ LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
      LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000 := by
  obtain ⟨t, ht, hRt⟩ := LeanLab.HelfgottMajor.BookL1523.Rt_surj
    (r := (1000000 : ℝ)) (by norm_num)
  have h0 : 0 < t := ht.1
  have h1 : t < 1 := ht.2
  have ht99 : (99 / 100 : ℝ) ≤ t := by
    by_contra h
    push Not at h
    have hmem1 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨h0.le, h1⟩
    have hmem2 : (99 / 100 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hlt := LeanLab.HelfgottMajor.BookL1523.Rt_strictMono hmem1 hmem2 h
    rw [hRt] at hlt
    linarith [Rt_99_lt_1e6_q9m3]
  have hrho : (0 : ℝ) < LeanLab.HelfgottMajor.BookL1523.Rt t := by
    rw [hRt]; norm_num
  let w : ℝ := LeanLab.HelfgottMajor.Decomp639Contour.upsilon
    (LeanLab.HelfgottMajor.BookL1523.Rt t)
  have hw0 : 0 < w := LeanLab.HelfgottMajor.Decomp639Contour.upsilon_pos _ hrho
  have hw1 : w < 1 := LeanLab.HelfgottMajor.Decomp639Contour.upsilon_lt_one _ hrho
  obtain ⟨hc0, hc1, hA⟩ :=
    LeanLab.HelfgottMajor.Decomp639Contour.coefficients_Rt t h0 h1
  have he : (LeanLab.HelfgottMajor.Decomp639Contour.c0
        (LeanLab.HelfgottMajor.BookL1523.Rt t) /
      LeanLab.HelfgottMajor.Decomp639Contour.c1
        (LeanLab.HelfgottMajor.BookL1523.Rt t)) ^ 2 =
      LeanLab.HelfgottMajor.BookL1523.Rt t * t * (w + t) ^ 2 / (4 * w ^ 2) := by
    rw [hc0, hc1]
    change (((w + t) / sqrt (1 + t ^ 2)) /
      (w * (1 - t ^ 2) / (t * (1 + t ^ 2)))) ^ 2 = _
    simp only [div_pow, mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    unfold LeanLab.HelfgottMajor.BookL1523.Rt
    field_simp
  have hfac : ((1 + t) / 2 : ℝ) ≤ (w + t) / (2 * w) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hwt : w * t < t := by nlinarith [mul_lt_mul_of_pos_right hw1 h0]
    nlinarith
  have hsq : ((1 + t) / 2 : ℝ) ^ 2 ≤ ((w + t) / (2 * w)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfac 2
  have hfrac_eq : (w + t) ^ 2 / (4 * w ^ 2) =
      ((w + t) / (2 * w)) ^ 2 := by
    field_simp
    ring
  have htarget : (490000 : ℝ) ≤
      1000000 * t * ((w + t) / (2 * w)) ^ 2 := by
    have h995 : (199 / 200 : ℝ) ≤ (1 + t) / 2 := by linarith
    have hsq995 : (199 / 200 : ℝ) ^ 2 ≤ ((1 + t) / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h995 2
    have hprod : (99 / 100 : ℝ) * (199 / 200 : ℝ) ^ 2 ≤
        t * ((1 + t) / 2) ^ 2 :=
      mul_le_mul ht99 hsq995 (by positivity) (by linarith)
    have hmul : (490000 : ℝ) ≤ 1000000 * (t * ((1 + t) / 2) ^ 2) := by
      norm_num at hprod ⊢
      linarith
    calc (490000 : ℝ) ≤ 1000000 * (t * ((1 + t) / 2) ^ 2) := hmul
      _ ≤ 1000000 * (t * ((w + t) / (2 * w)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 1000000 * t * ((w + t) / (2 * w)) ^ 2 := by ring
  have hsq_ge : (700 : ℝ) ^ 2 ≤
      (LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
        LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000) ^ 2 := by
    have hEq := he
    rw [hRt] at hEq
    have hEq' : (LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
        LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000) ^ 2 =
        1000000 * t * ((w + t) / (2 * w)) ^ 2 := by
      calc _ = 1000000 * t * (w + t) ^ 2 / (4 * w ^ 2) := hEq
        _ = 1000000 * t * ((w + t) ^ 2 / (4 * w ^ 2)) := by ring
        _ = 1000000 * t * ((w + t) / (2 * w)) ^ 2 := by rw [hfrac_eq]
    rw [hEq']
    have h700 : (700 : ℝ) ^ 2 = 490000 := by norm_num
    rw [h700]
    exact htarget
  have hpos : 0 ≤ LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
      LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000 := by
    apply div_nonneg
    · exact (LeanLab.HelfgottMajor.Decomp639Contour.c0_pos _ (by norm_num)).le
    · exact (LeanLab.HelfgottMajor.Decomp639Contour.c1_pos _ (by norm_num)).le
  exact (sq_le_sq₀ (by norm_num) hpos).mp (by simpa using hsq_ge)

private theorem realEndpoint_ge_70pi_q9m3 :
    (70 * π : ℝ) ≤ LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint
      (-1 / 20) (2500 * π ^ 2) := by
  have hrho : LeanLab.HelfgottMajor.Decomp639Contour.rho (-1 / 20) (2500 * π ^ 2)
      = 1000000 := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.rho
    have habs : |2500 * π ^ 2| = 2500 * π ^ 2 :=
      abs_of_pos (by positivity)
    rw [habs]
    have hden : (π * (-1 / 20)) ^ 2 = π ^ 2 / 400 := by ring
    rw [hden]
    have hp : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  unfold LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint
  rw [hrho]
  have hell : LeanLab.HelfgottMajor.Decomp639Contour.ell (-1 / 20) = π / 10 := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.ell
    rw [abs_of_neg (by norm_num : (-1 / 20 : ℝ) < 0)]
    ring
  rw [hell]
  have hge := c0_div_c1_ge_700_q9m3
  calc (70 * π : ℝ) = π / 10 * 700 := by ring
    _ ≤ π / 10 * (LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
        LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000) := by
      apply mul_le_mul_of_nonneg_left hge (by positivity)
    _ = π / 10 * (LeanLab.HelfgottMajor.Decomp639Contour.c0 1000000 /
        LeanLab.HelfgottMajor.Decomp639Contour.c1 1000000) := rfl

private theorem mainCoeff_le_8_q9m3 :
    mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20) ≤ 8 := by
  unfold mainCoefficient
  have hsq : sqrt (2500 * π ^ 2) = 50 * π := by
    rw [show 2500 * π ^ 2 = (50 * π) ^ 2 by ring,
      sqrt_sq (by positivity)]
  have habs : |(-1 / 20 : ℝ)| = 1 / 20 := by
    rw [abs_of_neg (by norm_num)]
    norm_num
  have hmin : min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
      (sqrt (2500 * π ^ 2)) = 50 * π := by
    rw [hsq, habs]
    have hfirst : (2500 * π ^ 2) / (2 * π * (1 / 20)) = 25000 * π := by
      have hp : π ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [hfirst]
    exact min_eq_right (by nlinarith [Real.pi_pos])
  have hminpos : 0 < min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
      (sqrt (2500 * π ^ 2)) := by
    rw [hmin]; positivity
  have hA : min 2 (3.3 * sqrt (2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|)) ≤ 2 :=
    min_le_left _ _
  have hA0 : 0 ≤ min 2 (3.3 * sqrt (2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|)) :=
    le_min (by norm_num) (by positivity)
  have hBmax : max ((7.83 : ℝ) ^ (1 - (1 / 2 : ℝ)))
      ((1.63 : ℝ) ^ ((1 / 2 : ℝ) - 1)) ≤ 3 := by
    apply max_le
    · rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
        ← Real.sqrt_eq_rpow]
      rw [show (3 : ℝ) = sqrt 9 by rw [show (9:ℝ) = 3^2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    · have hb1 : ((1.63 : ℝ) ^ ((1 / 2 : ℝ) - 1)) ≤ 1 := by
        rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1.63), ← Real.sqrt_eq_rpow]
        apply inv_le_one_of_one_le₀
        rw [show (1 : ℝ) = sqrt 1 by simp]
        exact sqrt_le_sqrt (by norm_num)
      linarith
  have hB : 1 + max ((7.83 : ℝ) ^ (1 - (1 / 2 : ℝ)))
      ((1.63 : ℝ) ^ ((1 / 2 : ℝ) - 1)) ≤ 4 := by linarith
  have hB0 : 0 ≤ 1 + max ((7.83 : ℝ) ^ (1 - (1 / 2 : ℝ)))
      ((1.63 : ℝ) ^ ((1 / 2 : ℝ) - 1)) := by positivity
  have hC : ((3 / 2 : ℝ) /
      min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
        (sqrt (2500 * π ^ 2))) ^ (1 - (1 / 2 : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one
    · positivity
    · rw [hmin]
      rw [div_le_one (by positivity)]
      nlinarith [LeanLab.HelfgottMajor.BookE.pi_lo]
    · norm_num
  have hC0 : 0 ≤ ((3 / 2 : ℝ) /
      min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
        (sqrt (2500 * π ^ 2))) ^ (1 - (1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  calc
    min 2 (3.3 * sqrt (2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|)) *
        (1 + max ((7.83 : ℝ) ^ (1 - (1 / 2 : ℝ)))
          ((1.63 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
        ((3 / 2 : ℝ) /
          min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
            (sqrt (2500 * π ^ 2))) ^ (1 - (1 / 2 : ℝ))
      ≤ 2 * 4 * 1 := by
        gcongr
    _ = 8 := by norm_num


private theorem cut_endpoint_min_q9m3 :
    min ((2500 * π ^ 2) / (2 * π * |(-1 / 20 : ℝ)|))
        (5 / 4 * sqrt (2500 * π ^ 2)) = 125 / 2 * π := by
  have hsq : sqrt (2500 * π ^ 2) = 50 * π := by
    rw [show 2500 * π ^ 2 = (50 * π) ^ 2 by ring, sqrt_sq (by positivity)]
  have habs : |(-1 / 20 : ℝ)| = 1 / 20 := by
    rw [abs_of_neg (by norm_num)]
    norm_num
  rw [hsq, habs]
  have hfirst : (2500 * π ^ 2) / (2 * π * (1 / 20)) = 25000 * π := by
    have hp : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hfirst]
  rw [show (5 / 4 : ℝ) * (50 * π) = 125 / 2 * π by ring]
  exact min_eq_right (by nlinarith [Real.pi_pos])

private theorem kernel_cut_formula_q9m3 {x : ℝ} (hx : 0 < x) :
    LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20)
        ((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) x =
      ((Real.exp (-x ^ 2 / 2) / Real.sqrt x : ℝ) : ℂ) *
        Complex.exp ((((2500 * π ^ 2) * Real.log x - π / 10 * x : ℝ) : ℂ) *
          Complex.I) := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log hx.le).symm
  have hpow : (x : ℂ) ^
        (((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) - 1) =
      ((Real.sqrt x)⁻¹ : ℂ) *
        Complex.exp ((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) := by
    have hs1 : (((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) - 1) =
        ((-1 / 2 : ℝ) : ℂ) + (((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hs1, Complex.cpow_add _ _ hxne]
    have hfirst : (x : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) = ((Real.sqrt x)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_cpow hx.le (-1 / 2)]
      congr 1
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le,
        Real.sqrt_eq_rpow]
      simp
    have hsecond : (x : ℂ) ^ (((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hxne, hlog]
      congr 1
      push_cast
      ring
    rw [hfirst, hsecond]
  unfold LeanLab.HelfgottMajor.Decomp639Contour.contourKernel
  rw [hpow]
  have hE1 : Complex.exp (-(x : ℂ) ^ 2 / 2 + 2 * (π : ℂ) * Complex.I *
        ((-1 / 20 : ℝ) : ℂ) * (x : ℂ)) =
      ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (((-(π / 10) * x : ℝ) : ℂ) * Complex.I) := by
    have hexpr : -(x : ℂ) ^ 2 / 2 + 2 * (π : ℂ) * Complex.I *
        ((-1 / 20 : ℝ) : ℂ) * (x : ℂ) =
        ((-x ^ 2 / 2 : ℝ) : ℂ) + (((-(π / 10) * x : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexpr, Complex.exp_add, ← Complex.ofReal_exp]
  rw [hE1]
  have hcomb : ((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) +
        (((-(π / 10) * x : ℝ) : ℂ) * Complex.I) =
      ((((2500 * π ^ 2) * Real.log x - π / 10 * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc ((Real.sqrt x)⁻¹ : ℂ) *
        Complex.exp ((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) *
          (((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
            Complex.exp (((-(π / 10) * x : ℝ) : ℂ) * Complex.I))
      = (((Real.sqrt x)⁻¹ : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) *
          (Complex.exp ((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(π / 10) * x : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (((Real.sqrt x)⁻¹ : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) *
          Complex.exp (((((2500 * π ^ 2) * Real.log x : ℝ) : ℂ) * Complex.I) +
            (((-(π / 10) * x : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_add]
    _ = ((Real.exp (-x ^ 2 / 2) / Real.sqrt x : ℝ) : ℂ) *
          Complex.exp ((((2500 * π ^ 2) * Real.log x - π / 10 * x : ℝ) : ℂ) *
            Complex.I) := by
        rw [hcomb]
        congr 1
        rw [← Complex.ofReal_inv]
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hsx]

private theorem cut_re_pointwise_q9m3 {x : ℝ} (hx : 0 < x) (φX : ℝ) :
    (Complex.exp (((-φX : ℝ) : ℂ) * Complex.I) *
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20)
        ((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) x).re =
      (Real.exp (-x ^ 2 / 2) / Real.sqrt x) *
        Real.cos ((((2500 * π ^ 2) * Real.log x - π / 10 * x) - φX)) := by
  rw [kernel_cut_formula_q9m3 hx]
  rw [mul_left_comm, ← Complex.exp_add]
  have harg : (((-φX : ℝ) : ℂ) * Complex.I) +
        ((((2500 * π ^ 2) * Real.log x - π / 10 * x : ℝ) : ℂ) * Complex.I) =
      ((((2500 * π ^ 2) * Real.log x - π / 10 * x - φX : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem cut_phase_bounds_q9m3 :
    ∀ x ∈ Set.Icc (125 / 2 * π) (125 / 2 * π + 1 / 100),
      0 ≤ (2500 * π ^ 2 * Real.log x - π / 10 * x) -
            (2500 * π ^ 2 * Real.log (125 / 2 * π) - π / 10 * (125 / 2 * π)) ∧
        (2500 * π ^ 2 * Real.log x - π / 10 * x) -
            (2500 * π ^ 2 * Real.log (125 / 2 * π) - π / 10 * (125 / 2 * π)) ≤
          (399 * π / 10) * (x - 125 / 2 * π) := by
  set X : ℝ := 125 / 2 * π with hXdef
  intro x hx
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have hxpos : 0 < x := lt_of_lt_of_le hXpos hx.1
  have hpi3 : (3 : ℝ) < π := by linarith [LeanLab.HelfgottMajor.BookE.pi_lo]
  have hpihi := LeanLab.HelfgottMajor.BookE.pi_hi
  have hx200 : x ≤ 200 := by
    have hXlt : X < 197 := by
      rw [hXdef]
      nlinarith [hpihi]
    linarith [hx.2]
  have hlogeq : Real.log x - Real.log X = Real.log (x / X) := by
    rw [Real.log_div hxpos.ne' hXpos.ne']
  have hUp : Real.log (x / X) ≤ x / X - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxpos hXpos)
  have hkeyUp : (2500 * π ^ 2) * (x / X - 1) = 40 * π * (x - X) := by
    rw [hXdef]
    have hp : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hmulUp : (2500 * π ^ 2) * Real.log (x / X) ≤
      (2500 * π ^ 2) * (x / X - 1) :=
    mul_le_mul_of_nonneg_left hUp (by positivity)
  have hLowerLog : 1 - X / x ≤ Real.log (x / X) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hxpos hXpos))
    have h1 : Real.log (x / X)⁻¹ = - Real.log (x / X) := Real.log_inv _
    have h2 : (x / X)⁻¹ = X / x := by field_simp
    rw [h1, h2] at hinv
    linarith
  have hfac : 0 ≤ 2500 * π ^ 2 / x - π / 10 := by
    have hτ : (22500 : ℝ) < 2500 * π ^ 2 := by nlinarith [hpi3, Real.pi_pos]
    have hdiv : (22500 : ℝ) / x ≤ 2500 * π ^ 2 / x := by
      apply div_le_div_of_nonneg_right hτ.le hxpos.le
    have hxle : (22500 : ℝ) / 200 ≤ (22500 : ℝ) / x := by
      apply div_le_div_of_nonneg_left (by norm_num) hxpos hx200
    have hpi10 : π / 10 < 0.4 := by nlinarith [hpihi]
    have hbound : (22500 : ℝ) / x ≥ 112.5 := by
      calc (112.5 : ℝ) = 22500 / 200 := by norm_num
        _ ≤ 22500 / x := hxle
    linarith
  have hgoal_eq : (2500 * π ^ 2 * Real.log x - π / 10 * x) -
      (2500 * π ^ 2 * Real.log X - π / 10 * X) =
      2500 * π ^ 2 * (Real.log x - Real.log X) - π / 10 * (x - X) := by ring
  rw [hgoal_eq, hlogeq]
  constructor
  · have hmulLow := mul_le_mul_of_nonneg_left hLowerLog (by positivity :
        0 ≤ (2500 * π ^ 2 : ℝ))
    have hid : (2500 * π ^ 2) * (1 - X / x) = 2500 * π ^ 2 / x * (x - X) := by
      field_simp
    have hstep : 2500 * π ^ 2 / x * (x - X) ≤ 2500 * π ^ 2 * Real.log (x / X) := by
      rw [← hid]; exact hmulLow
    calc (0 : ℝ) ≤ (2500 * π ^ 2 / x - π / 10) * (x - X) :=
          mul_nonneg hfac (by linarith [hx.1])
      _ = 2500 * π ^ 2 / x * (x - X) - π / 10 * (x - X) := by ring
      _ ≤ 2500 * π ^ 2 * Real.log (x / X) - π / 10 * (x - X) := by linarith
  · have hstep : 2500 * π ^ 2 * Real.log (x / X) - π / 10 * (x - X) ≤
        2500 * π ^ 2 * (x / X - 1) - π / 10 * (x - X) := by linarith [hmulUp]
    have hfin : 2500 * π ^ 2 * (x / X - 1) - π / 10 * (x - X) =
        (399 * π / 10) * (x - X) := by
      rw [hkeyUp]; ring
    linarith

private theorem cut_cos_integral_q9m3 (ω a b : ℝ) (hω : ω ≠ 0) :
    ∫ x in a..b, Real.cos (ω * (x - a)) = Real.sin (ω * (b - a)) / ω := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.sin (ω * (t - a)) / ω)
        (Real.cos (ω * (x - a))) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => ω * (t - a)) ω x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul ω
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (ω * (t - a)))
        (Real.cos (ω * (x - a)) * ω) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ω * (x - a))).comp x h1
    have h3 := h2.div_const ω
    convert h3 using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (ω * (x - a))) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => Real.cos (ω * (x - a))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, Real.sin_zero, zero_div, sub_zero]

private theorem cut_exp_tail_integral_q9m3 (Y b : ℝ) (hY : 0 < Y) (hYb : Y ≤ b) :
    ∫ x in Y..b, Real.exp (-Y * (x - Y)) ≤ 1 / Y := by
  have hderiv : ∀ x ∈ Set.uIcc Y b,
      HasDerivAt (fun t : ℝ => - Real.exp (-Y * (t - Y)) / Y)
        (Real.exp (-Y * (x - Y))) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => -Y * (t - Y)) (-Y) x := by
      simpa using (((hasDerivAt_id x).sub_const Y).const_mul (-Y))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-Y * (t - Y)))
        (Real.exp (-Y * (x - Y)) * -Y) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-Y * (x - Y))).comp x h1
    have h3 := h2.neg.div_const Y
    convert h3 using 1
    field_simp [hY.ne']
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-Y * (x - Y))) volume Y b :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-Y * (x - Y))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 < Real.exp (-Y * (b - Y)) := Real.exp_pos _
  have hle : - Real.exp (-Y * (b - Y)) / Y -
        (- Real.exp (-Y * (Y - Y)) / Y) ≤ 1 / Y := by
    have hsub : Real.exp (-Y * (Y - Y)) = 1 := by simp
    rw [hsub]
    have hnonneg : 0 ≤ Real.exp (-Y * (b - Y)) / Y := by positivity
    have hid2 : - Real.exp (-Y * (b - Y)) / Y - (-1 / Y) =
        1 / Y - Real.exp (-Y * (b - Y)) / Y := by ring
    rw [hid2]
    linarith
  exact hle

set_option maxHeartbeats 2000000 in
private theorem cut_integral_ge_q9m3 :
    (1 / 1000000 : ℝ) * Real.exp (-(1953.125 * π ^ 2)) ≤
      ‖∫ x : ℝ in Set.Ioc (125 / 2 * π)
        (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint (-1 / 20) (2500 * π ^ 2)),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20)
          ((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) x‖ := by
  set X : ℝ := 125 / 2 * π with hXdef
  set Y : ℝ := X + 1 / 100 with hYdef
  set b : ℝ := LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint (-1 / 20)
    (2500 * π ^ 2) with hbdef
  set τ : ℝ := 2500 * π ^ 2 with hτdef
  set ω : ℝ := 399 * π / 10 with hωdef
  set φX : ℝ := τ * Real.log X - π / 10 * X with hφXdef
  set s : ℂ := (1 / 2 : ℂ) + ((τ : ℝ) : ℂ) * Complex.I with hsdef
  set F : ℝ → ℂ := fun x =>
    LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20) s x with hFdef
  set e : ℂ := Complex.exp (((-φX : ℝ) : ℂ) * Complex.I) with hedef
  set g : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt x with hgdef
  set gY : ℝ := g Y with hgYdef
  have hpi_lo := LeanLab.HelfgottMajor.BookE.pi_lo
  have hpi_hi := LeanLab.HelfgottMajor.BookE.pi_hi
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have hXgt : (195 : ℝ) < X := by rw [hXdef]; nlinarith [hpi_lo]
  have hXlt : X < 200 := by rw [hXdef]; nlinarith [hpi_hi]
  have hYpos : 0 < Y := by rw [hYdef]; linarith
  have hXY : X < Y := by rw [hYdef]; linarith
  have hYgt : (195 : ℝ) < Y := by rw [hYdef]; linarith
  have hYlt225 : Y < 225 := by rw [hYdef]; linarith
  have hXb : X ≤ b := by
    rw [hbdef]
    have hb70 := realEndpoint_ge_70pi_q9m3
    have : X < 70 * π := by rw [hXdef]; nlinarith [Real.pi_pos]
    linarith
  have hYb : Y ≤ b := by
    rw [hbdef]
    have hb70 := realEndpoint_ge_70pi_q9m3
    have : Y < 70 * π := by rw [hYdef, hXdef]; nlinarith [hpi_lo]
    linarith
  have hFcont : ContinuousOn F (Set.Icc X b) := by
    have hdiff := LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_differentiable
      (-1 / 20) s
    refine hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_
    intro x hx
    change 0 < (x : ℂ).re
    rw [Complex.ofReal_re]
    exact lt_of_lt_of_le hXpos hx.1
  have hIntXY : IntervalIntegrable F volume X Y := by
    have hc : ContinuousOn F (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY.le]
      exact hFcont.mono (fun x hx => ⟨hx.1, hx.2.trans hYb⟩)
    exact hc.intervalIntegrable
  have hIntYb : IntervalIntegrable F volume Y b := by
    have hc : ContinuousOn F (Set.uIcc Y b) := by
      rw [Set.uIcc_of_le hYb]
      exact hFcont.mono (fun x hx => ⟨(le_of_lt hXY).trans hx.1, hx.2⟩)
    exact hc.intervalIntegrable
  have hIntXb : IntervalIntegrable F volume X b := by
    have hc : ContinuousOn F (Set.uIcc X b) := by
      rw [Set.uIcc_of_le hXb]
      exact hFcont
    exact hc.intervalIntegrable
  have hGcont : ContinuousOn (fun x : ℝ => e * F x) (Set.Icc X b) :=
    continuousOn_const.mul hFcont
  have hGintXY : IntervalIntegrable (fun x : ℝ => e * F x) volume X Y := by
    have hc : ContinuousOn (fun x : ℝ => e * F x) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY.le]
      exact hGcont.mono (fun x hx => ⟨hx.1, hx.2.trans hYb⟩)
    exact hc.intervalIntegrable
  have hGintYb : IntervalIntegrable (fun x : ℝ => e * F x) volume Y b := by
    have hc : ContinuousOn (fun x : ℝ => e * F x) (Set.uIcc Y b) := by
      rw [Set.uIcc_of_le hYb]
      exact hGcont.mono (fun x hx => ⟨(le_of_lt hXY).trans hx.1, hx.2⟩)
    exact hc.intervalIntegrable
  have hGintXb : IntervalIntegrable (fun x : ℝ => e * F x) volume X b := by
    have hc : ContinuousOn (fun x : ℝ => e * F x) (Set.uIcc X b) := by
      rw [Set.uIcc_of_le hXb]
      exact hGcont
    exact hc.intervalIntegrable
  have hpt : ∀ x : ℝ, 0 < x →
      (e * F x).re = g x * Real.cos ((τ * Real.log x - π / 10 * x) - φX) := by
    intro x hx
    have h := cut_re_pointwise_q9m3 hx φX
    simpa [hedef, hFdef, hsdef, hτdef, hgdef] using h
  have hph : ∀ x ∈ Set.Icc X Y,
      0 ≤ (τ * Real.log x - π / 10 * x) - φX ∧
      (τ * Real.log x - π / 10 * x) - φX ≤ ω * (x - X) := by
    intro x hx
    have hx' : x ∈ Set.Icc (125 / 2 * π) (125 / 2 * π + 1 / 100) := by
      simpa [hXdef, hYdef] using hx
    have h0 := cut_phase_bounds_q9m3 x hx'
    constructor
    · simpa [hτdef, hφXdef, hXdef] using h0.1
    · simpa [hτdef, hφXdef, hXdef, hωdef] using h0.2
  have hgY_nonneg : 0 ≤ gY := by
    rw [hgYdef]
    have hYsp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    rw [show g Y = Real.exp (-Y ^ 2 / 2) / Real.sqrt Y by rw [hgdef]]
    positivity
  have hcos_ge : ∀ x ∈ Set.Icc X Y,
      gY * Real.cos (ω * (x - X)) ≤ (e * F x).re := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hXpos hx.1
    obtain ⟨hph0, hph1⟩ := hph x hx
    have hgx : g Y ≤ g x := by
      have hx2 : x ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hxpos.le hx.2 2
      have hexp : Real.exp (-Y ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsqrt : Real.sqrt x ≤ Real.sqrt Y := Real.sqrt_le_sqrt hx.2
      have hxsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hYsp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
      have h1 : g Y = Real.exp (-Y ^ 2 / 2) / Real.sqrt Y := by rw [hgdef]
      have h2 : g x = Real.exp (-x ^ 2 / 2) / Real.sqrt x := by rw [hgdef]
      rw [h1, h2, div_le_div_iff₀ hYsp hxsp]
      exact mul_le_mul hexp hsqrt (Real.sqrt_nonneg x) (Real.exp_pos _).le
    have hωpos : 0 < ω := by rw [hωdef]; positivity
    have hωle126 : ω ≤ 126 := by rw [hωdef]; nlinarith [hpi_hi]
    have hdx0 : 0 ≤ x - X := by linarith [hx.1]
    have hdx001 : x - X ≤ 1 / 100 := by linarith [hx.2]
    have hprod_le : ω * (x - X) ≤ 126 * (1 / 100) :=
      mul_le_mul hωle126 hdx001 hdx0 (by norm_num)
    have hb_le_pi2 : ω * (x - X) ≤ π / 2 := by nlinarith [hpi_lo, Real.pi_pos]
    have hb_le_pi : ω * (x - X) ≤ π := by linarith [Real.pi_pos, hb_le_pi2]
    have hb0 : 0 ≤ ω * (x - X) := mul_nonneg hωpos.le hdx0
    have hcos_b_nonneg : 0 ≤ Real.cos (ω * (x - X)) := by
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le _ hb_le_pi2
      linarith [Real.pi_pos, hb0]
    have hcos_ineq : Real.cos (ω * (x - X)) ≤
        Real.cos ((τ * Real.log x - π / 10 * x) - φX) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hph0 hb_le_pi hph1
    have hgx_nonneg : 0 ≤ g x := by
      have hxsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      rw [show g x = Real.exp (-x ^ 2 / 2) / Real.sqrt x by rw [hgdef]]
      positivity
    rw [hpt x hxpos, hgYdef]
    calc g Y * Real.cos (ω * (x - X))
        ≤ g x * Real.cos (ω * (x - X)) :=
          mul_le_mul_of_nonneg_right hgx hcos_b_nonneg
      _ ≤ g x * Real.cos ((τ * Real.log x - π / 10 * x) - φX) :=
          mul_le_mul_of_nonneg_left hcos_ineq hgx_nonneg
  have hHcont : ContinuousOn (fun x : ℝ => (e * F x).re) (Set.Icc X b) :=
    Complex.continuous_re.comp_continuousOn hGcont
  have hIntHXY : IntervalIntegrable (fun x : ℝ => (e * F x).re) volume X Y := by
    have hc : ContinuousOn (fun x : ℝ => (e * F x).re) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY.le]
      exact hHcont.mono (fun x hx => ⟨hx.1, hx.2.trans hYb⟩)
    exact hc.intervalIntegrable
  have hCint : IntervalIntegrable (fun x : ℝ => gY * Real.cos (ω * (x - X)))
      volume X Y :=
    (by fun_prop : Continuous fun x : ℝ => gY * Real.cos (ω * (x - X))).intervalIntegrable _ _
  have hωpos : 0 < ω := by rw [hωdef]; positivity
  have hωle126 : ω ≤ 126 := by rw [hωdef]; nlinarith [hpi_hi]
  have hsin_lower : (4 / 5 : ℝ) ≤ Real.sin (ω * (Y - X)) := by
    have harg : ω * (Y - X) = 399 * π / 1000 := by
      rw [hωdef, hYdef]
      field_simp
      ring
    rw [harg]
    have hpi3 : -(π / 2) ≤ π / 3 := by nlinarith [Real.pi_pos]
    have hθle : 399 * π / 1000 ≤ π / 2 := by
      have : (399 : ℝ) / 1000 ≤ 1 / 2 := by norm_num
      nlinarith [Real.pi_pos]
    have hθge : π / 3 ≤ 399 * π / 1000 := by
      have : (1 : ℝ) / 3 ≤ 399 / 1000 := by norm_num
      nlinarith [Real.pi_pos]
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two hpi3 hθle hθge
    rw [Real.sin_pi_div_three] at hs
    have hsqrt3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) by
        rw [sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h45 : (4 / 5 : ℝ) ≤ Real.sqrt 3 / 2 := by linarith
    exact h45.trans hs
  have hfrac : (1 / 160 : ℝ) ≤ Real.sin (ω * (Y - X)) / ω := by
    have h1 : (4 / 5 : ℝ) / 126 ≤ Real.sin (ω * (Y - X)) / ω := by
      have hdiv : (4 / 5 : ℝ) / 126 ≤ (4 / 5) / ω :=
        div_le_div_of_nonneg_left (by norm_num) hωpos hωle126
      have hdiv2 : (4 / 5 : ℝ) / ω ≤ Real.sin (ω * (Y - X)) / ω :=
        div_le_div_of_nonneg_right hsin_lower hωpos.le
      exact hdiv.trans hdiv2
    have hnum : (1 / 160 : ℝ) ≤ (4 / 5) / 126 := by norm_num
    exact hnum.trans h1
  have hCintval : (∫ x in X..Y, gY * Real.cos (ω * (x - X))) =
      gY * (Real.sin (ω * (Y - X)) / ω) := by
    rw [intervalIntegral.integral_const_mul]
    rw [cut_cos_integral_q9m3 ω X Y hωpos.ne']
  have hlowerInt : gY * (1 / 160) ≤ ∫ x in X..Y, (e * F x).re := by
    have hmono := intervalIntegral.integral_mono_on hXY.le hCint hIntHXY
      (fun x hx => hcos_ge x hx)
    calc gY * (1 / 160) ≤ gY * (Real.sin (ω * (Y - X)) / ω) :=
          mul_le_mul_of_nonneg_left hfrac hgY_nonneg
      _ = ∫ x in X..Y, gY * Real.cos (ω * (x - X)) := hCintval.symm
      _ ≤ ∫ x in X..Y, (e * F x).re := hmono
  have hHcontYb : ContinuousOn (fun x : ℝ => (e * F x).re) (Set.Icc Y b) :=
    hHcont.mono (fun x hx => ⟨le_trans (le_of_lt hXY) hx.1, hx.2⟩)
  have hIntHYb : IntervalIntegrable (fun x : ℝ => (e * F x).re) volume Y b := by
    have hc : ContinuousOn (fun x : ℝ => (e * F x).re) (Set.uIcc Y b) := by
      rw [Set.uIcc_of_le hYb]
      exact hHcontYb
    exact hc.intervalIntegrable
  have hIntAbs : IntervalIntegrable (fun x : ℝ => |(e * F x).re|) volume Y b := by
    have hc : ContinuousOn (fun x : ℝ => |(e * F x).re|) (Set.uIcc Y b) := by
      rw [Set.uIcc_of_le hYb]
      exact continuous_abs.comp_continuousOn hHcontYb
    exact hc.intervalIntegrable
  have htail_pt : ∀ x ∈ Set.Icc Y b,
      |(e * F x).re| ≤ gY * Real.exp (-Y * (x - Y)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hYpos hx.1
    have hxY : Y ≤ x := hx.1
    have hgxY : g x ≤ g Y * Real.exp (-Y * (x - Y)) := by
      have hx2' : 2 * Y * (x - Y) ≤ x ^ 2 - Y ^ 2 := by
        have hdiff_eq : x ^ 2 - Y ^ 2 - 2 * Y * (x - Y) = (x - Y) ^ 2 := by ring
        have hsq : 0 ≤ (x - Y) ^ 2 := sq_nonneg _
        linarith
      have hexp : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-Y ^ 2 / 2 - Y * (x - Y)) := by
        apply Real.exp_le_exp.mpr
        linarith [hx2']
      have hsqrt : Real.sqrt Y ≤ Real.sqrt x := Real.sqrt_le_sqrt hxY
      have hYsp := Real.sqrt_pos.mpr hYpos
      have hxsp := Real.sqrt_pos.mpr hxpos
      have h1 : g x = Real.exp (-x ^ 2 / 2) / Real.sqrt x := by rw [hgdef]
      have h2 : g Y = Real.exp (-Y ^ 2 / 2) / Real.sqrt Y := by rw [hgdef]
      rw [h1, h2]
      have hinv : (1 : ℝ) / Real.sqrt x ≤ 1 / Real.sqrt Y :=
        one_div_le_one_div_of_le hYsp hsqrt
      calc Real.exp (-x ^ 2 / 2) / Real.sqrt x
          = Real.exp (-x ^ 2 / 2) * (1 / Real.sqrt x) := by ring
        _ ≤ Real.exp (-Y ^ 2 / 2 - Y * (x - Y)) * (1 / Real.sqrt Y) :=
            mul_le_mul hexp hinv (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (-Y ^ 2 / 2) / Real.sqrt Y) * Real.exp (-Y * (x - Y)) := by
            rw [show -Y ^ 2 / 2 - Y * (x - Y) =
              (-Y ^ 2 / 2) + (-(Y * (x - Y))) by ring, Real.exp_add, Real.exp_neg]
            field_simp [hYsp.ne']
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hgx_nonneg : 0 ≤ g x := by
      have hxsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      rw [show g x = Real.exp (-x ^ 2 / 2) / Real.sqrt x by rw [hgdef]]
      positivity
    rw [hpt x hxpos]
    have hcosabs : |Real.cos ((τ * Real.log x - π / 10 * x) - φX)| ≤ 1 :=
      Real.abs_cos_le_one _
    calc |g x * Real.cos ((τ * Real.log x - π / 10 * x) - φX)|
        = g x * |Real.cos ((τ * Real.log x - π / 10 * x) - φX)| := by
          rw [abs_mul, abs_of_nonneg hgx_nonneg]
      _ ≤ g x * 1 := mul_le_mul_of_nonneg_left hcosabs hgx_nonneg
      _ = g x := by ring
      _ ≤ gY * Real.exp (-Y * (x - Y)) := by
          rw [hgYdef]
          exact hgxY
  have hExpint : IntervalIntegrable (fun x : ℝ => gY * Real.exp (-Y * (x - Y)))
      volume Y b :=
    (by fun_prop : Continuous fun x : ℝ => gY * Real.exp (-Y * (x - Y))).intervalIntegrable _ _
  have hUMono := intervalIntegral.integral_mono_on hYb hIntAbs hExpint htail_pt
  have hGtab := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hYb
    (f := fun x : ℝ => (e * F x).re)
  have hExpVal := cut_exp_tail_integral_q9m3 Y b hYpos hYb
  have hupperYb : |∫ x in Y..b, (e * F x).re| ≤ gY / Y := by
    calc |∫ x in Y..b, (e * F x).re|
        ≤ ∫ x in Y..b, |(e * F x).re| := hGtab
      _ ≤ ∫ x in Y..b, gY * Real.exp (-Y * (x - Y)) := hUMono
      _ = gY * ∫ x in Y..b, Real.exp (-Y * (x - Y)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ gY * (1 / Y) := mul_le_mul_of_nonneg_left hExpVal hgY_nonneg
      _ = gY / Y := by ring
  have hReIdentity : Complex.re (e * (∫ x in X..b, F x)) =
      ∫ x in X..b, (e * F x).re := by
    rw [← intervalIntegral.integral_const_mul e F]
    exact (intervalIntegral.intervalIntegral_re hGintXb).symm
  have hReSplit : (∫ x in X..b, (e * F x).re) =
      (∫ x in X..Y, (e * F x).re) + ∫ x in Y..b, (e * F x).re := by
    rw [show (∫ x in X..b, (e * F x).re) =
          Complex.re (∫ x in X..b, e * F x) from
          intervalIntegral.intervalIntegral_re hGintXb,
        show (∫ x in X..Y, (e * F x).re) =
          Complex.re (∫ x in X..Y, e * F x) from
          intervalIntegral.intervalIntegral_re hGintXY,
        show (∫ x in Y..b, (e * F x).re) =
          Complex.re (∫ x in Y..b, e * F x) from
          intervalIntegral.intervalIntegral_re hGintYb,
        ← Complex.add_re,
        ← intervalIntegral.integral_add_adjacent_intervals hGintXY hGintYb]
  have hReTotalLower : gY * (1 / 160) - gY / Y ≤
      Complex.re (e * (∫ x in X..b, F x)) := by
    rw [hReIdentity, hReSplit]
    have hneg := neg_abs_le (∫ x in Y..b, (e * F x).re)
    linarith only [hlowerInt, hupperYb, hneg]
  have hdiff : (1 / 160 : ℝ) - 1 / Y ≥ 1 / 1000 := by
    have hYle : 1 / Y ≤ 1 / 195 :=
      one_div_le_one_div_of_le (by norm_num) hYgt.le
    have hc1 : (1 / 160 : ℝ) - 1 / 195 = 7 / 6240 := by norm_num
    have hc2 : (1 / 1000 : ℝ) ≤ 7 / 6240 := by norm_num
    linarith only [hYle, hc1, hc2]
  have hnet : gY * (1 / 1000) ≤ gY * (1 / 160) - gY / Y := by
    calc gY * (1 / 1000) ≤ gY * (1 / 160 - 1 / Y) :=
          mul_le_mul_of_nonneg_left hdiff hgY_nonneg
      _ = gY * (1 / 160) - gY / Y := by ring
  have hYsq : Y ^ 2 / 2 ≤ X ^ 2 / 2 + 3 := by
    have hYX : Y - X = 1 / 100 := by rw [hYdef]; ring
    have hsum : Y + X < 425 := by linarith [hYlt225, hXlt]
    have hfac : 0 ≤ (Y - X) * (425 - (Y + X)) := by
      apply mul_nonneg (by linarith [hYX]) (by linarith [hsum])
    nlinarith [hYX, hfac]
  have hexpYge : Real.exp (-X ^ 2 / 2) * Real.exp (-3) ≤ Real.exp (-Y ^ 2 / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hsqrtYle : Real.sqrt Y ≤ 15 := by
    have h := Real.sqrt_le_sqrt (le_of_lt hYlt225)
    rwa [show (225 : ℝ) = (15 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
  have hgY_lower : Real.exp (-X ^ 2 / 2) * (Real.exp (-3) / 15) ≤ gY := by
    have h1 : gY = Real.exp (-Y ^ 2 / 2) / Real.sqrt Y := by
      rw [hgYdef, hgdef]
    rw [h1]
    have hYsp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have hinv : (1 : ℝ) / Real.sqrt Y ≥ 1 / 15 :=
      one_div_le_one_div_of_le hYsp hsqrtYle
    calc Real.exp (-X ^ 2 / 2) * (Real.exp (-3) / 15)
        = (Real.exp (-X ^ 2 / 2) * Real.exp (-3)) * (1 / 15) := by ring
      _ ≤ Real.exp (-Y ^ 2 / 2) * (1 / Real.sqrt Y) :=
          mul_le_mul hexpYge hinv (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-Y ^ 2 / 2) / Real.sqrt Y := by ring
  have hexpneg3_gt : (1 / 27 : ℝ) < Real.exp (-3) := by
    have h3 : Real.exp (3 : ℝ) < 27 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := Real.exp_one_lt_three
      have h0 := Real.exp_pos 1
      have := pow_lt_pow_left₀ h1 h0.le (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this ⊢
      exact this
    have hneg : Real.exp (-3 : ℝ) = 1 / Real.exp 3 := by rw [Real.exp_neg, one_div]
    rw [hneg]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 3) h3
  have hcoef1 : (1 / 1000000 : ℝ) ≤ (Real.exp (-3) / 15) * (1 / 1000) := by
    have h1 : (1 / 27 : ℝ) ≤ Real.exp (-3) := le_of_lt hexpneg3_gt
    have hpos : (1 / 27 : ℝ) * (1 / 15) * (1 / 1000) ≤
        (Real.exp (-3) / 15) * (1 / 1000) := by
      calc (1 / 27 : ℝ) * (1 / 15) * (1 / 1000)
          = ((1 / 27 : ℝ) * (1 / 15)) * (1 / 1000) := by ring
        _ ≤ (Real.exp (-3) * (1 / 15)) * (1 / 1000) := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = (Real.exp (-3) / 15) * (1 / 1000) := by ring
    norm_num at hpos ⊢
    linarith
  have hlow_base : (1 / 1000000 : ℝ) * Real.exp (-X ^ 2 / 2) ≤ gY * (1 / 1000) := by
    calc (1 / 1000000 : ℝ) * Real.exp (-X ^ 2 / 2)
        = Real.exp (-X ^ 2 / 2) * (1 / 1000000) := by ring
      _ ≤ Real.exp (-X ^ 2 / 2) * ((Real.exp (-3) / 15) * (1 / 1000)) :=
          mul_le_mul_of_nonneg_left hcoef1 (Real.exp_pos _).le
      _ = (Real.exp (-X ^ 2 / 2) * (Real.exp (-3) / 15)) * (1 / 1000) := by ring
      _ ≤ gY * (1 / 1000) := mul_le_mul_of_nonneg_right hgY_lower (by norm_num)
  have hReLower : (1 / 1000000 : ℝ) * Real.exp (-X ^ 2 / 2) ≤
      Complex.re (e * (∫ x in X..b, F x)) :=
    hlow_base.trans (hnet.trans hReTotalLower)
  have he_norm : ‖e‖ = 1 := by
    rw [hedef]
    exact Complex.norm_exp_ofReal_mul_I _
  have hRe_le_norm : Complex.re (e * (∫ x in X..b, F x)) ≤
      ‖∫ x in X..b, F x‖ := by
    have h1 := Complex.re_le_norm (e * (∫ x in X..b, F x))
    have h2 : ‖e * (∫ x in X..b, F x)‖ = ‖∫ x in X..b, F x‖ := by
      rw [norm_mul, he_norm, one_mul]
    linarith
  have hconvert : (∫ x : ℝ in Set.Ioc X b,
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20)
        ((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) x) =
      ∫ x in X..b, F x := by
    rw [← intervalIntegral.integral_of_le hXb]
  have hXsqhalf : (1953.125 : ℝ) * π ^ 2 = X ^ 2 / 2 := by
    rw [hXdef]
    norm_num
    ring
  calc (1 / 1000000 : ℝ) * Real.exp (-(1953.125 * π ^ 2))
      = (1 / 1000000 : ℝ) * Real.exp (-X ^ 2 / 2) := by
          rw [hXsqhalf]
          congr 2
          ring
    _ ≤ Complex.re (e * (∫ x in X..b, F x)) := hReLower
    _ ≤ ‖∫ x in X..b, F x‖ := hRe_le_norm
    _ = ‖∫ x : ℝ in Set.Ioc X b, F x‖ := by
        rw [intervalIntegral.integral_of_le hXb]

theorem not_leaf_cut_segment_bound : ¬ (type_of% @leaf_cut_segment_bound) := by
  intro h
  set s : ℂ := (1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 := by
    rw [hsdef, Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    norm_num
  have hsim : s.im = 2500 * π ^ 2 := by
    rw [hsdef, Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero]
    have hhalf : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hhalf, zero_add]
    ring
  have hτpos : (0 : ℝ) < 2500 * π ^ 2 := by positivity
  have hspos : 0 < s.im := by rw [hsim]; exact hτpos
  have hσ0 : 0 < s.re := by rw [hsre]; norm_num
  have hσ1 : s.re ≤ 1 := by rw [hsre]; norm_num
  have hsimabs : |s.im| = 2500 * π ^ 2 := by rw [hsim, abs_of_pos hτpos]
  have ht : (100 : ℝ) ≤ |s.im| := by
    rw [hsimabs]
    nlinarith [LeanLab.HelfgottMajor.BookE.pi_lo]
  have hsign : (-1 / 20 : ℝ) * s.im < 0 := by
    rw [hsim]
    nlinarith [hτpos]
  have hr : (0 : ℝ) < 1 := by norm_num
  have hrs : (1 : ℝ) ≤ Real.sqrt |s.im| := by
    rw [hsimabs]
    have hsq : Real.sqrt (2500 * π ^ 2) = 50 * π := by
      rw [show 2500 * π ^ 2 = (50 * π) ^ 2 by ring, sqrt_sq (by positivity)]
    rw [hsq]
    nlinarith [LeanLab.HelfgottMajor.BookE.pi_lo]
  have hexp : 0.4798 * |s.im| + 2 * π * |(-1 / 20 : ℝ)| * 1 / Real.sqrt 2 ≤
      π / 4 * |s.im| := by
    rw [hsimabs]
    have habs : |(-1 / 20 : ℝ)| = 1 / 20 := by
      rw [abs_of_neg (by norm_num)]
      norm_num
    rw [habs]
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hrec : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hs2
    have hterm : 2 * π * (1 / 20) * 1 / Real.sqrt 2 ≤ π / 10 := by
      calc 2 * π * (1 / 20) * 1 / Real.sqrt 2
          = (π / 10) * (1 / Real.sqrt 2) := by field_simp; ring
        _ ≤ (π / 10) * 1 := mul_le_mul_of_nonneg_left hrec (by positivity)
        _ = π / 10 := by ring
    have hpi2 : (9 : ℝ) < π ^ 2 := by
      nlinarith [LeanLab.HelfgottMajor.BookE.pi_lo, Real.pi_pos]
    nlinarith [hterm, hpi2, Real.pi_pos]
  have hrho : |s.im| / (π * (-1 / 20 : ℝ)) ^ 2 = 1000000 := by
    rw [hsimabs]
    have hden : (π * (-1 / 20 : ℝ)) ^ 2 = π ^ 2 / 400 := by ring
    rw [hden]
    have hp : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  have hle := h (-1 / 20) s 1 hσ0 hσ1 ht hsign hspos hr hrs hexp
  have hle' : ‖∫ x : ℝ in Set.Ioc (125 / 2 * π)
        (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint (-1 / 20) (2500 * π ^ 2)),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1 / 20)
          ((1 / 2 : ℂ) + ((2500 * π ^ 2 : ℝ) : ℂ) * Complex.I) x‖ ≤
      1 / 8 * (mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2))) := by
    have h1 := hle
    rw [hsre, hrho, hsimabs, hsim, cut_endpoint_min_q9m3, hsdef] at h1
    exact h1
  have hmargin : (1953.125 : ℝ) * π ^ 2 + 20 ≤
      LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2) := by
    have hE := E_ge_783_q9m3
    have hpi2 : (9 : ℝ) < π ^ 2 := by
      nlinarith [LeanLab.HelfgottMajor.BookE.pi_lo, Real.pi_pos]
    have hτpos : 0 ≤ (2500 * π ^ 2 : ℝ) := by positivity
    have hEmul := mul_le_mul_of_nonneg_right hE hτpos
    nlinarith [hEmul, hpi2]
  have hexp_le : Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2)) ≤
      Real.exp (-(1953.125 * π ^ 2)) * Real.exp (-20) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hmargin]
  have hupper : 1 / 8 * (mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2))) ≤
      Real.exp (-(1953.125 * π ^ 2)) * Real.exp (-20) := by
    have hM : 1 / 8 * mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20) ≤ 1 := by
      linarith [mainCoeff_le_8_q9m3]
    have hpos : 0 < Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 *
        (2500 * π ^ 2)) := Real.exp_pos _
    calc 1 / 8 * (mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20) *
          Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2)))
        = (1 / 8 * mainCoefficient (1 / 2) (2500 * π ^ 2) (-1 / 20)) *
          Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2)) := by ring
      _ ≤ 1 * Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2)) :=
          mul_le_mul_of_nonneg_right hM hpos.le
      _ = Real.exp (-LeanLab.HelfgottMajor.BookE.E 1000000 * (2500 * π ^ 2)) := by ring
      _ ≤ Real.exp (-(1953.125 * π ^ 2)) * Real.exp (-20) := hexp_le
  have hlo := cut_integral_ge_q9m3
  have hlo' : (1 / 1000000 : ℝ) * Real.exp (-(1953.125 * π ^ 2)) ≤
      Real.exp (-(1953.125 * π ^ 2)) * Real.exp (-20) :=
    hlo.trans (hle'.trans hupper)
  have hepos : 0 < Real.exp (-(1953.125 * π ^ 2)) := Real.exp_pos _
  have he20 : Real.exp (-20 : ℝ) < 1 / 1000000 := by
    have h3 : (1000000 : ℝ) < Real.exp 20 := by
      rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := Real.exp_one_gt_two
      have h0 := Real.exp_pos 1
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1.le 20
      norm_num at hpow ⊢
      linarith
    rw [Real.exp_neg, ← one_div]
    rw [div_lt_iff₀ (Real.exp_pos 20)]
    norm_num
    linarith [h3]
  have hlt : Real.exp (-(1953.125 * π ^ 2)) * Real.exp (-20) <
      (1 / 1000000 : ℝ) * Real.exp (-(1953.125 * π ^ 2)) := by
    have := mul_lt_mul_of_pos_left he20 hepos
    rwa [mul_comm (Real.exp (-(1953.125 * π ^ 2))) (1 / 1000000)] at this
  linarith [hlo', hlt]

end LeanLab.HelfgottMajor.Decomp511a
