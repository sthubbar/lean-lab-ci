import LeanLab.HelfgottMajor.SPLIT_leaf_saddle_bound

namespace LeanLab.HelfgottMajor.Decomp511a
open Real MeasureTheory Set Filter
open LeanLab.HelfgottMajor.Decomp639Contour
open scoped Topology

private theorem pi_lo_m7x4v : (3.14159265358979323846 : ℝ) < π :=
  LeanLab.HelfgottMajor.BookE.pi_lo

private theorem pi_hi_m7x4v : π < (3.14159265358979323847 : ℝ) :=
  LeanLab.HelfgottMajor.BookE.pi_hi

private theorem sqrt2_bounds_m7x4v : (1.4142 : ℝ) < √2 ∧ √2 < 1.4143 := by
  have h2 : (√2) ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := sqrt_nonneg 2
  constructor <;> nlinarith [h2, h0]

private theorem sqrt11_bounds_m7x4v : (3.3166 : ℝ) < √11 ∧ √11 < 3.3167 := by
  have h11 : (√11) ^ 2 = (11 : ℝ) := sq_sqrt (by norm_num)
  have h0 : 0 ≤ √11 := sqrt_nonneg 11
  constructor <;> nlinarith [h11, h0]

private theorem log_one_sub_le_m7x4v (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have hden : 0 < 1 - u := by linarith
  have hx0 : 0 ≤ u / (1 - u) := div_nonneg h0 hden.le
  have hle := Real.le_log_one_add_of_nonneg hx0
  have h_arg : 1 + u / (1 - u) = (1 - u)⁻¹ := by
    field_simp
    ring_nf
  have h_log : Real.log (1 + u / (1 - u)) = - Real.log (1 - u) := by
    rw [h_arg, Real.log_inv]
  rw [h_log] at hle
  have h2u : 2 - u ≠ 0 := by linarith
  have hfrac : 2 * (u / (1 - u)) / (u / (1 - u) + 2) = 2 * u / (2 - u) := by
    field_simp [h2u]
    ring
  rw [hfrac] at hle
  have hquad : u + u ^ 2 / 2 ≤ 2 * u / (2 - u) := by
    rw [le_div_iff₀ (by linarith)]
    have hcube : 0 ≤ u ^ 3 := pow_nonneg h0 3
    nlinarith [hcube]
  linarith

private theorem E44_gt_m7x4v : (0.594 : ℝ) < LeanLab.HelfgottMajor.BookE.E 44 := by
  have hE := LeanLab.HelfgottMajor.BookE.E_lower
    (r := (44 : ℝ)) (rL := 44) (rU := 44)
    (sL := 44.01) (sU := 44.02) (XL := 4.637) (uU := 4.745)
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hat : Real.arctan 4.637 = π / 2 - Real.arctan ((4.637 : ℝ)⁻¹) := by
    have h := Real.arctan_inv_of_pos (x := (4.637 : ℝ)) (by norm_num)
    linarith
  have hpoly := LeanLab.HelfgottMajor.BookE.arctan_le_poly17
    (w := ((4.637 : ℝ)⁻¹)) (by positivity)
  have hp17val : LeanLab.HelfgottMajor.BookE.P17 ((4.637 : ℝ)⁻¹) ≤ 0.21241 := by
    unfold LeanLab.HelfgottMajor.BookE.P17
    norm_num
  have hpil := pi_lo_m7x4v
  have hlow : (0.594 : ℝ) < Real.arctan 4.637 / 2 - (4.745 - 1) / 44 := by
    rw [hat]
    nlinarith [hpoly, hp17val, hpil]
  exact lt_of_lt_of_le hlow hE


private theorem A_bounds_m7x4v (t : ℝ) (ht0 : (4/5:ℝ) ≤ t) (ht1 : t ≤ 41/50) :
    (8 : ℝ) ≤ (1 + 3*t^2)/(t*(1-t^2)) ∧
      (1 + 3*t^2)/(t*(1-t^2)) ≤ 11.25 := by
  have htpos : 0 < t := by linarith
  have hden : 0 < t * (1 - t^2) := by
    apply mul_pos htpos
    have hsq : t^2 ≤ (41/50:ℝ)^2 := pow_le_pow_left₀ htpos.le ht1 2
    nlinarith
  constructor
  · rw [le_div_iff₀ hden]
    have hbracket : (0:ℝ) ≤ 8*(t^2 + t*(4/5)+(4/5)^2) + 3*(t+4/5) - 8 := by
      nlinarith [sq_nonneg t, ht0]
    have hprod : (0:ℝ) ≤ (t - 4/5) * (8*(t^2 + t*(4/5)+(4/5)^2) + 3*(t+4/5) - 8) :=
      mul_nonneg (by linarith) hbracket
    have hid : (1 + 3*t^2) - 8*(t*(1-t^2)) =
        (1 + 3*(4/5)^2 - 8*(4/5)*(1-(4/5)^2)) +
          (t - 4/5) * (8*(t^2 + t*(4/5)+(4/5)^2) + 3*(t+4/5) - 8) := by ring
    nlinarith [hid, hprod]
  · rw [div_le_iff₀ hden]
    have hbracket : (0:ℝ) ≤ 11.25*(t^2 + t*(41/50)+(41/50)^2) + 3*(t+41/50) - 11.25 := by
      nlinarith [sq_nonneg t, ht0, ht1]
    have hprod : (0:ℝ) ≤ (41/50 - t) * (11.25*(t^2 + t*(41/50)+(41/50)^2) + 3*(t+41/50) - 11.25) :=
      mul_nonneg (by linarith) hbracket
    have hbase : (0:ℝ) < 11.25*((41/50:ℝ)*(1-(41/50:ℝ)^2)) - (1 + 3*(41/50:ℝ)^2) := by norm_num
    have hid : 11.25*(t*(1-t^2)) - (1 + 3*t^2) =
        (11.25*((41/50:ℝ)*(1-(41/50:ℝ)^2)) - (1 + 3*(41/50:ℝ)^2)) +
          (41/50 - t)*(11.25*(t^2 + t*(41/50)+(41/50)^2) + 3*(t+41/50) - 11.25) := by ring
    nlinarith [hprod, hbase, hid]

private theorem upsilon_bounds44_m7x4v (t : ℝ) (ht0 : (4/5:ℝ) ≤ t) (ht1 : t ≤ 41/50)
    (hRt : LeanLab.HelfgottMajor.BookL1523.Rt t = 44) :
    (0.88 : ℝ) ≤ upsilon 44 ∧ upsilon 44 < 0.916 := by
  have htpos : 0 < t := by linarith
  have htone : t < 1 := by linarith
  have hρ : 0 < LeanLab.HelfgottMajor.BookL1523.Rt t := by rw [hRt]; norm_num
  have hw0 : 0 < upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) := upsilon_pos _ hρ
  have hw1 : upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) < 1 := upsilon_lt_one _ hρ
  have hquad := upsilon_quadratic (LeanLab.HelfgottMajor.BookL1523.Rt t) hρ
  obtain ⟨hc0, hc1, hA⟩ := LeanLab.HelfgottMajor.Decomp639Contour.coefficients_Rt t htpos htone
  have hAb := A_bounds_m7x4v t ht0 ht1
  set A : ℝ := (1 + 3*t^2)/(t*(1-t^2)) with hAdef
  have hAeq : 2 * LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) *
      (LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) +
        sqrt (1 + LeanLab.HelfgottMajor.BookL1523.Rt t ^ 2)) /
          LeanLab.HelfgottMajor.BookL1523.Rt t = A := hA
  have hA8 : (8:ℝ) ≤ 2 * LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) *
      (LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) +
        sqrt (1 + LeanLab.HelfgottMajor.BookL1523.Rt t ^ 2)) /
          LeanLab.HelfgottMajor.BookL1523.Rt t := by rw [hAeq]; exact hAb.1
  have hA11 : 2 * LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) *
      (LeanLab.HelfgottMajor.BookE.ups (LeanLab.HelfgottMajor.BookL1523.Rt t) +
        sqrt (1 + LeanLab.HelfgottMajor.BookL1523.Rt t ^ 2)) /
          LeanLab.HelfgottMajor.BookL1523.Rt t ≤ 11.25 := by rw [hAeq]; exact hAb.2
  have hquadA : A * (1 - (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t))^2) =
      2 * upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) := by
    rw [← hAeq]; exact hquad
  have hwR : (0.88:ℝ) ≤ upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) ∧
      upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) < 0.916 := by
    constructor
    · by_contra hb
      push Not at hb
      have hwle : upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) ≤ 0.88 := le_of_lt hb
      have hsq : (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t))^2 ≤ 0.88^2 := by
        have hp : 0 ≤ (0.88 - upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t)) *
            (0.88 + upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [hp]
      have hone : 0 < 1 - (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t))^2 := by nlinarith [hw0, hw1]
      have hge := mul_le_mul_of_nonneg_right hA8 hone.le
      nlinarith [hquad, hge, hsq, hw0, hwle]
    · by_contra hb
      push Not at hb
      have hwge : 0.916 ≤ upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) := hb
      have hsq : 0.916^2 ≤ (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t))^2 := by
        have hp : 0 ≤ (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) - 0.916) *
            (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t) + 0.916) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [hp]
      have hone : 0 < 1 - (upsilon (LeanLab.HelfgottMajor.BookL1523.Rt t))^2 := by
        nlinarith [hw0, hw1, hwge]
      have hle := mul_le_mul_of_nonneg_right hA11 hone.le
      nlinarith [hquad, hle, hsq, hw0, hwge]
  simpa [hRt] using hwR

private theorem initialRadius_le_m7x4v :
    LeanLab.HelfgottMajor.Decomp639Contour.initialRadius (-1/2) (11*π^2) ≤ 9.75 := by
  have hrho : LeanLab.HelfgottMajor.Decomp639Contour.rho (-1/2) (11*π^2) = 44 := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.rho
    rw [show |11*π^2| = 11*π^2 by rw [abs_of_pos (by positivity)]]
    have hden : (π * (-1/2:ℝ))^2 = π^2/4 := by ring
    rw [hden]
    field_simp
    ring
  have hρpos : (0:ℝ) < 44 := by norm_num
  obtain ⟨t, ht, hRt⟩ := LeanLab.HelfgottMajor.BookL1523.Rt_surj (r := 44) hρpos
  have ht0 : (0:ℝ) < t := ht.1
  have ht1 : t < 1 := ht.2
  have htlo : (4/5:ℝ) ≤ t := by
    by_contra h
    push Not at h
    have hmem1 : t ∈ Set.Ico (0:ℝ) 1 := ⟨ht0.le, ht1⟩
    have hmem2 : (4/5:ℝ) ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num
    have hlt := LeanLab.HelfgottMajor.BookL1523.Rt_strictMono hmem1 hmem2 h
    rw [hRt] at hlt
    unfold LeanLab.HelfgottMajor.BookL1523.Rt at hlt
    norm_num at hlt
  have hthi : t ≤ 41/50 := by
    by_contra h
    push Not at h
    have hmem1 : (41/50:ℝ) ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num
    have hmem2 : t ∈ Set.Ico (0:ℝ) 1 := ⟨ht0.le, ht1⟩
    have hlt := LeanLab.HelfgottMajor.BookL1523.Rt_strictMono hmem1 hmem2 h
    rw [hRt] at hlt
    unfold LeanLab.HelfgottMajor.BookL1523.Rt at hlt
    norm_num at hlt
  obtain ⟨hc0, hc1, hA⟩ := LeanLab.HelfgottMajor.Decomp639Contour.coefficients_Rt t ht0 ht1
  have hwb := upsilon_bounds44_m7x4v t htlo hthi hRt
  have hw0 : (0.88:ℝ) ≤ upsilon 44 := hwb.1
  have hw1 : upsilon 44 < 0.916 := hwb.2
  rw [hRt] at hc0 hc1
  have hsqrtlo : (1.28:ℝ) ≤ sqrt (1 + t^2) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (16/25:ℝ) ≤ t^2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) htlo 2
      norm_num at this ⊢
      linarith
    nlinarith
  have hinvsqrt2 : (0.7071:ℝ) ≤ 1 / sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq2 : (sqrt 2)^2 = 2 := sq_sqrt (by norm_num)
    have hpos : 0 ≤ sqrt 2 := sqrt_nonneg 2
    nlinarith [hsq2, hpos]
  have hDle : (upsilon 44 + t)/sqrt (1 + t^2) - 1 / sqrt 2 ≤ 0.65 := by
    have hnumpos : 0 < upsilon 44 + t := by linarith
    have hnumle : upsilon 44 + t ≤ 0.916 + 0.82 := by linarith
    have h1 : (upsilon 44 + t)/sqrt (1 + t^2) ≤ (upsilon 44 + t)/1.28 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
      nlinarith [hnumpos, hsqrtlo]
    have h2 : (upsilon 44 + t)/1.28 ≤ (0.916 + 0.82)/1.28 := by
      exact div_le_div_of_nonneg_right hnumle (by norm_num)
    have hval : ((0.916:ℝ) + 0.82)/1.28 - 0.7071 ≤ 0.65 := by norm_num
    linarith
  have hc1pos : 0 < c1 44 := c1_pos 44 (by norm_num)
  have hc1ge : (0.21:ℝ) ≤ c1 44 := by
    rw [hc1]
    have hdenpos : 0 < t*(1+t^2) := by positivity
    rw [le_div_iff₀ hdenpos]
    have hnumge : 0.88*(1 - (41/50:ℝ)^2) ≤ upsilon 44 * (1 - t^2) := by
      have hsq : t^2 ≤ (41/50:ℝ)^2 := pow_le_pow_left₀ ht0.le hthi 2
      have hB : 1 - (41/50:ℝ)^2 ≤ 1 - t^2 := by linarith
      exact mul_le_mul hw0 hB (by norm_num) (by linarith [hw0])
    have hdenle : t*(1+t^2) ≤ (41/50)*(1 + (41/50:ℝ)^2) := by
      have hsq : t^2 ≤ (41/50:ℝ)^2 := pow_le_pow_left₀ ht0.le hthi 2
      have hstep1 : t*(1+t^2) ≤ (41/50)*(1+t^2) :=
        mul_le_mul_of_nonneg_right hthi (by positivity)
      have hstep2 : (41/50)*(1+t^2) ≤ (41/50)*(1 + (41/50:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      linarith
    have hbase : (0.21:ℝ)*((41/50)*(1 + (41/50:ℝ)^2)) ≤ 0.88*(1 - (41/50:ℝ)^2) := by norm_num
    have h21 : (0.21:ℝ)*(t*(1+t^2)) ≤ upsilon 44*(1-t^2) := by
      have hm := mul_le_mul_of_nonneg_left hdenle (by norm_num : (0:ℝ) ≤ 0.21)
      linarith
    exact h21
  have hell : LeanLab.HelfgottMajor.Decomp639Contour.ell (-1/2) = π := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.ell
    rw [abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
    ring
  have hbase_form : LeanLab.HelfgottMajor.Decomp639Contour.initialRadius (-1/2) (11*π^2) =
      π * ((c0 44 - 1/sqrt 2)/c1 44) := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.initialRadius
    rw [hrho, hell]
    field_simp
  have hquot : (c0 44 - 1/sqrt 2)/c1 44 ≤ 0.65 * 4.77 := by
    have hDsgn : 0 ≤ c0 44 - 1/sqrt 2 ∨ c0 44 - 1/sqrt 2 < 0 := by
      rcases le_or_gt (0:ℝ) (c0 44 - 1/sqrt 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hDsgn with hpos | hneg
    · have hD : c0 44 - 1/sqrt 2 ≤ 0.65 := by rw [hc0]; exact hDle
      have hinv : 1/c1 44 ≤ 1/0.21 :=
        one_div_le_one_div_of_le (by norm_num) hc1ge
      have hid : (c0 44 - 1/sqrt 2)/c1 44 = (c0 44 - 1/sqrt 2)*(1/c1 44) := by ring
      rw [hid]
      have hm1 : (c0 44 - 1/sqrt 2)*(1/c1 44) ≤ 0.65*(1/c1 44) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      have hm2 : 0.65*(1/c1 44) ≤ 0.65*(1/0.21) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      have hfinal : (0.65:ℝ)*(1/(0.21:ℝ)) ≤ (0.65:ℝ)*4.77 := by norm_num
      linarith
    · have hquotneg : (c0 44 - 1/sqrt 2)/c1 44 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg.le hc1pos.le
      nlinarith
  rw [hbase_form]
  have hpi := pi_hi_m7x4v
  have hpos_eq : π * ((c0 44 - 1/sqrt 2)/c1 44) ≤ π * (0.65 * 4.77) :=
    mul_le_mul_of_nonneg_left hquot (le_of_lt Real.pi_pos)
  have hnum : π * (0.65 * 4.77) ≤ 9.75 := by nlinarith [hpi]
  linarith

private theorem tau_bounds_m7x4v : (108.5656:ℝ) < 11 * π^2 ∧ 11 * π^2 < 108.566 := by
  have hL := LeanLab.HelfgottMajor.BookE.pi_sq_lo
  have hH := LeanLab.HelfgottMajor.BookE.pi_sq_hi
  constructor <;> nlinarith

private theorem r_bounds_m7x4v : (10.4194:ℝ) < π * √11 ∧ π * √11 < 10.4198 := by
  have hpiL := pi_lo_m7x4v
  have hpiH := pi_hi_m7x4v
  have hs := sqrt11_bounds_m7x4v
  have hppi : 0 ≤ π := le_of_lt Real.pi_pos
  have hpHpos : (0:ℝ) ≤ 3.14159265358979323847 := by norm_num
  constructor
  · have h0 : (10.4194:ℝ) < 3.14159265358979323846 * 3.3166 := by norm_num
    calc (10.4194:ℝ) < 3.14159265358979323846 * 3.3166 := h0
      _ ≤ π * √11 := by
        exact mul_le_mul hpiL.le hs.1.le (by norm_num) hppi
  · have h0 : (3.14159265358979323847:ℝ) * 3.3167 < 10.4198 := by norm_num
    calc π * √11 ≤ 3.14159265358979323847 * 3.3167 := by
          exact mul_le_mul hpiH.le hs.2.le (Real.sqrt_nonneg 11) hpHpos
      _ < 10.4198 := h0

private theorem gamma_bounds_m7x4v : (2.2213:ℝ) < π / √2 ∧ π / √2 < 2.2216 := by
  have hpiL := pi_lo_m7x4v
  have hpiH := pi_hi_m7x4v
  have hs := sqrt2_bounds_m7x4v
  have hpos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [hs.1, hs.2, hpiL]
  · rw [div_lt_iff₀ hpos]
    nlinarith [hs.1, hs.2, hpiH]

private theorem exp_pi_div_four_m7x4v :
    Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) := by
  have h := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_eq_exp (τ := 1)
  have h1 : (0:ℝ) ≤ 1 := by norm_num
  simp [h1] at h
  have hray : LeanLab.HelfgottMajor.Decomp639Contour.rayDirection 1 =
      ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.rayDirection
    norm_num
  rw [← hray, h]
  congr 1
  norm_num

private theorem rotated_form_m7x4v (t : ℝ) (ht : 0 < t) :
    LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4)
      (1 + ((11 * π^2 : ℝ):ℂ) * Complex.I) t =
    (((Real.exp ((π/√2) * t) : ℝ)) : ℂ) *
      Complex.exp (((((11*π^2) * Real.log t - t^2/2 - (π/√2)*t : ℝ)):ℂ) *
        Complex.I) := by
  set τ : ℝ := 11*π^2 with hτdef
  set γ : ℝ := π/√2 with hγdef
  have hpow : (t : ℂ) ^ ((1 + (τ : ℂ) * Complex.I) - 1) =
      Complex.exp (((τ * Real.log t : ℝ) : ℂ) * Complex.I) := by
    have hs1 : (1 + (τ : ℂ) * Complex.I) - 1 = (τ : ℂ) * Complex.I := by ring
    rw [hs1, Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne')]
    have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) :=
      (Complex.ofReal_log ht.le).symm
    rw [hlog]
    congr 1
    push_cast
    ring
  have hexp1 : Complex.exp (((2 * (π / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have harg : ((2 * (π / 4) : ℝ) : ℂ) * Complex.I = (π / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hexp2 := exp_pi_div_four_m7x4v
  have hsq2 : (Real.sqrt 2)^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have hEsimp :
      ((-t^2 / 2 : ℝ) : ℂ) * Complex.I +
        ((2 * π * (-1/2) * t : ℝ) : ℂ) * Complex.I *
          ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) =
      ((γ * t : ℝ) : ℂ) + (((-t^2/2 - γ*t : ℝ)) : ℂ) * Complex.I := by
    rw [hγdef]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.I_re, Complex.I_im]
      field_simp
      nlinarith [hsq2]
    · simp [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.I_re, Complex.I_im]
      field_simp
      nlinarith [hsq2]
  unfold LeanLab.HelfgottMajor.Decomp511b.rotatedKernel
  rw [hpow, hexp1, hexp2, hEsimp, ← Complex.exp_add]
  have harg : ((τ * Real.log t : ℝ) : ℂ) * Complex.I +
      (((γ * t : ℝ) : ℂ) + (((-t^2/2 - γ*t : ℝ)) : ℂ) * Complex.I) =
      ((γ * t : ℝ) : ℂ) +
        (((τ * Real.log t - t^2/2 - γ*t : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]

private theorem w_power_norm_m7x4v :
    ‖((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^
      (1 + ((11 * π^2 : ℝ):ℂ) * Complex.I)‖ =
      Real.exp (-(π/4) * (11*π^2)) := by
  set τ : ℝ := 11*π^2 with hτdef
  set w : ℂ := ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) with hwdef
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hwray : w = LeanLab.HelfgottMajor.Decomp639Contour.rayDirection τ := by
    rw [hwdef]
    unfold LeanLab.HelfgottMajor.Decomp639Contour.rayDirection
    simp [hτpos.le]
  have hwnorm : ‖w‖ = 1 := by rw [hwray]; exact LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_norm τ
  have hwne : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hwnorm; norm_num at hwnorm
  have hwlog : Complex.log w = ((π/4:ℝ):ℂ) * Complex.I := by
    have hexp := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_eq_exp (τ := τ)
    simp [hτpos.le] at hexp
    rw [← hwray] at hexp
    rw [hexp]
    rw [show ((π : ℂ) / 4) * Complex.I = ((π/4:ℝ):ℂ) * Complex.I by push_cast; ring]
    apply Complex.log_exp
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos]
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hwne, hwlog, Complex.norm_exp]
  have hre : ((((π/4:ℝ):ℂ) * Complex.I) * (1 + (τ:ℂ) * Complex.I)).re = -(π/4) * τ := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [hre]

private theorem ray_kernel_identity_m7x4v (t : ℝ) (ht : 0 < t) :
    (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^
        (1 + ((11*π^2:ℝ):ℂ) * Complex.I)) *
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4)
        (1 + ((11*π^2:ℝ):ℂ) * Complex.I) t
    = LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1/2)
        (1 + ((11*π^2:ℝ):ℂ) * Complex.I)
        (t * ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) *
      ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) := by
  set τ : ℝ := 11*π^2 with hτdef
  set w : ℂ := ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) with hwdef
  set s : ℂ := 1 + ((τ:ℝ):ℂ) * Complex.I with hsdef
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hwray : w = LeanLab.HelfgottMajor.Decomp639Contour.rayDirection τ := by
    rw [hwdef]; unfold LeanLab.HelfgottMajor.Decomp639Contour.rayDirection; simp [hτpos.le]
  have hwnorm : ‖w‖ = 1 := by
    rw [hwray]; exact LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_norm τ
  have hwne : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hwnorm; norm_num at hwnorm
  have htne : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have htwne : (t:ℂ)*w ≠ 0 := mul_ne_zero htne hwne
  have hwlog : Complex.log w = ((π/4:ℝ):ℂ) * Complex.I := by
    have hexp := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_eq_exp (τ := τ)
    simp [hτpos.le] at hexp
    rw [← hwray] at hexp
    rw [hexp]
    rw [show ((π : ℂ)/4) * Complex.I = ((π/4:ℝ):ℂ)*Complex.I by push_cast; ring]
    apply Complex.log_exp
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos]
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos]
  have hlogt : Complex.log (t:ℂ) = ((Real.log t:ℝ):ℂ) := (Complex.ofReal_log ht.le).symm
  have hp : w ^ s * (t:ℂ) ^ (s - 1) = ((t:ℂ) * w) ^ (s - 1) * w := by
    have hs1 : s - 1 = ((τ:ℝ):ℂ) * Complex.I := by rw [hsdef]; ring
    have h1 : w ^ s = Complex.exp (Complex.log w * s) :=
      Complex.cpow_def_of_ne_zero hwne s
    have h2 : (t:ℂ) ^ (((τ:ℝ):ℂ) * Complex.I) =
        Complex.exp (Complex.log (t:ℂ) * (((τ:ℝ):ℂ) * Complex.I)) :=
      Complex.cpow_def_of_ne_zero htne _
    have h3 : ((t:ℂ) * w) ^ (((τ:ℝ):ℂ) * Complex.I) =
        Complex.exp (Complex.log ((t:ℂ) * w) * (((τ:ℝ):ℂ) * Complex.I)) :=
      Complex.cpow_def_of_ne_zero htwne _
    rw [hs1]
    calc w ^ s * (t:ℂ) ^ (((τ:ℝ):ℂ) * Complex.I)
        = Complex.exp (Complex.log w * s) *
            Complex.exp (Complex.log (t:ℂ) * (((τ:ℝ):ℂ) * Complex.I)) := by rw [h1, h2]
      _ = Complex.exp (Complex.log w * s +
            Complex.log (t:ℂ) * (((τ:ℝ):ℂ) * Complex.I)) := (Complex.exp_add _ _).symm
      _ = Complex.exp ((Complex.log (t:ℂ) + Complex.log w) * (((τ:ℝ):ℂ) * Complex.I) +
            Complex.log w) := by
          congr 1
          rw [hsdef]
          ring
      _ = Complex.exp ((Complex.log (t:ℂ) + Complex.log w) * (((τ:ℝ):ℂ) * Complex.I)) *
            Complex.exp (Complex.log w) := by
          rw [Complex.exp_add]
      _ = Complex.exp (Complex.log ((t:ℂ) * w) * (((τ:ℝ):ℂ) * Complex.I)) * w := by
          rw [Complex.log_ofReal_mul ht hwne, hlogt]
          rw [show Complex.exp (Complex.log w) = w from Complex.exp_log hwne]
      _ = ((t:ℂ) * w) ^ (((τ:ℝ):ℂ) * Complex.I) * w := by rw [h3]
  have hw2 : w ^ 2 = Complex.I := by
    have hexp := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection_eq_exp (τ := τ)
    simp [hτpos.le] at hexp
    rw [← hwray] at hexp
    rw [hexp, ← Complex.exp_nat_mul]
    have harg : ((2:ℕ):ℂ) * (((π:ℂ)/4) * Complex.I) = (π:ℂ)/2 * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hexp1 : Complex.exp (((2 * (π / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have harg : ((2 * (π / 4) : ℝ) : ℂ) * Complex.I = (π : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hargE :
      ((-t ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (((2 * (π / 4) : ℝ) : ℂ) * Complex.I) +
        ((2 * π * (-1/2) * t : ℝ) : ℂ) * Complex.I *
          Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)
      = -((t:ℂ)*w)^2/2 + 2 * (π:ℂ) * Complex.I * ((-1/2:ℝ):ℂ) * ((t:ℂ)*w) := by
    rw [hexp1, exp_pi_div_four_m7x4v]
    have hsqw : ((t:ℂ)*w)^2 = (t:ℂ)^2 * Complex.I := by
      calc ((t:ℂ)*w)^2 = (t:ℂ)^2 * w^2 := by ring
        _ = (t:ℂ)^2 * Complex.I := by rw [hw2]
    rw [hsqw, hwdef]
    push_cast
    ring_nf
  unfold LeanLab.HelfgottMajor.Decomp511b.rotatedKernel
    LeanLab.HelfgottMajor.Decomp639Contour.contourKernel
  rw [hargE]
  set E : ℂ := Complex.exp (-((t:ℂ)*w)^2/2 + 2 * (π:ℂ) * Complex.I * ((-1/2:ℝ):ℂ) * ((t:ℂ)*w)) with hEdef
  change w ^ s * ((t:ℂ) ^ (s - 1) * E) = ((t:ℂ) * w) ^ (s - 1) * E * w
  calc w ^ s * ((t:ℂ) ^ (s - 1) * E)
      = (w ^ s * (t:ℂ) ^ (s - 1)) * E := by ring
    _ = (((t:ℂ) * w) ^ (s - 1) * w) * E := by rw [hp]
    _ = ((t:ℂ) * w) ^ (s - 1) * E * w := by ring

private theorem rotated_phase_re_m7x4v (t φ : ℝ) (ht : 0 < t) :
    (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) *
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4)
        (1 + ((11*π^2:ℝ):ℂ)*Complex.I) t).re =
    Real.exp ((π/√2) * t) *
      Real.cos ((11*π^2)*Real.log t - t^2/2 - (π/√2)*t - φ) := by
  have hrot := rotated_form_m7x4v t ht
  rw [hrot]
  set γ : ℝ := π/√2 with hγdef
  set τ : ℝ := 11*π^2 with hτdef
  set Φ : ℝ := τ*Real.log t - t^2/2 - γ*t with hΦdef
  have hcomb : Complex.exp (((-φ : ℝ):ℂ) * Complex.I) *
      ((((Real.exp (γ*t):ℝ)):ℂ) * Complex.exp (((Φ:ℝ):ℂ)*Complex.I)) =
      (((Real.exp (γ*t):ℝ)):ℂ) * Complex.exp (((Φ - φ : ℝ):ℂ)*Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hcomb]
  rw [show ((((Real.exp (γ*t):ℝ)):ℂ) *
      Complex.exp (((Φ - φ : ℝ):ℂ)*Complex.I)).re =
      Real.exp (γ*t) * (Complex.exp (((Φ - φ : ℝ):ℂ)*Complex.I)).re from
      Complex.re_ofReal_mul _ _]
  rw [Complex.exp_ofReal_mul_I_re]

private theorem phase_hasDeriv_m7x4v (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (11*π^2)*Real.log y - y^2/2 - (π/√2)*y)
      ((11*π^2)/x - x - (π/√2)) x := by
  have hlog : HasDerivAt (fun y : ℝ => (11*π^2)*Real.log y) ((11*π^2)*(1/x)) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul (11*π^2)
  have hsq : HasDerivAt (fun y : ℝ => y^2/2) x x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    convert h using 1
    ring
  have hlin : HasDerivAt (fun y : ℝ => (π/√2)*y) (π/√2) x := by
    simpa using (hasDerivAt_id x).const_mul (π/√2)
  have hsub := (hlog.sub hsq).sub hlin
  convert hsub using 1
  rw [div_eq_mul_inv]
  ring

private theorem phase_deriv_nonpos_m7x4v (x : ℝ) (hx : (9.8:ℝ) ≤ x) :
    (11*π^2)/x - x - (π/√2) ≤ 0 := by
  have hxpos : 0 < x := by linarith
  have hτ := tau_bounds_m7x4v
  have hγ := gamma_bounds_m7x4v
  have hx2 : (9.8:ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by norm_num) hx 2
  have hprod : (9.8:ℝ)*2.2213 ≤ (π/√2)*x := by
    calc (9.8:ℝ)*2.2213 = 2.2213*9.8 := by ring
      _ ≤ (π/√2)*x := mul_le_mul (le_of_lt hγ.1) hx (by norm_num) (le_of_lt (by positivity : (0:ℝ)<π/√2))
  have hle : 11*π^2 ≤ x^2 + (π/√2)*x := by nlinarith [hτ.2, hx2, hprod]
  have hdiv : (11*π^2)/x ≤ x + π/√2 := by
    rw [div_le_iff₀ hxpos]
    nlinarith
  linarith

private theorem phase_antitoneOn_m7x4v :
    AntitoneOn (fun x : ℝ => (11*π^2)*Real.log x - x^2/2 - (π/√2)*x)
      (Set.Icc (9.8 : ℝ) (π*√11)) := by
  have hr : (9.8:ℝ) < π*√11 := by have := r_bounds_m7x4v; linarith
  have hcont : ContinuousOn (fun x : ℝ => (11*π^2)*Real.log x - x^2/2 - (π/√2)*x)
      (Set.Icc (9.8:ℝ) (π*√11)) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.sub
      · apply ContinuousOn.mul continuousOn_const
        apply Real.continuousOn_log.mono
        intro x hx
        exact ne_of_gt (by linarith [hx.1])
      · fun_prop
    · fun_prop
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
  · intro x hx
    rw [interior_Icc] at hx
    exact (phase_hasDeriv_m7x4v x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(phase_hasDeriv_m7x4v x (by linarith [hx.1])).deriv]
    exact phase_deriv_nonpos_m7x4v x (le_of_lt hx.1)

private theorem integral_exp_gamma_m7x4v (u v : ℝ) (huv : u ≤ v) :
    ∫ x : ℝ in u..v, Real.exp ((π/√2)*x) =
      (Real.exp ((π/√2)*v) - Real.exp ((π/√2)*u)) / (π/√2) := by
  have hγpos : 0 < π/√2 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => Real.exp ((π/√2)*t)/(π/√2))
        (Real.exp ((π/√2)*x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => (π/√2)*t) (π/√2) x := by
      simpa using (hasDerivAt_id x).const_mul (π/√2)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp ((π/√2)*t))
        (Real.exp ((π/√2)*x) * (π/√2)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp ((π/√2)*x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => Real.exp ((π/√2)*t)/(π/√2))
        (Real.exp ((π/√2)*x) * (π/√2) / (π/√2)) x := h2.div_const (π/√2)
    convert h3 using 1
    field_simp [hγpos.ne']
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp ((π/√2)*x)) volume u v :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp ((π/√2)*x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [sub_div]

set_option maxHeartbeats 1000000 in
private theorem residual_ge_m7x4v :
    (1/2 : ℝ) * Real.exp (-0.594 * (11*π^2)) ≤
      ‖LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2)
          (1 + ((11*π^2:ℝ):ℂ)*Complex.I) -
        (((1 + Complex.I)/(Real.sqrt 2 : ℝ):ℂ) ^
          (1 + ((11*π^2:ℝ):ℂ)*Complex.I)) *
          (∫ t : ℝ in Set.Ioc 0 (π*√11),
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4)
              (1 + ((11*π^2:ℝ):ℂ)*Complex.I) t)‖ := by
  set τ : ℝ := 11*π^2 with hτdef
  set γ : ℝ := π/√2 with hγdef
  set r : ℝ := π*√11 with hrdef
  set s : ℂ := 1 + ((τ:ℝ):ℂ)*Complex.I with hsdef
  set w : ℂ := ((1 + Complex.I)/(Real.sqrt 2 : ℝ):ℂ) with hwdef
  set a : ℝ := LeanLab.HelfgottMajor.Decomp639Contour.initialRadius (-1/2) τ with hadef
  set g : ℝ → ℂ := fun x => LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4) s x with hgdef
  have hτ := tau_bounds_m7x4v
  have hτ' : (108.5656:ℝ) < τ ∧ τ < 108.566 := by simpa [hτdef] using hτ
  have hτpos : 0 < τ := by linarith [hτ'.1]
  have hγ := gamma_bounds_m7x4v
  have hγ' : (2.2213:ℝ) < γ ∧ γ < 2.2216 := by simpa [hγdef] using hγ
  have hγpos : 0 < γ := by linarith [hγ'.1]
  have hr := r_bounds_m7x4v
  have hr' : (10.4194:ℝ) < r ∧ r < 10.4198 := by simpa [hrdef] using hr
  have hrpos : 0 < r := by linarith [hr'.1]
  have ht1r : (9.8:ℝ) < r := by linarith [hr'.1]
  have hapos : 0 < a := by
    rw [hadef]
    exact LeanLab.HelfgottMajor.Decomp639Contour.initialRadius_pos (-1/2) τ (by norm_num)
      (by rw [abs_of_pos hτpos]; exact hτpos)
  have hale : a ≤ 9.75 := by rw [hadef]; exact initialRadius_le_m7x4v
  have hale_t1 : a ≤ 9.8 := by linarith
  have ha_lt_t1 : a < 9.8 := by linarith
  have ha_lt_r : a < r := by linarith
  have hnorm_pt : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ Real.exp (γ*x) := by
    intro x hx
    have hform : g x = (((Real.exp (γ*x):ℝ)):ℂ) *
        Complex.exp (((τ*Real.log x - x^2/2 - γ*x : ℝ):ℂ)*Complex.I) := by
      simpa [hgdef, hsdef, hγdef, hτdef] using rotated_form_m7x4v x hx
    rw [hform, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    rw [hgdef]
    unfold LeanLab.HelfgottMajor.Decomp511b.rotatedKernel
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.continuousOn.cpow_const
        (fun x hx => Complex.ofReal_mem_slitPlane.mpr hx)
    · fun_prop
  have hint0r : IntegrableOn g (Set.Ioc 0 r) := by
    refine MeasureTheory.IntegrableOn.of_bound (μ := volume) measure_Ioc_lt_top
      ((hcont.mono (fun x hx => hx.1)).aestronglyMeasurable measurableSet_Ioc)
      (Real.exp (γ*r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    calc ‖g x‖ ≤ Real.exp (γ*x) := hnorm_pt x hx.1
      _ ≤ Real.exp (γ*r) := Real.exp_le_exp.mpr (by nlinarith [hx.2, hγpos])
  have hint0r_int : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hrpos)).mpr hint0r
  have hIoc0a : IntegrableOn g (Set.Ioc 0 a) :=
    hint0r.mono_set (fun x hx => ⟨hx.1, le_trans hx.2 ha_lt_r.le⟩)
  have hIoca : IntegrableOn g (Set.Ioc a r) :=
    hint0r.mono_set (fun x hx => ⟨lt_trans hapos hx.1, hx.2⟩)
  have hint0a : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hapos.le).mpr hIoc0a
  have hintar : IntervalIntegrable g volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt_r.le).mpr hIoca
  have hinit : LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s =
      w ^ s * (∫ x : ℝ in Set.Ioo 0 a, g x) := by
    unfold LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral
    have hsim : s.im = τ := by
      rw [hsdef]
      simp [Complex.mul_im]
    rw [hsim]
    have hray : LeanLab.HelfgottMajor.Decomp639Contour.rayDirection τ = w := by
      rw [hwdef]
      unfold LeanLab.HelfgottMajor.Decomp639Contour.rayDirection
      simp [hτpos.le]
    simp only [hray]
    rw [show LeanLab.HelfgottMajor.Decomp639Contour.initialRadius (-1/2) τ = a from hadef.symm]
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hid := ray_kernel_identity_m7x4v x hx.1
    have hid' : w ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4) s x =
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel (-1/2) s (x * w) * w := by
      simpa [hsdef, hwdef, hτdef] using hid
    rw [hgdef]
    exact hid'.symm
  have hset_to_interval : (∫ x : ℝ in Set.Ioc 0 r, g x) = ∫ x : ℝ in (0:ℝ)..r, g x := by
    rw [← intervalIntegral.integral_of_le hrpos.le]
  have hioo_to_interval : (∫ x : ℝ in Set.Ioo 0 a, g x) = ∫ x : ℝ in (0:ℝ)..a, g x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hapos.le]
  have hsplit0 : (∫ x : ℝ in (0:ℝ)..r, g x) =
      (∫ x : ℝ in (0:ℝ)..a, g x) + ∫ x : ℝ in a..r, g x :=
    (intervalIntegral.integral_add_adjacent_intervals hint0a hintar).symm
  have hdiff : LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s -
      w ^ s * (∫ x : ℝ in Set.Ioc 0 r, g x) =
      -(w ^ s * ∫ x : ℝ in a..r, g x) := by
    rw [hinit, hset_to_interval, hioo_to_interval, hsplit0]
    ring
  have hwnorm' : ‖w ^ s‖ = Real.exp (-(π/4)*τ) := by
    simpa [hwdef, hsdef, hτdef] using w_power_norm_m7x4v
  have hnorm_eq : ‖LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s -
      w ^ s * (∫ x : ℝ in Set.Ioc 0 r, g x)‖ =
      Real.exp (-(π/4)*τ) * ‖∫ x : ℝ in a..r, g x‖ := by
    rw [hdiff, norm_neg, norm_mul, hwnorm']
  -- split at t1 = 9.8
  have hanti := phase_antitoneOn_m7x4v
  set Φ : ℝ → ℝ := fun x => τ*Real.log x - x^2/2 - γ*x with hΦdef
  have hanti' : AntitoneOn Φ (Set.Icc (9.8:ℝ) r) := by
    simpa [hΦdef, hτdef, hγdef, hrdef] using hanti
  have hΦ9 := (hanti' ⟨le_rfl, ht1r.le⟩ ⟨by linarith, le_rfl⟩ (show (9.8:ℝ) ≤ r from ht1r.le))
  -- D <= 0.995
  have hr2 : r^2 = τ := by
    rw [hrdef, hτdef, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    ring
  have hlogaux : Real.log ((9.8:ℝ)/r) ≤ -(1 - 9.8/r) - (1 - 9.8/r)^2/2 := by
    have hu0 : 0 ≤ 1 - 9.8/r := by
      have h1 : 9.8/r ≤ 1 := (div_le_one hrpos).mpr ht1r.le
      linarith
    have hu1 : 1 - 9.8/r < 1 := by
      have : 0 < 9.8/r := div_pos (by norm_num) hrpos
      linarith
    have h := log_one_sub_le_m7x4v (1 - 9.8/r) hu0 hu1
    have heq : 1 - (1 - 9.8/r) = 9.8/r := by ring
    rwa [heq] at h
  have hD_le : Φ 9.8 - Φ r ≤ 0.995 := by
    have hmul := mul_le_mul_of_nonneg_left hlogaux hτpos.le
    have hΦexp : Φ 9.8 - Φ r =
        τ * Real.log (9.8/r) - (9.8^2 - r^2)/2 - γ*(9.8 - r) := by
      dsimp [Φ]
      have hlogdiv : Real.log (9.8/r) = Real.log 9.8 - Real.log r :=
        Real.log_div (by norm_num) hrpos.ne'
      rw [hlogdiv]
      ring
    have hbound_expr : τ * (-(1 - 9.8/r) - (1 - 9.8/r)^2/2) =
        -(r*(r-9.8)) - (r-9.8)^2/2 := by
      rw [← hr2]
      field_simp [hrpos.ne']
    have hlin_eq : -(9.8^2 - r^2)/2 - γ*(9.8 - r) =
        r*(r-9.8) - (r-9.8)^2/2 + γ*(r-9.8) := by ring
    rw [hΦexp]
    rw [hbound_expr] at hmul
    have hstep : τ * Real.log (9.8/r) ≤ -(r*(r-9.8)) - (r-9.8)^2/2 := hmul
    have hval : γ*(r-9.8) - (r-9.8)^2 ≤ 0.995 := by
      have hspos : 0 ≤ r - 9.8 := by linarith [hr'.1]
      have hshi : r - 9.8 ≤ 0.6198 := by linarith [hr'.2]
      have hslo : (0.6194:ℝ) ≤ r-9.8 := by linarith [hr'.1]
      have hsqlo : (0.6194:ℝ)^2 ≤ (r-9.8)^2 := pow_le_pow_left₀ (by norm_num) hslo 2
      have hprod : γ * (r-9.8) ≤ 2.2216 * 0.6198 :=
        mul_le_mul hγ'.2.le hshi hspos (by norm_num)
      have hmid : (2.2216:ℝ) * 0.6198 - 0.6194^2 ≤ 0.995 := by norm_num
      nlinarith [hprod, hsqlo, hshi]
    linarith [hstep, hval, hlin_eq]
  -- antitone and phase bounds on Icc 9.8 r
  have hδ_bounds : ∀ x ∈ Set.Icc (9.8:ℝ) r,
      0 ≤ Φ x - Φ r ∧ Φ x - Φ r ≤ 0.995 := by
    intro x hx
    have hx9 : (9.8:ℝ) ≤ x := hx.1
    have hxr : x ≤ r := hx.2
    have h1 : Φ x ≤ Φ 9.8 := hanti' ⟨le_rfl, ht1r.le⟩ ⟨hx9, hxr⟩ hx9
    have h2 : Φ r ≤ Φ x := hanti' ⟨hx9, hxr⟩ ⟨by linarith, le_rfl⟩ hxr
    constructor
    · linarith
    · linarith [h1, hD_le]
  -- integrate lower on t1..r
  have hint_t1r : IntervalIntegrable g volume (9.8:ℝ) r :=
    hintar.mono_set (by
      rw [Set.uIcc_of_le ht1r.le, Set.uIcc_of_le ha_lt_r.le]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hint_at1 : IntervalIntegrable g volume a (9.8:ℝ) :=
    hintar.mono_set (by
      rw [Set.uIcc_of_le ha_lt_t1.le, Set.uIcc_of_le ha_lt_r.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hcont_t1r : ContinuousOn g (Set.Icc (9.8:ℝ) r) :=
    hcont.mono (fun x hx => by
      change 0 < x
      linarith [hx.1])
  have hcont_at1 : ContinuousOn g (Set.Icc a (9.8:ℝ)) :=
    hcont.mono (fun x hx => by
      change 0 < x
      linarith [hx.1, hapos])
  -- pointwise real lower
  have hpt_low : ∀ x ∈ Set.Icc (9.8:ℝ) r,
      (1/2 : ℝ) * Real.exp (γ*x) ≤
        (Complex.exp (((-(Φ r):ℝ):ℂ)*Complex.I) * g x).re := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hph := rotated_phase_re_m7x4v x (Φ r) hxpos
    have hph' : (Complex.exp (((-(Φ r):ℝ):ℂ)*Complex.I) * g x).re =
        Real.exp (γ*x) * Real.cos (Φ x - Φ r) := by
      simpa [hgdef, hsdef, hγdef, hτdef, hΦdef] using hph
    rw [hph']
    have hδ := hδ_bounds x hx
    have hcos : (1/2:ℝ) ≤ Real.cos (Φ x - Φ r) := by
      have hquad := Real.one_sub_sq_div_two_le_cos (x := Φ x - Φ r)
      have hsqle : (Φ x - Φ r)^2 ≤ 1 := by
        have hp : 0 ≤ (1 - (Φ x - Φ r))*(1 + (Φ x - Φ r)) :=
          mul_nonneg (by linarith only [hδ.2]) (by linarith only [hδ.1])
        nlinarith only [hp]
      linarith only [hquad, hsqle]
    have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (γ*x)).le
    calc (1/2 : ℝ) * Real.exp (γ*x) = Real.exp (γ*x) * (1/2) := by ring
      _ ≤ Real.exp (γ*x) * Real.cos (Φ x - Φ r) := hmul
  have hInt_ge : (1/2 : ℝ) * (Real.exp (γ*r) - Real.exp (γ*9.8)) / γ -
      Real.exp (γ*9.8)/γ ≤ ‖∫ x : ℝ in a..r, g x‖ := by
    -- split
    have hsplit2 : (∫ x : ℝ in a..r, g x) =
        (∫ x : ℝ in a..(9.8:ℝ), g x) + ∫ x : ℝ in (9.8:ℝ)..r, g x :=
      (intervalIntegral.integral_add_adjacent_intervals hint_at1 hint_t1r).symm
    have hrest_ub : ‖∫ x : ℝ in a..(9.8:ℝ), g x‖ ≤ Real.exp (γ*9.8)/γ := by
      have hintabs : IntervalIntegrable (fun x : ℝ => Real.exp (γ*x)) volume a 9.8 :=
        (by fun_prop : Continuous fun x : ℝ => Real.exp (γ*x)).intervalIntegrable _ _
      have hintnorm : IntervalIntegrable (fun x : ℝ => ‖g x‖) volume a 9.8 := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (le_of_lt ha_lt_t1)]
        exact continuous_norm.comp_continuousOn hcont_at1
      calc ‖∫ x : ℝ in a..(9.8:ℝ), g x‖
          ≤ ∫ x : ℝ in a..(9.8:ℝ), ‖g x‖ :=
            intervalIntegral.norm_integral_le_integral_norm (le_of_lt ha_lt_t1)
        _ ≤ ∫ x : ℝ in a..(9.8:ℝ), Real.exp (γ*x) :=
            intervalIntegral.integral_mono_on (le_of_lt ha_lt_t1) hintnorm hintabs
              (fun x hx => hnorm_pt x (by linarith [hx.1, hapos]))
        _ = (Real.exp (γ*9.8) - Real.exp (γ*a)) / γ :=
            integral_exp_gamma_m7x4v a 9.8 (le_of_lt ha_lt_t1)
        _ ≤ Real.exp (γ*9.8)/γ := by
            have hposa : 0 ≤ Real.exp (γ*a) := (Real.exp_pos _).le
            have hγp : 0 < γ := hγpos
            rw [sub_div]
            have := div_nonneg hposa hγp.le
            linarith
    have hright_ge : (1/2 : ℝ) * (Real.exp (γ*r) - Real.exp (γ*9.8)) / γ ≤
        ‖∫ x : ℝ in (9.8:ℝ)..r, g x‖ := by
      set e0 : ℂ := Complex.exp (((-(Φ r):ℝ):ℂ)*Complex.I) with he0def
      have he0norm : ‖e0‖ = 1 := by rw [he0def]; exact Complex.norm_exp_ofReal_mul_I _
      have hintGe : IntervalIntegrable (fun x : ℝ => e0 * g x) volume (9.8:ℝ) r :=
        hint_t1r.const_mul _
      have hreG : ContinuousOn (fun x : ℝ => (e0 * g x).re) (Set.Icc (9.8:ℝ) r) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hcont_t1r)
      have hGint : IntervalIntegrable (fun x : ℝ => (e0 * g x).re) volume (9.8:ℝ) r := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ht1r.le]
        exact hreG
      have hExpint : IntervalIntegrable (fun x : ℝ => (1/2:ℝ) * Real.exp (γ*x))
          volume (9.8:ℝ) r :=
        ((by fun_prop : Continuous fun x : ℝ => (1/2:ℝ)*Real.exp (γ*x))).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on ht1r.le hExpint hGint
        (fun x hx => by
          have h := hpt_low x hx
          simpa [he0def] using h)
      have hIntExp : (∫ x : ℝ in (9.8:ℝ)..r, (1/2:ℝ) * Real.exp (γ*x)) =
          (1/2:ℝ) * (Real.exp (γ*r) - Real.exp (γ*9.8)) / γ := by
        rw [intervalIntegral.integral_const_mul]
        rw [integral_exp_gamma_m7x4v 9.8 r ht1r.le]
        ring
      have hEqRe : (∫ x : ℝ in (9.8:ℝ)..r, (e0 * g x).re) =
          (e0 * (∫ x : ℝ in (9.8:ℝ)..r, g x)).re := by
        rw [← intervalIntegral.integral_const_mul e0 g]
        exact intervalIntegral.intervalIntegral_re hintGe
      have hReLe : (e0 * (∫ x : ℝ in (9.8:ℝ)..r, g x)).re ≤
          ‖∫ x : ℝ in (9.8:ℝ)..r, g x‖ := by
        calc (e0 * (∫ x : ℝ in (9.8:ℝ)..r, g x)).re
            ≤ ‖e0 * (∫ x : ℝ in (9.8:ℝ)..r, g x)‖ := Complex.re_le_norm _
          _ = ‖∫ x : ℝ in (9.8:ℝ)..r, g x‖ := by rw [norm_mul, he0norm, one_mul]
      rw [hIntExp] at hmono
      linarith [hmono, hEqRe, hReLe]
    have hsubnorm := norm_add_le (∫ x : ℝ in a..(9.8:ℝ), g x)
      (∫ x : ℝ in (9.8:ℝ)..r, g x)
    rw [← hsplit2] at hsubnorm
    have htri : ‖∫ x : ℝ in (9.8:ℝ)..r, g x‖ ≤
        ‖∫ x : ℝ in a..r, g x‖ + ‖∫ x : ℝ in a..(9.8:ℝ), g x‖ := by
      have hh := norm_add_le (∫ x : ℝ in a..r, g x)
        (-(∫ x : ℝ in a..(9.8:ℝ), g x))
      have heq : (∫ x : ℝ in a..r, g x) + -(∫ x : ℝ in a..(9.8:ℝ), g x) =
          ∫ x : ℝ in (9.8:ℝ)..r, g x := by
        rw [hsplit2]; ring
      rw [heq, norm_neg] at hh
      exact hh
    linarith [hright_ge, hrest_ub, htri]
  -- convert to exp(γr) * factor
  have hexp_split : Real.exp (γ*9.8) = Real.exp (γ*r) * Real.exp (-(γ*(r-9.8))) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_small : Real.exp (-(γ*(r-9.8))) ≤ 0.253 := by
    have hxge : (1.375:ℝ) ≤ γ*(r-9.8) := by
      have hsge : (0.6194:ℝ) ≤ r-9.8 := by linarith [hr'.1]
      have hprod : (2.2213:ℝ)*0.6194 ≤ γ*(r-9.8) :=
        mul_le_mul hγ'.1.le hsge (by norm_num) hγpos.le
      have hval : (1.375:ℝ) ≤ 2.2213*0.6194 := by norm_num
      linarith
    have hsum := Real.sum_le_exp_of_nonneg (x := (11/8:ℝ)) (by norm_num) 8
    have hsumval : (3954/1000 : ℝ) ≤
        ∑ i ∈ Finset.range 8, (11/8:ℝ)^i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp1375 : Real.exp (11/8:ℝ) ≥ (3954/1000:ℝ) := by
      calc (3954/1000:ℝ) ≤ ∑ i ∈ Finset.range 8, (11/8:ℝ)^i / (i.factorial : ℝ) := hsumval
        _ ≤ Real.exp (11/8:ℝ) := hsum
    have hexpge : Real.exp (1.375:ℝ) ≤ Real.exp (γ*(r-9.8)) :=
      Real.exp_le_exp.mpr hxge
    have hbig : (3954/1000:ℝ) ≤ Real.exp (γ*(r-9.8)) := by
      have h1375 : Real.exp (1.375:ℝ) = Real.exp (11/8:ℝ) := by norm_num
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (γ*(r-9.8)) := Real.exp_pos _
    have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3954/1000) hbig
    have hinv' : (Real.exp (γ*(r-9.8)))⁻¹ ≤ ((3954/1000:ℝ))⁻¹ := by
      simpa [one_div] using hinv
    have hbase : (0.253:ℝ) = 253/1000 := by norm_num
    have hval2' : ((3954/1000:ℝ))⁻¹ ≤ 253/1000 := by norm_num
    linarith [hinv', hval2', hbase]
  have hint_lower_final : (0.12/γ) * Real.exp (γ*r) ≤ ‖∫ x : ℝ in a..r, g x‖ := by
    have hstep : (1/2:ℝ) * (Real.exp (γ*r) - Real.exp (γ*9.8)) / γ -
        Real.exp (γ*9.8)/γ ≤ ‖∫ x : ℝ in a..r, g x‖ := hInt_ge
    have h1 : Real.exp (γ*9.8) ≤ Real.exp (γ*r) * 0.253 := by
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_left hexp_small (Real.exp_pos _).le
    have hnum : (0.12:ℝ)*Real.exp (γ*r) ≤
        (1/2:ℝ)*(Real.exp (γ*r) - Real.exp (γ*9.8)) - Real.exp (γ*9.8) := by
      have hposr : 0 ≤ Real.exp (γ*r) := (Real.exp_pos _).le
      have heq : (1/2)*(Real.exp (γ*r) - Real.exp (γ*9.8)) - Real.exp (γ*9.8) =
          (1/2)*Real.exp (γ*r) - (3/2)*Real.exp (γ*9.8) := by ring
      rw [heq]
      nlinarith [h1, hposr]
    have hsplit_eq : ((1/2:ℝ)*(Real.exp (γ*r) - Real.exp (γ*9.8)) - Real.exp (γ*9.8))/γ =
        (1/2:ℝ)*(Real.exp (γ*r) - Real.exp (γ*9.8))/γ - Real.exp (γ*9.8)/γ := by ring
    calc (0.12/γ) * Real.exp (γ*r)
        = ((0.12:ℝ)*Real.exp (γ*r))/γ := by ring
      _ ≤ ((1/2:ℝ)*(Real.exp (γ*r) - Real.exp (γ*9.8)) - Real.exp (γ*9.8))/γ :=
          div_le_div_of_nonneg_right hnum hγpos.le
      _ = (1/2:ℝ)*(Real.exp (γ*r) - Real.exp (γ*9.8))/γ - Real.exp (γ*9.8)/γ := hsplit_eq
      _ ≤ ‖∫ x : ℝ in a..r, g x‖ := hstep
  -- final comparison
  set A : ℝ := γ*r + 0.594*τ - π*τ/4 with hAdef
  have hA_ge : (2.36:ℝ) ≤ A := by
    have hpiH := pi_hi_m7x4v
    have hprod : (2.2213:ℝ)*10.4194 ≤ γ*r :=
      mul_le_mul hγ'.1.le hr'.1.le (by norm_num) hγpos.le
    have htau : (0.594:ℝ) * 108.5656 ≤ (0.594:ℝ)*τ :=
      mul_le_mul_of_nonneg_left hτ'.1.le (by norm_num)
    have hpi : π*τ/4 ≤ (3.14159265358979323847:ℝ) * 108.566 / 4 := by
      have h1 : π * τ ≤ (3.14159265358979323847:ℝ) * 108.566 :=
        mul_le_mul hpiH.le hτ'.2.le hτpos.le (by positivity)
      linarith
    rw [hAdef]
    nlinarith [hprod, htau, hpi]
  have hexpA_ge : (93/10:ℝ) ≤ Real.exp A := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (236/100:ℝ)) (by norm_num) 5
    have hval : (93/10:ℝ) ≤
        ∑ i ∈ Finset.range 5, (236/100:ℝ)^i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp236 : (93/10:ℝ) ≤ Real.exp (236/100:ℝ) := by
      calc (93/10:ℝ) ≤ ∑ i ∈ Finset.range 5, (236/100:ℝ)^i / (i.factorial : ℝ) := hval
        _ ≤ Real.exp (236/100:ℝ) := hsum
    have h236 : (2.36:ℝ) = 236/100 := by norm_num
    have hmono : Real.exp (236/100:ℝ) ≤ Real.exp A := by
      apply Real.exp_le_exp.mpr
      simpa [h236] using hA_ge
    linarith
  have hγ25 : γ * (25/6) ≤ Real.exp A := by
    have h1 : γ * (25/6) ≤ 2.2216*(25/6) :=
      mul_le_mul_of_nonneg_right hγ'.2.le (by norm_num)
    have h2 : (2.2216:ℝ)*(25/6) ≤ 93/10 := by norm_num
    linarith
  have hcoefpos : 0 < (0.12:ℝ)/γ := div_pos (by norm_num) hγpos
  have hprod : (1/2:ℝ) ≤ (0.12/γ)*Real.exp A := by
    have h1 := mul_le_mul_of_nonneg_left hγ25 (le_of_lt hcoefpos)
    have hcalc : (0.12/γ) * (γ * (25/6)) = (1/2:ℝ) := by
      field_simp [hγpos.ne']
      norm_num
    rw [hcalc] at h1
    exact h1
  have heqexp : Real.exp (-(π/4)*τ) * Real.exp (γ*r) =
      Real.exp A * Real.exp (-0.594*τ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hAdef]
    ring
  have hB_eq : Real.exp (-(π/4)*τ) * ((0.12/γ)*Real.exp (γ*r)) =
      (0.12/γ) * Real.exp A * Real.exp (-0.594*τ) := by
    calc Real.exp (-(π/4)*τ) * ((0.12/γ)*Real.exp (γ*r))
        = (0.12/γ) * (Real.exp (-(π/4)*τ) * Real.exp (γ*r)) := by ring
      _ = (0.12/γ) * (Real.exp A * Real.exp (-0.594*τ)) := by rw [heqexp]
      _ = (0.12/γ) * Real.exp A * Real.exp (-0.594*τ) := by ring
  have hstep1 : Real.exp (-(π/4)*τ) * ((0.12/γ)*Real.exp (γ*r)) ≤
      Real.exp (-(π/4)*τ) * ‖∫ x : ℝ in a..r, g x‖ :=
    mul_le_mul_of_nonneg_left hint_lower_final (Real.exp_pos _).le
  have hstep2 : (1/2:ℝ) * Real.exp (-0.594*τ) ≤
      Real.exp (-(π/4)*τ) * ((0.12/γ)*Real.exp (γ*r)) := by
    rw [hB_eq]
    have h2 := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-0.594*τ)).le
    calc (1/2:ℝ) * Real.exp (-0.594*τ)
        ≤ ((0.12/γ) * Real.exp A) * Real.exp (-0.594*τ) := h2
      _ = (0.12/γ) * Real.exp A * Real.exp (-0.594*τ) := by ring
  have hstep3 : Real.exp (-(π/4)*τ) * ‖∫ x : ℝ in a..r, g x‖ =
      ‖LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s -
        w ^ s * (∫ x : ℝ in Set.Ioc 0 r, g x)‖ := hnorm_eq.symm
  have htarget : (1/2:ℝ) * Real.exp (-0.594*τ) ≤
      ‖LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s -
        w ^ s * (∫ x : ℝ in Set.Ioc 0 r, g x)‖ := by
    rw [← hstep3]
    linarith [hstep1, hstep2]
  simpa [hwdef, hsdef, hgdef, hrdef, hτdef] using htarget

private theorem mainCoefficient_le_four_m7x4v :
    mainCoefficient 1 (11*π^2) (-1/2) ≤ 4 := by
  unfold mainCoefficient
  have hmin1 : min (2:ℝ) (3.3 * sqrt (11*π^2) / (2 * π * |(-1/2:ℝ)|)) ≤ 2 :=
    min_le_left _ _
  have hmin1_nonneg : 0 ≤ min (2:ℝ) (3.3 * sqrt (11*π^2) / (2 * π * |(-1/2:ℝ)|)) := by
    apply le_min
    · norm_num
    · apply div_nonneg
      · positivity
      · positivity
  have hmax : (1:ℝ) + max ((7.83:ℝ)^((1:ℝ)-1)) ((1.63:ℝ)^((1:ℝ)-1)) = 2 := by
    rw [show (1:ℝ)-1 = 0 by norm_num, Real.rpow_zero, Real.rpow_zero]
    norm_num
  have hrpow : (((3/2:ℝ) / min ((11*π^2)/(2*π*|(-1/2:ℝ)|)) (sqrt (11*π^2)))^((1:ℝ)-1)) = 1 := by
    rw [show (1:ℝ)-1 = 0 by norm_num]
    exact Real.rpow_zero _
  rw [hmax, hrpow]
  nlinarith [hmin1, hmin1_nonneg]

theorem not_leaf_initial_ray_residual_bound :
    ¬ (type_of% @leaf_initial_ray_residual_bound) := by
  intro h
  set τ : ℝ := 11*π^2 with hτdef
  set s : ℂ := 1 + ((τ:ℝ):ℂ)*Complex.I with hsdef
  set r : ℝ := π*√11 with hrdef
  have hτ' : (108.5656:ℝ) < τ ∧ τ < 108.566 := by
    simpa [hτdef] using tau_bounds_m7x4v
  have hτpos : 0 < τ := by linarith [hτ'.1]
  have hr' : (10.4194:ℝ) < r ∧ r < 10.4198 := by
    simpa [hrdef] using r_bounds_m7x4v
  have hrpos : 0 < r := by linarith [hr'.1]
  have hsre : s.re = 1 := by rw [hsdef]; simp
  have hsim : s.im = τ := by rw [hsdef]; simp [Complex.mul_im]
  have hσ0 : 0 < s.re := by rw [hsre]; norm_num
  have hσ1 : s.re ≤ 1 := by rw [hsre]
  have hspos : 0 < s.im := by rw [hsim]; exact hτpos
  have ht : (100:ℝ) ≤ |s.im| := by
    rw [hsim, abs_of_pos hτpos]; linarith [hτ'.1]
  have hsign : (-1/2:ℝ) * s.im < 0 := by rw [hsim]; nlinarith [hτpos]
  have hrs : r ≤ Real.sqrt |s.im| := by
    have hsq : r^2 = τ := by
      rw [hrdef, hτdef, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
      ring
    have hsqr : Real.sqrt |s.im| = r := by
      rw [hsim, abs_of_pos hτpos, ← hsq]
      exact Real.sqrt_sq hrpos.le
    rw [hsqr]
  have hexp : 0.4798 * |s.im| + 2 * π * |(-1/2:ℝ)| * r / Real.sqrt 2 ≤
      π / 4 * |s.im| := by
    rw [hsim, abs_of_pos hτpos, show |(-1/2:ℝ)| = 1/2 by norm_num]
    have hroot := sqrt2_bounds_m7x4v
    have hpiH := pi_hi_m7x4v
    have hpiL := pi_lo_m7x4v
    have hleft : π * r / Real.sqrt 2 ≤
        3.14159265358979323847 * 10.4198 / 1.4142 := by
      have hrootpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_iff₀ hrootpos]
      have h1 : π * r ≤ (3.14159265358979323847:ℝ) * 10.4198 :=
        mul_le_mul hpiH.le hr'.2.le hrpos.le (by positivity)
      have h2 : ((3.14159265358979323847:ℝ) * 10.4198 / 1.4142) * 1.4142 ≤
          ((3.14159265358979323847:ℝ) * 10.4198 / 1.4142) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hroot.1) (by positivity)
      have h3 : ((3.14159265358979323847:ℝ) * 10.4198 / 1.4142) * 1.4142 =
          (3.14159265358979323847:ℝ) * 10.4198 := by
        norm_num
      nlinarith [h1, h2, h3]
    have hprodright : ((3.14159265358979323846:ℝ) * 108.5656) / 4 ≤ π * τ / 4 := by
      have hnum : (3.14159265358979323846:ℝ) * 108.5656 ≤ π * τ :=
        mul_le_mul hpiL.le hτ'.1.le (by norm_num) (by linarith [Real.pi_pos])
      nlinarith [hnum]
    have hcoeff : 0.4798 * τ ≤ 0.4798 * 108.566 :=
      mul_le_mul_of_nonneg_left hτ'.2.le (by norm_num)
    have hleft2 : 2 * π * (1/2) * r / Real.sqrt 2 = π * r / Real.sqrt 2 := by ring
    rw [hleft2]
    have hval : (0.4798:ℝ) * 108.566 + (3.14159265358979323847:ℝ) * 10.4198 / 1.4142 ≤
        ((3.14159265358979323846:ℝ) * 108.5656) / 4 := by
      norm_num
    linarith [hleft, hprodright, hcoeff, hval]
  have hle := h (-1/2) s r hσ0 hσ1 ht hsign hspos hrpos hrs hexp
  have hrho44 : |s.im| / (π * (-1/2:ℝ))^2 = 44 := by
    rw [hsim, abs_of_pos hτpos]
    have hden : (π * (-1/2:ℝ))^2 = π^2/4 := by ring
    rw [hden, hτdef]
    have hpos4 : (0:ℝ) < π^2/4 := by positivity
    rw [div_eq_iff hpos4.ne']
    ring
  have hmc : mainCoefficient s.re |s.im| (-1/2) ≤ 4 := by
    rw [hsre, show |s.im| = τ by rw [hsim, abs_of_pos hτpos]]
    exact mainCoefficient_le_four_m7x4v
  have hE44 : (0.594:ℝ) < LeanLab.HelfgottMajor.BookE.E 44 := E44_gt_m7x4v
  have hEge : (0.594:ℝ) < LeanLab.HelfgottMajor.BookE.E
      (|s.im| / (π * (-1/2:ℝ))^2) := by rw [hrho44]; exact hE44
  have hbound_lt : (1/8 : ℝ) * (mainCoefficient s.re |s.im| (-1/2) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|)) <
      (1/2 : ℝ) * Real.exp (-0.594 * τ) := by
    have hτposabs : 0 < |s.im| := abs_pos.mpr (ne_of_gt hspos)
    have hexp_lt : Real.exp (-LeanLab.HelfgottMajor.BookE.E
          (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) < Real.exp (-0.594 * τ) := by
      apply Real.exp_lt_exp.mpr
      have hprod : 0.594 * |s.im| < LeanLab.HelfgottMajor.BookE.E
          (|s.im| / (π * (-1/2:ℝ))^2) * |s.im| :=
        mul_lt_mul_of_pos_right hEge hτposabs
      have hτeq : |s.im| = τ := by rw [hsim, abs_of_pos hτpos]
      nlinarith [hprod, hτeq]
    have hm := mul_le_mul_of_nonneg_left hmc (le_of_lt (Real.exp_pos (-LeanLab.HelfgottMajor.BookE.E (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|)))
    have hm2 : mainCoefficient s.re |s.im| (-1/2) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) ≤
        4 * Real.exp (-LeanLab.HelfgottMajor.BookE.E
          (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) := by
      simpa using mul_le_mul_of_nonneg_right hmc (Real.exp_pos _).le
    have hlt : mainCoefficient s.re |s.im| (-1/2) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) <
        4 * Real.exp (-0.594 * τ) := by
      have hpos4 : 0 < (4:ℝ) * Real.exp (-0.594 * τ) := by positivity
      have hlt2 : 4 * Real.exp (-LeanLab.HelfgottMajor.BookE.E
          (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) ≤ 4 * Real.exp (-0.594 * τ) :=
        mul_le_mul_of_nonneg_left hexp_lt.le (by norm_num)
      have hstrict2 : 4 * Real.exp (-LeanLab.HelfgottMajor.BookE.E
          (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|) < 4 * Real.exp (-0.594 * τ) :=
        mul_lt_mul_of_pos_left hexp_lt (by norm_num)
      exact lt_of_le_of_lt hm2 hstrict2
    have := mul_lt_mul_of_pos_left hlt (by norm_num : (0:ℝ) < 1/8)
    -- this gives (1/8)*(mc*exp) < (1/8)*(4*exp)
    have heq : (1/8 : ℝ) * (4 * Real.exp (-0.594 * τ)) = (1/2:ℝ)*Real.exp (-0.594*τ) := by ring
    linarith
  have hlow : (1/2 : ℝ) * Real.exp (-0.594 * τ) ≤
      ‖LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral (-1/2) s -
        (((1 + Complex.I)/(Real.sqrt 2 : ℝ):ℂ) ^ s) *
          (∫ t : ℝ in Set.Ioc 0 r,
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel (-1/2) (π/4) s t)‖ := by
    have hres := residual_ge_m7x4v
    simpa [hsdef, hrdef, hτdef] using hres
  have hchain : (1/2 : ℝ) * Real.exp (-0.594 * τ) ≤
      (1/8 : ℝ) * (mainCoefficient s.re |s.im| (-1/2) *
        Real.exp (-LeanLab.HelfgottMajor.BookE.E (|s.im| / (π * (-1/2:ℝ))^2) * |s.im|)) :=
    le_trans hlow hle
  linarith [hchain, hbound_lt]

end LeanLab.HelfgottMajor.Decomp511a
