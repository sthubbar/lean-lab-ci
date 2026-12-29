import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17pow_e9w4

/-! Conductor 17 upper grid, first quarter (k < 25), tag e9w4. -/
namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
set_option maxRecDepth 50000

set_option maxHeartbeats 20000000 in
set_option Elab.async false in
theorem grid_bound_n20_q1_e9w4 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : k < 25)
    (χ : DirichletCharacter ℂ 17)
    (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  classical
  let T : ℤ := 40431 + 600 * (k : ℤ)
  let s : ℂ := ⟨1 / 2, 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000)⟩
  change 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ s‖
  have hsre : s.re = 1 / 2 := by simp [s]
  have hTs : ((T : ℝ) / 100000) = 40131 / 100000 + (2 * (k : ℝ) + 1) * (3 / 1000) := by
    dsimp [T]; push_cast; ring
  have hs_eq : s = 1 / 2 + ((T : ℝ) / 100000 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, hTs] <;> ring
  have hsim0 : (0 : ℝ) ≤ s.im := by
    dsimp [s]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hsimlo : (2 / 5 : ℝ) ≤ s.im := by
    dsimp [s]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hsim1 : s.im ≤ 54831 / 100000 := by
    have hk24 : (k : ℝ) ≤ 24 := by exact_mod_cast (show k ≤ 24 by omega)
    dsimp [s]; nlinarith
  have hTabs : |T| ≤ 55000 := by
    dsimp [T]; rw [abs_le]
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hk24 : (k : ℤ) ≤ 24 := by exact_mod_cast (show k ≤ 24 by omega)
    constructor <;> omega
  have hsnorm : ‖s‖ ≤ 3 / 4 := by
    have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre]; ring
    have hs2 : s.im * s.im ≤ (54831 / 100000 : ℝ) ^ 2 := by nlinarith [hsim0, hsim1]
    have hnum : (1 / 2 : ℝ) * (1 / 2) + (54831 / 100000 : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg s, hsq, hs2, hnum]
  have hsp : ‖s‖ * ‖s + 1‖ ≤ 119 / 100 := by
    have hsq : (‖s‖ * ‖s + 1‖) ^ 2 = ((1 / 2 : ℝ) ^ 2 + s.im ^ 2) * ((3 / 2 : ℝ) ^ 2 + s.im ^ 2) := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hsre]
      ring
    have hs2 : s.im * s.im ≤ (54831 / 100000 : ℝ) ^ 2 := by nlinarith [hsim0, hsim1]
    have hnum : ((1 / 2 : ℝ) ^ 2 + (54831 / 100000 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ 2 + (54831 / 100000 : ℝ) ^ 2) ≤ (119 / 100 : ℝ) ^ 2 := by norm_num
    nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)), hsq, hs2, hnum]
  let coefFormula : ℕ → ℤ → ℤ × ℤ := fun r TT =>
    let r17 : ℤ := 340 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let num_re : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let num_im : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    ((1000000000 * num_re) / Dtot, (1000000000 * num_im) / Dtot)
  let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
  let gmulS : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => ((u.1 * v.1 - u.2 * v.2) / 1000000000, (u.1 * v.2 + u.2 * v.1) / 1000000000)
  let sT : ℤ → ℂ := fun TT => 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
  have hsT : s = sT T := hs_eq

  let dlog : Fin 16 → ℕ := ![0, 14, 1, 12, 5, 15, 11, 10, 2, 3, 7, 13, 4, 9, 6, 8]
  let cosT : Fin 16 → ℤ := ![ 1000000000, 923879533, 707106782, 382683434, 2, -382683430, -707106779, -923879531, -1000000000, -923879534, -707106784, -382683437, -5, 382683427, 707106777, 923879530 ]
  let sinT : Fin 16 → ℤ := ![ 0, 382683432, 707106781, 923879532, 1000000000, 923879533, 707106783, 382683435, 4, -382683429, -707106778, -923879531, -1000000000, -923879535, -707106786, -382683439 ]
  let chiPair : Fin 15 → Fin 16 → ℤ × ℤ := fun ai ri =>
    let mm := ((ai.val + 1) * dlog ri) % 16
    (cosT ⟨mm, Nat.mod_lt _ (by norm_num)⟩, sinT ⟨mm, Nat.mod_lt _ (by norm_num)⟩)
  let aIdx : Fin 15 := ⟨a - 1, by omega⟩
  have haIdx : aIdx.val + 1 = a := by dsimp [aIdx]; omega
  have hpairC_mul (u v : ℤ × ℤ) :
      pairC (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1) = pairC u * pairC v := by
    apply Complex.ext <;> simp [pairC] <;> ring
  have hfloor_err0 (u v : ℤ) (M : ℤ) (hM : 0 < M) :
      ‖pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)‖ ≤ 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hre : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).re =
        (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairC]
    have him : (pairC (u, v) / (M : ℂ) - pairC (u / M, v / M)).im =
        (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairC]
    refine (norm_le_abs_re_add_abs_im_e9w4 _).trans ?_
    rw [hre, him]
    have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
      have hdec := Int.mul_ediv_add_emod x M
      have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
      have hmodlt := Int.emod_lt_of_pos x hM
      have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
        exact_mod_cast hdec
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]; linarith
      rw [hxeq, abs_of_nonneg (by positivity)]
      rw [div_lt_one hMpos]
      exact_mod_cast hmodlt
    have h1 := coord u
    have h2 := coord v
    have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
    have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
    linarith
  have hgmulS_err (u v : ℤ × ℤ) :
      ‖pairC (gmulS u v) / 1000000000 - (pairC u / 1000000000) * (pairC v / 1000000000)‖ ≤ 1 / 500000000 := by
    let x : ℤ := u.1 * v.1 - u.2 * v.2
    let y : ℤ := u.1 * v.2 + u.2 * v.1
    have hgS : gmulS u v = (x / 1000000000, y / 1000000000) := rfl
    have hM1 : (1000000000 : ℂ) ≠ 0 := by norm_num
    have hxy : pairC (x, y) = pairC u * pairC v := hpairC_mul u v
    have hprod : (pairC u / 1000000000) * (pairC v / 1000000000) = pairC (x, y) / ((1000000000 : ℂ) ^ 2) := by
      rw [hxy]
      field_simp [hM1] <;> ring
    have hdiff : pairC (x / 1000000000, y / 1000000000) / 1000000000 - pairC (x, y) / ((1000000000 : ℂ) ^ 2) =
        -(pairC (x, y) / 1000000000 - pairC (x / 1000000000, y / 1000000000)) / 1000000000 := by
      dsimp only [pairC]
      field_simp [hM1] <;> ring
    rw [hgS, hprod, hdiff, norm_div, norm_neg, Complex.norm_ofNat]
    have hfe := hfloor_err0 x y 1000000000 (by norm_num)
    linarith
  have hexp16 : ∀ e : ℕ, Complex.exp (2 * Real.pi * I * (e : ℂ) / 16) =
      Complex.exp (2 * Real.pi * I * ((e % 16 : ℕ) : ℂ) / 16) := by
    intro e
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((e / 16 : ℕ) : ℤ), ?_⟩
    have hdecomp : (e : ℂ) = ((e % 16 : ℕ) : ℂ) + 16 * ((e / 16 : ℕ) : ℂ) := by
      have h : e = e % 16 + 16 * (e / 16) := by
        have := Nat.div_add_mod e 16
        omega
      exact_mod_cast h
    have hcastn : (((e / 16 : ℕ) : ℤ) : ℂ) = ((e / 16 : ℕ) : ℂ) := by norm_cast
    rw [hcastn, hdecomp]
    push_cast
    ring
  have hind : ∀ ri : Fin 16, (3 : ZMod 17) ^ (dlog ri) = ((ri.val + 1 : ℕ) : ZMod 17) := by decide
  have hchi_exp : ∀ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) =
        Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) := by
    intro ri
    rw [← hind ri, map_pow, hχval]
    rw [show (Complex.exp (2 * Real.pi * I * (a : ℂ) / 16)) ^ (dlog ri) =
        Complex.exp (2 * Real.pi * I * ((a * dlog ri : ℕ) : ℂ) / 16) by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring]
    exact hexp16 (a * dlog ri)
  have hchi_bound : ∀ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - pairC (chiPair aIdx ri) / 1000000000‖ ≤ 1 / 20000000 := by
    intro ri
    let mm : Fin 16 := ⟨(a * dlog ri) % 16, Nat.mod_lt _ (by norm_num)⟩
    have hpair : pairC (chiPair aIdx ri) / 1000000000 =
        (((cosT mm : ℤ) : ℝ) / 1000000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000000 : ℂ)) * Complex.I := by
      dsimp only [chiPair, mm]
      rw [haIdx]
      simp only [pairC]
      push_cast
      ring
    have htrig_mm := trig_table_bound9_e9w4 mm
    rw [hchi_exp ri, hpair]
    have hexp_trig : Complex.exp (2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16) =
        (Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I := by
      have harg : 2 * Real.pi * I * (((a * dlog ri) % 16 : ℕ) : ℂ) / 16 =
          (((Real.pi * (mm.val : ℝ) / 8 : ℝ) : ℂ)) * Complex.I := by
        dsimp [mm]
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I]
    rw [hexp_trig]
    have hsub : ((Real.cos (Real.pi * (mm.val : ℝ) / 8) : ℂ) + (Real.sin (Real.pi * (mm.val : ℝ) / 8) : ℂ) * Complex.I) -
        ((((cosT mm : ℤ) : ℝ) / 1000000000 : ℂ) + ((((sinT mm : ℤ) : ℝ) / 1000000000 : ℂ)) * Complex.I) =
        ((Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000000 : ℝ) : ℂ) +
          ((Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000000 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub]
    have hnorm := norm_ofReal_add_ofReal_mul_I_le_e9w4
      (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000000)
      (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000000)
    refine hnorm.trans ?_
    have h1 := htrig_mm.1
    have h2 := htrig_mm.2
    have a1 := abs_nonneg (Real.cos (Real.pi * (mm.val : ℝ) / 8) - (cosT mm : ℝ) / 1000000000)
    have a2 := abs_nonneg (Real.sin (Real.pi * (mm.val : ℝ) / 8) - (sinT mm : ℝ) / 1000000000)
    linarith
  have hCoefBound : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr16 : r ≤ 16) (TT : ℤ), ‖(340 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (340 + (r : ℂ))) -
          pairC (coefFormula r TT) / 1000000000‖ ≤ 1 / 500000 := by
    intro r hr1 hr16 TT
    let r17 : ℤ := 340 + (r : ℤ)
    let den : ℤ := 10000000000 + 4 * TT * TT
    let Dtot : ℤ := 17 * den * 24 * r17 * 100000
    let nre : ℤ := (-48 * 10000000000 * r17 * r17) * 100000 + (17 * den * 12 * r17) * 100000 + (17 * 17 * den) * 100000
    let nim : ℤ := (-4 * 100000 * TT * 24 * 100000 * r17 * r17) + (2 * 17 * TT * 17 * den)
    have hsqTT : (0 : ℤ) ≤ TT * TT := mul_self_nonneg TT
    have hdenpos : (0 : ℤ) < den := by dsimp [den]; nlinarith [hsqTT]
    have hr17pos : (0 : ℤ) < r17 := by dsimp [r17]; omega
    have hDpos : (0 : ℤ) < Dtot := by
      dsimp [Dtot]
      positivity
    have hdenC : (den : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hdenR : ((10000000000 + 4 * TT * TT : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (show (0:ℤ) < 10000000000 + 4 * TT * TT from by dsimp [den] at hdenpos; exact hdenpos))
    have hdenRf : (den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdenpos)
    have hr17R : (340 + (r : ℝ)) ≠ 0 := by
      have h : (0:ℝ) < 340 + (r:ℝ) := by
        have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr1
        linarith
      exact ne_of_gt h
    have hDtotR : (((17 * (10000000000 + 4 * TT * TT) * 24 * (340 + (r : ℤ)) * 100000 : ℤ)) : ℝ) ≠ 0 := by
      have h : (0:ℝ) < ((Dtot : ℤ) : ℝ) := by exact_mod_cast hDpos
      simpa [Dtot, den, r17] using ne_of_gt h
    have hDtotRfold : (Dtot : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
    have hden2 : (((10000000000 + 4 * TT * TT : ℤ) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hdenR
    have hr172 : (340 + (r : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hr17R
    have hDtot2 : ((((17 * (10000000000 + 4 * TT * TT) * 24 * (340 + (r : ℤ)) * 100000 : ℤ)) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotR
    have hDtot2fold : (Dtot : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hDtotRfold
    have hsne : sT TT - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [sT] at this
      norm_num at this
    have hdiv : (1 : ℂ) / (sT TT - 1) = ((-20000000000 : ℂ) + ((-400000 * (TT : ℝ)) : ℂ) * Complex.I) / (den : ℂ) := by
      rw [div_eq_iff hsne]
      apply Complex.ext
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
      · simp [sT, den, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hden2] <;> ring
    have hCex_eq : (340 + (r : ℂ)) / (17 * (sT TT - 1)) + 1 / 2 + 17 * sT TT / (12 * (340 + (r : ℂ)))
        = ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) := by
      have hr17C : (340 + (r : ℂ)) ≠ 0 := by
        have hpos : (0 : ℝ) < 340 + (r : ℝ) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          linarith
        have hcast : (340 + (r : ℂ)) = ((340 + (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        exact_mod_cast (ne_of_gt hpos)
      have hC1 : (340 + (r : ℂ)) / (17 * (sT TT - 1)) = ((340 + (r : ℂ)) / 17) * (1 / (sT TT - 1)) := by
        field_simp [hsne] <;> ring
      rw [hC1, hdiv]
      apply Complex.ext
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
      · simp [sT, den, Dtot, nre, nim, r17, Complex.div_re, Complex.div_im, Complex.normSq_apply]
        field_simp [hdenR, hdenRf, hr17R, hDtotR, hDtotRfold, hden2, hr172, hDtot2, hDtot2fold] <;> push_cast <;> ring
    have hcoef_eq : coefFormula r TT = (((1000000000 * nre) / Dtot), ((1000000000 * nim) / Dtot)) := by
      rfl
    have hrew : ((nre : ℂ) + (nim : ℂ) * Complex.I) / (Dtot : ℂ) - pairC (coefFormula r TT) / 1000000000 =
        (pairC (1000000000 * nre, 1000000000 * nim) / (Dtot : ℂ) - pairC (((1000000000 * nre) / Dtot), ((1000000000 * nim) / Dtot))) / 1000000000 := by
      rw [hcoef_eq]
      apply Complex.ext <;> simp [pairC] <;> field_simp [hDtotR, hDtotRfold, hDtot2, hDtot2fold] <;> ring
    rw [hCex_eq, hrew, norm_div, Complex.norm_ofNat]
    have hfe := hfloor_err0 (1000000000 * nre) (1000000000 * nim) Dtot hDpos
    linarith
  let Pex : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  let Cex : ℕ → ℂ := fun r => (340 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (340 + (r : ℂ)))
  have hPnorm : ∀ n : ℕ, 1 ≤ n → ‖Pex n‖ ≤ 1 := by
    intro n hn
    dsimp only [Pex]
    rw [Complex.norm_natCast_cpow_of_pos (n := n) (by omega) (-s)]
    have hre : (-s).re = -1 / 2 := by rw [Complex.neg_re, hsre]; norm_num
    rw [hre]
    have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hr := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    simpa using hr
  have hPnormBig : ∀ n : ℕ, 324 ≤ n → ‖Pex n‖ ≤ 1 / 18 := by
    intro n hn
    dsimp only [Pex]
    rw [Complex.norm_natCast_cpow_of_pos (n := n) (by omega) (-s)]
    have hre : (-s).re = -1 / 2 := by rw [Complex.neg_re, hsre]; norm_num
    rw [hre]
    have h324 : (0 : ℝ) < 324 := by norm_num
    have hnR : (324 : ℝ) ≤ n := by exact_mod_cast hn
    have hr := Real.rpow_le_rpow_of_nonpos h324 hnR (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hval : (324 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 18 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      have hs : (324 : ℝ) = 18 ^ 2 := by norm_num
      rw [hs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18)]
    linarith [hr, hval]
  have hPnorm4 : ∀ n : ℕ, 18 ≤ n → ‖Pex n‖ ≤ 1 / 4 := by
    intro n hn
    dsimp only [Pex]
    rw [Complex.norm_natCast_cpow_of_pos (n := n) (by omega) (-s)]
    have hre : (-s).re = -1 / 2 := by rw [Complex.neg_re, hsre]; norm_num
    rw [hre]
    have h18 : (0 : ℝ) < 18 := by norm_num
    have hnR : (18 : ℝ) ≤ n := by exact_mod_cast hn
    have hr := Real.rpow_le_rpow_of_nonpos h18 hnR (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hval : (18 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      have h4 : (4 : ℝ) ≤ Real.sqrt 18 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
      simpa only [one_div] using h
    linarith [hr, hval]
  have hCnorm : ∀ r : ℕ, 1 ≤ r → r ≤ 16 → ‖Cex r‖ ≤ 35 := by
    intro r hr1 hr16
    dsimp only [Cex]
    have hs1 : (5 / 8 : ℝ) ≤ ‖s - 1‖ := by
      have hsq : ‖s - 1‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre]; ring
      have hs2 : (2 / 5 : ℝ) ^ 2 ≤ s.im ^ 2 := by nlinarith [hsimlo]
      nlinarith [norm_nonneg (s - 1), hsq, hs2]
    have hnum_le : ‖(340 + (r : ℂ))‖ ≤ 356 := by
      rw [show (340 + (r : ℂ)) = ((340 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]; exact_mod_cast (by omega : 340 + r ≤ 356)
    have hnum_ge : (340 : ℝ) ≤ ‖(340 + (r : ℂ))‖ := by
      rw [show (340 + (r : ℂ)) = ((340 + r : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast]; exact_mod_cast (by omega : 340 ≤ 340 + r)
    have hterm1 : ‖(340 + (r : ℂ)) / (17 * (s - 1))‖ ≤ 356 * 8 / 85 := by
      rw [norm_div]
      have hden_eq : ‖17 * (s - 1)‖ = 17 * ‖s - 1‖ := by rw [norm_mul]; norm_num
      rw [hden_eq]
      calc ‖(340 + (r : ℂ))‖ / (17 * ‖s - 1‖) ≤ 356 / (17 * (5 / 8)) := by
            apply div_le_div₀ (by norm_num) hnum_le (by positivity) (by nlinarith)
        _ = 356 * 8 / 85 := by norm_num
    have hterm3 : ‖17 * s / (12 * (340 + (r : ℂ)))‖ ≤ 17 * (3 / 4) / (12 * 340) := by
      rw [norm_div]
      have hnum : ‖17 * s‖ = 17 * ‖s‖ := by rw [norm_mul]; norm_num
      have hden : ‖12 * (340 + (r : ℂ))‖ = 12 * ‖340 + (r : ℂ)‖ := by rw [norm_mul]; norm_num
      rw [hnum, hden]
      have hdenge : (12 * 340 : ℝ) ≤ 12 * ‖340 + (r : ℂ)‖ := by nlinarith [hnum_ge]
      calc 17 * ‖s‖ / (12 * ‖(340 + (r : ℂ))‖) ≤ 17 * (3 / 4) / (12 * 340) := by
            apply div_le_div₀ (by positivity) (by nlinarith [hsnorm]) (by norm_num) hdenge
        _ = 17 * (3 / 4) / (12 * 340) := by norm_num
    have htri := norm_add_le (((340 + (r : ℂ)) / (17 * (s - 1))) + 1 / 2) (17 * s / (12 * (340 + (r : ℂ))))
    have htri2 := norm_add_le ((340 + (r : ℂ)) / (17 * (s - 1))) (1 / 2)
    have hhalf : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    have : ‖(340 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2 + 17 * s / (12 * (340 + (r : ℂ)))‖ ≤ 356 * 8 / 85 + 1 / 2 + 17 * (3 / 4) / (12 * 340) := by
      have h1 : ‖(340 + (r : ℂ)) / (17 * (s - 1)) + 1 / 2‖ ≤ 356 * 8 / 85 + 1 / 2 := by
        have := htri2; rw [hhalf] at this; linarith [hterm1]
      linarith [htri, h1, hterm3]
    have hnum2 : 356 * 8 / 85 + 1 / 2 + 17 * (3 / 4) / (12 * 340) ≤ 35 := by norm_num
    linarith
  have hTex_norm : ∀ ri : Fin 16,
      ‖(∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340)‖ ≤ 8 := by
    intro ri
    have hsP : ‖∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)‖ ≤ 23 / 4 := by
      have h0 : ‖Pex (ri.val + 1 : ℕ)‖ ≤ 1 := hPnorm _ (by omega)
      have hrest : ‖∑ i : Fin 19, Pex (ri.val + 1 + 17 * (i.succ : ℕ))‖ ≤ 19 * (1 / 4) := by
        calc ‖∑ i : Fin 19, Pex (ri.val + 1 + 17 * (i.succ : ℕ))‖
            ≤ ∑ i : Fin 19, ‖Pex (ri.val + 1 + 17 * (i.succ : ℕ))‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin 19, (1 / 4) := Finset.sum_le_sum (fun i _ => hPnorm4 _ (by have hi := i.isLt; simp [Fin.succ]; omega))
          _ = 19 * (1 / 4) := by simp
      have hsumexpr : (∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) =
          Pex (ri.val + 1 : ℕ) + ∑ i : Fin 19, Pex (ri.val + 1 + 17 * (i.succ : ℕ)) := by
        rw [Fin.sum_univ_succ]
        simp [Fin.val_zero]
      rw [hsumexpr]
      have hadd := norm_add_le (Pex (ri.val + 1 : ℕ)) (∑ i : Fin 19, Pex (ri.val + 1 + 17 * (i.succ : ℕ)))
      linarith
    have hBig : ‖Pex (ri.val + 1 + 340 : ℕ)‖ ≤ 1 / 18 := by
      apply hPnormBig; omega
    have hC : ‖Cex (ri.val + 1)‖ ≤ 35 := hCnorm _ (by omega) (by omega)
    have hmul : ‖Cex (ri.val + 1) * Pex (ri.val + 1 + 340)‖ ≤ 35 * (1 / 18) := by
      rw [norm_mul]; exact mul_le_mul hC hBig (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) (Cex (ri.val + 1) * Pex (ri.val + 1 + 340))
    have hnum : (23 / 4 : ℝ) + 35 * (1 / 18) ≤ 8 := by norm_num
    linarith
  have hchiQ_norm : ∀ ai : Fin 15, ∀ ri : Fin 16, ‖pairC (chiPair ai ri) / 1000000000‖ ≤ 1 + 1 / 20000000 := by
    intro ai ri
    let mm : Fin 16 := ⟨((ai.val + 1) * dlog ri) % 16, Nat.mod_lt _ (by norm_num)⟩
    let a : ℝ := (cosT mm : ℤ) / 1000000000
    let b : ℝ := (sinT mm : ℤ) / 1000000000
    let θ : ℝ := Real.pi * (mm.val : ℝ) / 8
    have hpair : pairC (chiPair ai ri) / 1000000000 = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp only [chiPair, mm, a, b, pairC]; push_cast; ring
    rw [hpair]
    let B : ℂ := ((a - Real.cos θ : ℝ) : ℂ) + ((b - Real.sin θ : ℝ) : ℂ) * Complex.I
    have hdiffB : ‖B‖ ≤ 1 / 20000000 := by
      have hb : ‖B‖ ≤ |a - Real.cos θ| + |b - Real.sin θ| := by
        dsimp only [B]
        exact norm_ofReal_add_ofReal_mul_I_le_e9w4 (a - Real.cos θ) (b - Real.sin θ)
      have h1 : |a - Real.cos θ| ≤ 1 / 40000000 := by
        rw [abs_sub_comm]; exact (trig_table_bound9_e9w4 mm).1
      have h2 : |b - Real.sin θ| ≤ 1 / 40000000 := by
        rw [abs_sub_comm]; exact (trig_table_bound9_e9w4 mm).2
      linarith
    have hunit : ‖((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)‖ = 1 := by
      rw [← Complex.exp_ofReal_mul_I θ, Complex.norm_exp_ofReal_mul_I]
    have hsub : (a : ℂ) + (b : ℂ) * Complex.I =
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) + B := by
      dsimp only [B]; push_cast; ring
    rw [hsub]
    have h := norm_add_le ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) B
    rw [hunit] at h
    linarith [h, hdiffB]
  let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v => (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let powQ : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 3200000000000000
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
    q0
  let E : ℤ := 362880 * (3200000000000000 : ℤ) ^ 9
  let powFormula : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let q := powQ L TT
    let a0 : ℤ × ℤ := ((1000000000 * q.1) / E, (1000000000 * q.2) / E)
    let a2 : ℤ × ℤ := gmul a0 a0
    let a4 : ℤ × ℤ := gmul a2 a2
    let a8 : ℤ × ℤ := gmul a4 a4
    let a16 : ℤ × ℤ := gmul a8 a8
    (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)
  let logTab : Fin 356 → ℤ := ![ 0, 693147180, 1098612287, 1386294360, 1609437910, 1791759467, 1945910147, 2079441540, 2197224575, 2302585090, 2397895270, 2484906647, 2564949355, 2639057327, 2708050198, 2772588720, 2833213341, 2890371755, 2944438976, 2995732270, 3044522434, 3091042450, 3135494213, 3178053827, 3218875822, 3258096535, 3295836863, 3332204507, 3367295827, 3401197378, 3433987201, 3465735900, 3496507558, 3526360521, 3555348058, 3583518935, 3610917909, 3637586156, 3663561642, 3688879450, 3713572063, 3737669614, 3761200112, 3784189630, 3806662486, 3828641393, 3850147598, 3871201007, 3891820294, 3912023002, 3931825629, 3951243715, 3970291910, 3988984043, 4007333181, 4025351687, 4043051264, 4060443007, 4077537440, 4094344558, 4110873860, 4127134381, 4143134723, 4158883080, 4174387265, 4189654738, 4204692615, 4219507701, 4234106500, 4248495238, 4262679873, 4276666115, 4290459437, 4304065089, 4317488109, 4330733336, 4343805417, 4356708822, 4369447848, 4382026630, 4394449150, 4406719243, 4418840603, 4430816794, 4442651252, 4454347292, 4465908114, 4477336810, 4488636365, 4499809666, 4510859502, 4521788573, 4532599489, 4543294778, 4553876887, 4564348187, 4574710974, 4584967474, 4595119846, 4605170182, 4615120512, 4624972809, 4634728984, 4644390895, 4653960346, 4663439090, 4672828830, 4682131223, 4691347878, 4700480361, 4709530197, 4718498867, 4727387814, 4736198444, 4744932124, 4753590187, 4762173930, 4770684620, 4779123489, 4787491738, 4795790541, 4804021040, 4812184351, 4820281561, 4828313733, 4836281903, 4844187082, 4852030260, 4859812399, 4867534445, 4875197318, 4882801918, 4890349123, 4897839795, 4905274773, 4912654881, 4919980921, 4927253680, 4934473928, 4941642418, 4948759885, 4955827053, 4962844625, 4969813295, 4976733737, 4983606617, 4990432582, 4997212269, 5003946301, 5010635289, 5017279832, 5023880516, 5030437916, 5036952597, 5043425112, 5049856002, 5056245800, 5062595028, 5068904197, 5075173810, 5081404360, 5087596330, 5093750196, 5099866423, 5105945469, 5111987783, 5117993807, 5123963974, 5129898710, 5135798432, 5141663552, 5147494472, 5153291590, 5159055294, 5164785969, 5170483990, 5176149728, 5181783545, 5187385801, 5192956846, 5198497026, 5204006682, 5209486148, 5214935753, 5220355820, 5225746669, 5231108612, 5236441958, 5241747010, 5247024067, 5252273423, 5257495367, 5262690184, 5267858154, 5272999554, 5278114654, 5283203724, 5288267026, 5293304820, 5298317362, 5303304903, 5308267692, 5313205974, 5318119989, 5323009974, 5327876164, 5332718788, 5337538075, 5342334247, 5347107526, 5351858128, 5356586270, 5361292161, 5365976010, 5370638023, 5375278403, 5379897349, 5384495058, 5389071725, 5393627541, 5398162697, 5402677377, 5407171766, 5411646047, 5416100397, 5420534994, 5424950013, 5429345624, 5433721999, 5438079304, 5442417706, 5446737367, 5451038449, 5455321110, 5459585509, 5463831800, 5468060136, 5472270669, 5476463547, 5480638918, 5484796929, 5488937721, 5493061438, 5497168220, 5501258206, 5505331531, 5509388332, 5513428741, 5517452891, 5521460913, 5525452934, 5529429083, 5533389484, 5537334262, 5541263540, 5545177440, 5549076079, 5552959579, 5556828056, 5560681625, 5564520402, 5568344498, 5572154027, 5575949098, 5579729820, 5583496303, 5587248653, 5590986975, 5594711374, 5598421953, 5602118815, 5605802061, 5609471790, 5613128101, 5616771092, 5620400860, 5624017501, 5627621108, 5631211776, 5634789598, 5638354664, 5641907065, 5645446892, 5648974233, 5652489175, 5655991805, 5659482210, 5662960475, 5666426683, 5669880917, 5673323262, 5676753797, 5680172603, 5683579762, 5686975351, 5690359449, 5693732133, 5697093481, 5700443568, 5703782469, 5707110259, 5710427012, 5713732800, 5717027696, 5720311771, 5723585096, 5726847742, 5730099777, 5733341271, 5736572292, 5739792907, 5743003182, 5746203185, 5749392980, 5752572633, 5755742208, 5758901768, 5762051377, 5765191097, 5768320990, 5771441118, 5774551540, 5777652318, 5780743510, 5783825177, 5786897376, 5789960165, 5793013603, 5796057745, 5799092649, 5802118370, 5805134963, 5808142484, 5811140987, 5814130526, 5817111154, 5820082925, 5823045890, 5826000102, 5828945612, 5831882472, 5834810732, 5837730442, 5840641652, 5843544411, 5846438770, 5849324774, 5852202474, 5855071917, 5857933149, 5860786218, 5863631170, 5866468051, 5869296908, 5872117784, 5874930725 ]
  have hlogtab_nn : ∀ i : Fin 356, (0 : ℤ) ≤ logTab i := fun i => logTab9_nn_e9w4 i
  have hlogtab_le : ∀ i : Fin 356, logTab i ≤ 6000000000 := fun i => logTab9_le_e9w4 i
  have hlogtab_bd : ∀ i : Fin 356, |Real.log (((i.val + 1 : ℕ) : ℝ)) - (logTab i : ℝ) / 1000000000| ≤ 1 / 50000000 := fun i => logTab9_bound_e9w4 i
  let Tk : Fin 25 → ℤ := fun i => 40431 + 600 * (i.val : ℤ)
  let trTab : Fin 25 → Fin 16 → ℤ × ℤ := ![
    ![(713411479,68202546), (383320376,-112572961), (216324458,-150597737), (110415210,-154109245), (35311885,-145302673), (-21637344,-131319295), (-66791433,-115025300), (-103747685,-97732071), (-134717341,-80091101), (-161146102,-62443258), (-184025680,-44971416), (-204062945,-27773673), (-221777776,-10900859), (-237562598,5623572), (-251720401,21791912), (-264489539,37605920)],
    ![(715384474,69656004), (384691235,-113799051), (217087337,-152294320), (110820428,-155760142), (35532456,-146743309), (-21487119,-132494414), (-66633889,-115920806), (-103528451,-98350822), (-134397055,-80443459), (-160695802,-62542430), (-183423562,-44831538), (-203292273,-27408878), (-220825643,-10324825), (-236418979,6397916), (-250377449,22752383), (-262941060,38741103)],
    ![(717364934,71112789), (386059951,-115021476), (217839326,-153983038), (111210169,-157398875), (35735748,-148168339), (-21354382,-133651413), (-66493061,-116796682), (-103324420,-98949247), (-134090136,-80775377), (-160256740,-62621591), (-182830287,-44672626), (-202528117,-27026470), (-219877658,-9732840), (-235277146,7186177), (-249033872,23724458), (-261389681,39885390)],
    ![(719352547,72572324), (387426291,-116240774), (218580134,-155664340), (111584237,-159025780), (35921479,-149578054), (-21239300,-134790733), (-66369078,-117653175), (-103135727,-99527591), (-133796725,-81087082), (-159828948,-62681076), (-182246106,-44495016), (-201770657,-26626699), (-218933999,-9125316), (-234137246,7987912), (-247689891,24707670), (-259835519,41038202)],
    ![(721347189,74034092), (388789929,-117457500), (219309524,-157338649), (111942378,-160641315), (36089548,-150972853), (-21142085,-135912550), (-66261982,-118490709), (-102962460,-100086122), (-133516755,-81378936), (-159412565,-62721178), (-181671027,-44299014), (-201019934,-26210004), (-217994636,-8502606), (-232999267,8802723), (-246345558,25701613), (-258278755,42199138)],
    ![(723348520,75497624), (390150648,-118672094), (220027258,-159006408), (112284430,-162245787), (36239746,-152353070), (-21062811,-137017248), (-66171944,-119309512), (-102804705,-100625205), (-133250369,-81651226), (-159007596,-62742266), (-181105003,-44084994), (-200275998,-25776724), (-217059743,-7865119), (-231863420,9630197), (-245001023,26705802), (-256719528,43367642)],
    ![(725356397,76962352), (391508174,-119885143), (220733084,-160668082), (112610116,-163839580), (36371917,-153718981), (-21001593,-138105153), (-66099067,-120109901), (-102662500,-101145061), (-132997611,-81904285), (-158614092,-62744623), (-180548219,-43853306), (-199538880,-25327173), (-216129340,-7213220), (-230729749,10469905), (-243656350,27719793), (-255157969,44543295)],
    ![(727370615,78427766), (392862294,-121097064), (221426862,-162324098), (112919350,-165423103), (36485961,-155070973), (-20958594,-139176490), (-66043346,-120892136), (-102535883,-101646062), (-132758484,-82138387), (-158232046,-62728566), (-180000628,-43604187), (-198808641,-24861769), (-215203437,-6547315), (-229598223,11321462), (-242311679,28743179), (-253594194,45725668)],
    ![(729390994,79893339), (394212834,-122308388), (222108276,-163974826), (113211926,-166996716), (36581743,-156409262), (-20933794,-140231598), (-66004865,-121656518), (-102424934,-102128365), (-132533067,-82353819), (-157861483,-62694366), (-179462229,-43338071), (-198085250,-24380795), (-214282136,-5867737), (-228469074,12184493), (-240967037,29775554), (-252028356,46914286)],
    ![(731417297,81358570), (395559505,-123519637), (222777250,-165620778), (113487675,-168560708), (36659106,-157734314), (-20927361,-141270749), (-65983732,-122403336), (-102329662,-102592366), (-132321327,-82550816), (-157502457,-62642340), (-178933005,-43055183), (-197368766,-23884637), (-213365375,-5174865), (-227342174,13058603), (-239622488,30816456), (-250460468,48108702)],
    ![(733449462,82822973), (396902176,-124731210), (223433493,-167262216), (113746478,-170115499), (36717960,-159046292), (-20939338,-142294202), (-65979898,-123132777), (-102250042,-103038287), (-132123222,-82729672), (-157154842,-62572797), (-178412997,-42755889), (-196659114,-23373556), (-212453232,-4469032), (-226217642,13943348), (-238278166,31865512), (-248890701,49308447)],
    ![(735487256,84286090), (398240679,-125943602), (224076909,-168899660), (113988156,-171661324), (36758219,-160345521), (-20969765,-143302253), (-65993416,-123845211), (-102186070,-103466346), (-131938800,-82890733), (-156818725,-62485974), (-177902122,-42440447), (-195956354,-22848006), (-211545628,-3750635), (-225095471,14838456), (-236934052,32922294), (-247319036,50513161)],
    ![(737530559,85747379), (399574774,-127157260), (224707294,-170533441), (114212660,-173198629), (36779821,-161632358), (-21018681,-144295148), (-66024295,-124540839), (-102137783,-103876847), (-131767952,-83034181), (-156493964,-62382205), (-177400397,-42109211), (-195260446,-22308167), (-210642599,-3019965), (-223975642,15743455), (-235590142,33986441), (-245745682,51722322)],
    ![(739579227,87206418), (400904318,-128372672), (225324502,-172163950), (114419770,-174727632), (36782679,-162907004), (-21086161,-145273145), (-66072559,-125219879), (-102105096,-104269991), (-131610712,-83160284), (-156180605,-62261690), (-176907738,-41762418), (-194571291,-21754420), (-209744101,-2277406), (-222858198,16658019), (-234246545,35057532), (-244170550,52935584)],
    ![(741633104,88662701), (402229125,-129590218), (225928390,-173791550), (114609447,-176248706), (36766675,-164169744), (-21172197,-146236516), (-66138146,-125882584), (-102088029,-104646076), (-131466993,-83269316), (-155878542,-62124767), (-176424051,-41400370), (-193888877,-21187088), (-208850130,-1523278), (-221743107,17581831), (-232903177,36135187), (-242593776,54152531)],
    ![(743692111,90115841), (403549099,-130810382), (226518860,-175416625), (114781565,-177762099), (36731839,-165420829), (-21276783,-147185423), (-66221074,-126529215), (-102086500,-105005297), (-131336721,-83361475), (-155587667,-61971658), (-175949368,-41023349), (-193213137,-20606436), (-207960601,-757890), (-220630328,18514463), (-231560136,37218995), (-241015344,55372720)],
    ![(745756124,91565338), (404864059,-132033597), (227095709,-177039473), (114936014,-179268147), (36678044,-166660517), (-21399959,-148120174), (-66321331,-127159916), (-102100477,-105347872), (-131219856,-83437056), (-155307969,-61802611), (-175483527,-40631634), (-192543995,-20012786), (-207075462,18399), (-219519815,19455622), (-230217410,38308632), (-239435353,56595757)],
    ![(747824989,93010739), (406173805,-133260241), (227658823,-178660502), (115072745,-180767131), (36605337,-167889039), (-21541735,-149040928), (-66438853,-127774967), (-102129886,-105673996), (-131116329,-83496223), (-155039348,-61617881), (-175026492,-40225491), (-191881409,-19406414), (-206194699,805321), (-218411588,20404962), (-228874934,39403668), (-237853754,57821290)],
    ![(749898669,94451639), (407478312,-134490737), (228208088,-180280003), (115191676,-182259276), (36513618,-169106673), (-21702069,-149947944), (-66573570,-128374568), (-102174636,-105983978), (-131025980,-83539259), (-154781669,-61417739), (-174578099,-39805161), (-191225237,-18787601), (-205318204,1602520), (-217305580,21362126), (-227532732,40503840), (-236270609,59048902)],
    ![(751977028,95887624), (408777377,-135725458), (228743409,-181898328), (115292738,-183744899), (36402862,-170313611), (-21880962,-150841400), (-66725488,-128958891), (-102234660,-106277881), (-130948813,-83566346), (-154534884,-61202336), (-174138290,-39370920), (-190575402,-18156645), (-204445883,2409742), (-216201722,22326775), (-226190759,41608721), (-234685991,60278203)],
    ![(754059976,97318221), (410070906,-136964829), (229264684,-183515776), (115375830,-185224236), (36273098,-171510092), (-22078358,-151721545), (-66894501,-129528188), (-102309948,-106556041), (-130884625,-83577679), (-154298847,-60972015), (-173707023,-38923043), (-189931842,-17513797), (-203577722,3226686), (-215099965,23298629), (-224849054,42717987), (-233099768,61508882)],
    ![(756147403,98743094), (411358740,-138209223), (229771759,-185132649), (115440915,-186697548), (36124262,-172696278), (-22294274,-152588488), (-67080576,-130082590), (-102400266,-106818535), (-130833367,-83573511), (-154073448,-60726907), (-173284094,-38461711), (-189294434,-16859334), (-202713603,4052995), (-214000242,24277331), (-223507471,43831285), (-231512031,62740491)],
    ![(758239280,100161768), (412640789,-139459017), (230264610,-186749284), (115487913,-188165043), (35956344,-173872429), (-22528608,-153442488), (-67283579,-130622239), (-102505620,-107065635), (-130794923,-83554000), (-153858592,-60467219), (-172869375,-37987192), (-188663055,-16193516), (-201853355,4888481), (-212902466,25262615), (-222166049,44948305), (-229922791,63972750)],
    ![(760335455,101573928), (413916955,-140714516), (230743095,-188365928), (115516827,-189626990), (35769429,-175038697), (-22781401,-154283649), (-67503521,-131147400), (-102625889,-107297441), (-130769170,-83519340), (-153654059,-60193217), (-172462782,-37499678), (-188037584,-15516562), (-200996986,5732784), (-211806610,26254184), (-220824719,46068700), (-228331957,65205237)],
    ![(762435901,102979154), (415187084,-141976182), (231207113,-189982904), (115527544,-191083575), (35563421,-176195302), (-23052542,-155112204), (-67740255,-131658161), (-102760902,-107514167), (-130755949,-83469687), (-153459842,-59905036), (-172064165,-36999457), (-187417921,-14828762), (-200144295,6585671), (-210712567,27251684), (-219483448,47192180), (-226739594,66437695)]
  ]
  let Tr : Fin 25 → Fin 16 → ℤ × ℤ := fun ki ri =>
    let Pfun : Fin 20 → ℤ × ℤ := fun j =>
      powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
        Nat.lt_of_le_of_lt
          (Nat.sub_le_sub_right
            (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
              (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
              (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
          (by norm_num : 356 - 1 < 356)⟩) (Tk ki)
    let C := coefFormula (ri.val + 1) (Tk ki)
    let Pl := powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
      Nat.lt_of_le_of_lt
        (Nat.sub_le_sub_right
          (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
        (by norm_num : 356 - 1 < 356)⟩) (Tk ki)
    let W := gmulS C Pl
    ((∑ j : Fin 20, (Pfun j).1) + W.1, (∑ j : Fin 20, (Pfun j).2) + W.2)
  let AfixLit : Fin 15 → Fin 25 → ℤ × ℤ := fun ai ki =>
    (∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).1,
     ∑ ri : Fin 16, (gmulS (chiPair ai ri) (trTab ki ri)).2)
  let kIdx : Fin 25 := ⟨k, by omega⟩
  have hkIdx : kIdx.val = k := rfl
  have hTk : Tk kIdx = T := by dsimp [Tk, T]
  have hTkabs : |Tk kIdx| ≤ 55000 := by rw [hTk]; exact hTabs
  have hTs_eq : s = 1 / 2 + ((Tk kIdx : ℝ) / 100000 : ℂ) * Complex.I := by
    rw [hs_eq, hTk]
  have hPbound : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hn356 : n ≤ 356),
      ‖Pex n - pairC (powFormula (logTab ⟨n - 1, by omega⟩) (Tk kIdx)) / 1000000000‖ ≤ 1 / 10000000 := by
    intro n hn1 hn356
    have h := pow16_enclosure_q1_e9w4 n hn1 (logTab ⟨n - 1, by omega⟩) (Tk kIdx)
      (by exact hlogtab_nn ⟨n - 1, by omega⟩)
      (by exact hlogtab_le ⟨n - 1, by omega⟩)
      (by intro hn; subst n; rfl)
      (by simpa [Nat.sub_add_cancel hn1] using hlogtab_bd ⟨n - 1, by omega⟩) hTkabs
      (gmul := gmul) (hgmul := rfl) (powQ := powQ) (hpowQ := rfl)
      (E := E) (hE := rfl) (powFormula := powFormula) (hpowFormula := rfl)
      (pairC := pairC) (hpairC := rfl)
    rw [← hTs_eq] at h
    exact h
  have pairC_add_c : ∀ u v : ℤ × ℤ, pairC (u + v) = pairC u + pairC v := by
    intro u v
    change (fun z : ℤ × ℤ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I) (u + v) = _
    apply Complex.ext <;> simp [pairC] <;> ring
  have pairC_sum20_c : ∀ f : Fin 20 → ℤ × ℤ, pairC (∑ j : Fin 20, f j) = ∑ j : Fin 20, pairC (f j) := by
    intro f
    have h : ∀ s : Finset (Fin 20), pairC (∑ j ∈ s, f j) = ∑ j ∈ s, pairC (f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [pairC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairC_add_c, ih]
    simpa using h Finset.univ
  have hline_gen_c : ∀ (P : Fin 20 → ℤ × ℤ) (W : ℤ × ℤ),
      pairC ((∑ j : Fin 20, (P j).1) + W.1, (∑ j : Fin 20, (P j).2) + W.2) / 1000000000 =
        (∑ j : Fin 20, pairC (P j) / 1000000000) + pairC W / 1000000000 := by
    intro P W
    have h1 : ∀ s : Finset (Fin 20), (∑ j ∈ s, P j).1 = ∑ j ∈ s, (P j).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have h2 : ∀ s : Finset (Fin 20), (∑ j ∈ s, P j).2 = ∑ j ∈ s, (P j).2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hsum : (∑ j : Fin 20, P j) = (∑ j : Fin 20, (P j).1, ∑ j : Fin 20, (P j).2) := by
      apply Prod.ext
      · simpa using h1 Finset.univ
      · simpa using h2 Finset.univ
    have hadd : pairC ((∑ j : Fin 20, (P j).1) + W.1, (∑ j : Fin 20, (P j).2) + W.2) =
        pairC (∑ j : Fin 20, P j) + pairC W := by
      change pairC ((∑ j : Fin 20, P j) + W) = _
      exact pairC_add_c (∑ j : Fin 20, P j) W
    rw [hadd, pairC_sum20_c P, add_div, Finset.sum_div]
  have add_sub_cancel_c : ∀ x y : ℂ, x + (y - x) = y := by intro x y; ring
  have split_hlast_c : ∀ A B P Q : ℂ, A * P - B * Q = (A - B) * P + B * (P - Q) := by intro A B P Q; ring
  have split_add_c : ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) := by intro a b c d; ring
  have split_chi2_c : ∀ (chi c A T D : ℂ), chi * A - D = (chi - c) * A + c * (A - T) + (c * T - D) := by intro chi c A T D; ring
  have add_add_sub_cancel_c : ∀ x y z : ℂ, x + y - (x + z) = y - z := by intro x y z; ring
  have norm_add3_c : ∀ (x y z : ℂ) (a b c : ℝ),
      ‖x‖ ≤ a → ‖y‖ ≤ b → ‖z‖ ≤ c → ‖x + y + z‖ ≤ a + b + c := by
    intro x y z a b c hx hy hz
    calc ‖x + y + z‖ = ‖(x + y) + z‖ := rfl
      _ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := by linarith [norm_add_le x y]
      _ ≤ (a + b) + c := by linarith [hx, hy, hz]
  have hTex_mid : ∀ ri : Fin 16,
      ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) *
          ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340)) -
        pairC (gmulS (chiPair aIdx ri) (trTab kIdx ri)) / 1000000000‖ ≤ 123 / 20000000 := by
    intro ri
    let Tex : ℂ := (∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340)
    let B : ℂ := (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) + (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)
    let Tapp : ℂ := pairC (trTab kIdx ri) / 1000000000
    let chiQ : ℂ := pairC (chiPair aIdx ri) / 1000000000
    let D : ℂ := pairC (gmulS (chiPair aIdx ri) (trTab kIdx ri)) / 1000000000
    change ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex - D‖ ≤ 123 / 20000000
    have hPQ : ∀ j : Fin 20, ‖Pex (ri.val + 1 + 17 * j.val) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)‖ ≤ 1 / 10000000 := by
      intro j
      have h := pow16_enclosure_q1_e9w4 (ri.val + 1 + 17 * j.val) (by omega) (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)
        (by exact hlogtab_nn ⟨(ri.val + 1 + 17 * j.val) - 1, by omega⟩)
        (by exact hlogtab_le ⟨(ri.val + 1 + 17 * j.val) - 1, by omega⟩)
        (by intro hn
            have h0 : (⟨(ri.val + 1 + 17 * j.val) - 1, by omega⟩ : Fin 356) = ⟨0, by norm_num⟩ := by
              apply Fin.ext; simp only [Fin.val_mk]; omega
            rw [h0]; rfl)
        (by
            have hb := hlogtab_bd ⟨(ri.val + 1 + 17 * j.val) - 1, by omega⟩
            have hidx : (((⟨(ri.val + 1 + 17 * j.val) - 1, by omega⟩ : Fin 356)).val + 1) = ri.val + 1 + 17 * j.val := by
              simp only [Fin.val_mk]; omega
            simpa only [hidx] using hb) hTkabs
        (gmul := gmul) (hgmul := rfl) (powQ := powQ) (hpowQ := rfl)
        (E := E) (hE := rfl) (powFormula := powFormula) (hpowFormula := rfl)
        (pairC := pairC) (hpairC := rfl)
      rw [← hTs_eq] at h
      exact h
    let F : Fin 20 → ℂ := fun j => Pex (ri.val + 1 + 17 * j.val) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)
    have hF : ∀ j : Fin 20, ‖F j‖ ≤ 1 / 10000000 := fun j => hPQ j
    have hTexSum : ‖(∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) - (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000))‖ ≤ 1 / 500000 := by
      have hsum : ‖∑ j : Fin 20, F j‖ ≤ 1 / 500000 := by
        calc ‖∑ j : Fin 20, F j‖ ≤ ∑ j : Fin 20, ‖F j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 20, (1 / 10000000) := Finset.sum_le_sum (fun j _ => hF j)
          _ ≤ 1 / 500000 := by norm_num
      simpa only [F, Finset.sum_sub_distrib] using hsum
    have hCoeff := hCoefBound (ri.val + 1) (by omega) (by omega) (Tk kIdx)
    have hCoeffQ : ‖pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000 - Cex (ri.val + 1)‖ ≤ 1 / 500000 := by
      rw [norm_sub_rev]
      simpa only [Cex, sT, hTs_eq] using hCoeff
    have hCoeffC : ‖Cex (ri.val + 1) - pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000‖ ≤ 1 / 500000 := by
      rw [norm_sub_rev]; exact hCoeffQ
    have hBig : ‖Pex (ri.val + 1 + 340 : ℕ)‖ ≤ 1 / 18 := hPnormBig (ri.val + 1 + 340) (Nat.le_add_left 324 (ri.val + 17))
    have hPowQ : ‖Pex (ri.val + 1 + 340 : ℕ) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)‖ ≤ 1 / 10000000 := by
      have h := pow16_enclosure_q1_e9w4 (ri.val + 1 + 340) (by omega) (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)
        (by exact hlogtab_nn ⟨(ri.val + 1 + 340) - 1, by omega⟩)
        (by exact hlogtab_le ⟨(ri.val + 1 + 340) - 1, by omega⟩)
        (by intro hn; omega)
        (by
            have hb := hlogtab_bd ⟨(ri.val + 1 + 340) - 1, by omega⟩
            have hidx : (((⟨(ri.val + 1 + 340) - 1, by omega⟩ : Fin 356)).val + 1) = ri.val + 1 + 340 := by
              simp only [Fin.val_mk]; omega
            simpa only [hidx] using hb) hTkabs
        (gmul := gmul) (hgmul := rfl) (powQ := powQ) (hpowQ := rfl)
        (E := E) (hE := rfl) (powFormula := powFormula) (hpowFormula := rfl)
        (pairC := pairC) (hpairC := rfl)
      rw [← hTs_eq] at h
      exact h
    have hCq : ‖pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000‖ ≤ 35 + 1 / 500000 := by
      have h := norm_add_le (Cex (ri.val + 1)) (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000 - Cex (ri.val + 1))
      have heq : Cex (ri.val + 1) + (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000 - Cex (ri.val + 1)) =
          pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000 := add_sub_cancel_c _ _
      rw [heq] at h
      exact h.trans (add_le_add (hCnorm (ri.val + 1) (by omega) (by omega)) hCoeffQ)
    have hlast : ‖Cex (ri.val + 1) * Pex (ri.val + 1 + 340 : ℕ) -
        (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)‖ ≤ 37 / 10000000 := by
      have hsplit : Cex (ri.val + 1) * Pex (ri.val + 1 + 340 : ℕ) -
          (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000) =
          (Cex (ri.val + 1) - pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * Pex (ri.val + 1 + 340 : ℕ) +
          (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (Pex (ri.val + 1 + 340 : ℕ) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) :=
        split_hlast_c _ _ _ _
      rw [hsplit]
      have ht1 : ‖(Cex (ri.val + 1) - pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * Pex (ri.val + 1 + 340 : ℕ)‖ ≤ (1 / 500000) * (1 / 18) := by
        rw [norm_mul]; exact mul_le_mul hCoeffC hBig (norm_nonneg _) (by norm_num)
      have ht2 : ‖(pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (Pex (ri.val + 1 + 340 : ℕ) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000))‖ ≤ (35 + 1 / 500000) * (1 / 10000000) := by
        rw [norm_mul]; exact mul_le_mul hCq hPowQ (norm_nonneg _) (by norm_num)
      have ht := norm_add_le
        ((Cex (ri.val + 1) - pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * Pex (ri.val + 1 + 340 : ℕ))
        ((pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (Pex (ri.val + 1 + 340 : ℕ) - (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)))
      have hn : (1 / 500000 : ℝ) * (1 / 18) + (35 + 1 / 500000) * (1 / 10000000) ≤ 37 / 10000000 := by norm_num
      linarith
    have hTexMid : ‖Tex - B‖ ≤ 57 / 10000000 := by
      have hsplit : Tex - B =
          ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) - (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000))) +
          (Cex (ri.val + 1) * Pex (ri.val + 1 + 340 : ℕ) -
            (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) := by
        dsimp only [Tex, B]; exact split_add_c _ _ _ _
      rw [hsplit]
      have ht := norm_add_le
        ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) - (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)))
        (Cex (ri.val + 1) * Pex (ri.val + 1 + 340 : ℕ) -
            (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) * (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000))
      have hn : (1 / 500000 : ℝ) + 37 / 10000000 = 57 / 10000000 := by norm_num
      linarith
    have hTappB : ‖B - Tapp‖ ≤ 1 / 500000000 := by
      have hTrEq : ∀ ki : Fin 25, ∀ ri : Fin 16, Tr ki ri = trTab ki ri := by
        intro ki
        fin_cases ki
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel

      have hline : pairC (trTab kIdx ri) / 1000000000 =
          (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) +
          (pairC (gmulS (coefFormula (ri.val + 1) (Tk kIdx)) (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx))) / 1000000000) := by
        rw [← hTrEq kIdx ri]
        dsimp only [Tr]
        exact hline_gen_c _ _
      rw [show Tapp = pairC (trTab kIdx ri) / 1000000000 from rfl, hline]
      have hBline : B = (∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) +
          (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) *
            (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000) := rfl
      rw [hBline]
      have hEq : ((∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) +
          (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) *
            (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) -
          ((∑ j : Fin 20, (pairC (powFormula (logTab ⟨(ri.val + 1 + 17 * j.val) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt))
                  (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ j.isLt)))
                  (by norm_num : 16 + 17 * 19 ≤ 356)) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000)) +
            pairC (gmulS (coefFormula (ri.val + 1) (Tk kIdx)) (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx))) / 1000000000) =
          (pairC (coefFormula (ri.val + 1) (Tk kIdx)) / 1000000000) *
            (pairC (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx)) / 1000000000) -
            pairC (gmulS (coefFormula (ri.val + 1) (Tk kIdx)) (powFormula (logTab ⟨(ri.val + 1 + 340) - 1,
            Nat.lt_of_le_of_lt
              (Nat.sub_le_sub_right
                (Nat.add_le_add_right (Nat.succ_le_succ (Nat.lt_succ_iff.mp ri.isLt)) 340) 1)
              (by norm_num : 356 - 1 < 356)⟩) (Tk kIdx))) / 1000000000 := add_add_sub_cancel_c _ _ _
      rw [hEq, norm_sub_rev]
      exact hgmulS_err _ _
    have hTexTapp : ‖Tex - Tapp‖ ≤ 571 / 100000000 := by
      have h := norm_sub_le_norm_sub_add_norm_sub Tex B Tapp
      linarith [h, hTexMid, hTappB]
    have houter : ‖D - chiQ * Tapp‖ ≤ 1 / 500000000 := by
      simpa only [D, chiQ, Tapp] using hgmulS_err _ _
    have hTexNorm : ‖Tex‖ ≤ 8 := by simpa only [Tex] using hTex_norm ri
    have hchiNorm : ‖chiQ‖ ≤ 1 + 1 / 20000000 := by simpa only [chiQ] using hchiQ_norm aIdx ri
    have hsplit : χ (((ri.val + 1 : ℕ) : ZMod 17)) * Tex - D =
        (χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex + chiQ * (Tex - Tapp) + (chiQ * Tapp - D) :=
      split_chi2_c _ _ _ _ _
    rw [hsplit]
    have htr1 : ‖(χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ) * Tex‖ ≤ (1 / 20000000) * 8 := by
      have hc : ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) - chiQ‖ ≤ 1 / 20000000 := by simpa only [chiQ] using hchi_bound ri
      rw [norm_mul]; exact mul_le_mul hc hTexNorm (norm_nonneg _) (by norm_num)
    have htr2 : ‖chiQ * (Tex - Tapp)‖ ≤ (1 + 1 / 20000000) * (571 / 100000000) := by
      rw [norm_mul]; exact mul_le_mul hchiNorm hTexTapp (norm_nonneg _) (by norm_num)
    have htr3 : ‖chiQ * Tapp - D‖ ≤ (1 + 1 / 20000000) * (1 / 500000000) := by
      rw [norm_sub_rev]
      exact houter.trans (by norm_num)
    have hsum3 := norm_add3_c _ _ _ _ _ _ htr1 htr2 htr3
    refine hsum3.trans ?_
    norm_num
  let Aex : ℂ := ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) *
    ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340))
  let Aini : ℂ := pairC (AfixLit aIdx kIdx) / 1000000000
  have hpairC_re (u : ℤ × ℤ) : (pairC u / 1000000000).re = (u.1 : ℝ) / 1000000000 := by
    dsimp only [pairC]; simp
  have hpairC_im (u : ℤ × ℤ) : (pairC u / 1000000000).im = (u.2 : ℝ) / 1000000000 := by
    dsimp only [pairC]; simp
  have hAfix_ge : (10875000 / 1000000000 : ℝ) ≤ ‖Aini‖ := by
    have hcheck : ∀ ai : Fin 15, ∀ ki : Fin 25, (10875000 : ℤ) ^ 2 ≤ (AfixLit ai ki).1 ^ 2 + (AfixLit ai ki).2 ^ 2 := by decide +kernel
    have hsqQ := hcheck aIdx kIdx
    have hsqR : ((10875000 / 1000000000 : ℝ) ^ 2) ≤ ‖Aini‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hAiniRe : Aini.re = ((AfixLit aIdx kIdx).1 : ℝ) / 1000000000 := by
        dsimp only [Aini]; rw [hpairC_re (AfixLit aIdx kIdx)]
      have hAiniIm : Aini.im = ((AfixLit aIdx kIdx).2 : ℝ) / 1000000000 := by
        dsimp only [Aini]; rw [hpairC_im (AfixLit aIdx kIdx)]
      rw [hAiniRe, hAiniIm]
      have hQ : ((10875000 : ℤ)^2 : ℝ) ≤ (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) := by exact_mod_cast hsqQ
      have hQ2 : (10875000 : ℝ)^2 ≤ ((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2 := by simpa using hQ
      have hdiv : ((AfixLit aIdx kIdx).1 : ℝ) / 1000000000 * (((AfixLit aIdx kIdx).1 : ℝ) / 1000000000) +
          ((AfixLit aIdx kIdx).2 : ℝ) / 1000000000 * (((AfixLit aIdx kIdx).2 : ℝ) / 1000000000) =
          (((AfixLit aIdx kIdx).1 : ℝ)^2 + ((AfixLit aIdx kIdx).2 : ℝ)^2) / (1000000000:ℝ)^2 := by ring
      rw [hdiv]
      have hden : (0:ℝ) < (1000000000:ℝ)^2 := by norm_num
      rw [le_div_iff₀ hden]
      have hsq24 : (10875000 / 1000000000 : ℝ)^2 * (1000000000:ℝ)^2 = (10875000:ℝ)^2 := by norm_num
      linarith [hQ2, hsq24]
    have hpos : (0 : ℝ) ≤ ‖Aini‖ := norm_nonneg _
    have h := Real.le_sqrt_of_sq_le hsqR
    rw [Real.sqrt_sq hpos] at h
    linarith [h]
  have hAapprox : ‖Aex - Aini‖ ≤ 1 / 10000 := by
    have hAini_eq : Aini = ∑ ri : Fin 16, pairC (gmulS (chiPair aIdx ri) (trTab kIdx ri)) / 1000000000 := by
      dsimp only [Aini, AfixLit]
      apply Complex.ext
      · simp [pairC, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.re_sum, Finset.sum_div]
      · simp [pairC, Complex.div_im, Complex.add_im, Complex.sub_im, Complex.im_sum, Finset.sum_div]
    rw [hAini_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ ri : Fin 16, (χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340)) - pairC (gmulS (chiPair aIdx ri) (trTab kIdx ri)) / 1000000000)‖
        ≤ ∑ ri : Fin 16, ‖χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((∑ j : Fin 20, Pex (ri.val + 1 + 17 * j.val)) + Cex (ri.val + 1) * Pex (ri.val + 1 + 340)) - pairC (gmulS (chiPair aIdx ri) (trTab kIdx ri)) / 1000000000‖ := norm_sum_le _ _
      _ ≤ ∑ _ri : Fin 16, (123 / 20000000) := Finset.sum_le_sum (fun ri _ => hTex_mid ri)
      _ = 16 * (123 / 20000000) := by simp
      _ ≤ 1 / 10000 := by norm_num
  have hAex_ge : (10875000 / 1000000000 - 1 / 10000 : ℝ) ≤ ‖Aex‖ := by
    have h := norm_sub_norm_le Aini Aex
    rw [norm_sub_rev] at h
    linarith [h, hAfix_ge, hAapprox]
  let AEM : ℂ := (17 : ℂ) ^ (-s) * ∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) *
        (((∑ n ∈ Finset.range 20, ((n : ℂ) + (aa : ℂ) / 17) ^ (-s)) +
          ((20 : ℂ) + (aa : ℂ) / 17) ^ (1 - s) / (s - 1) +
          ((20 : ℂ) + (aa : ℂ) / 17) ^ (-s) / 2 +
          (s * ((20 : ℂ) + (aa : ℂ) / 17) ^ (-s - 1) / 12)))
  have hAEM_eq : AEM = Aex := by
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    let body : ℕ → ℂ := fun a =>
        ((∑ n ∈ Finset.range 20, ((n : ℂ) + (a : ℂ) / 17) ^ (-s)) +
          ((20 : ℂ) + (a : ℂ) / 17) ^ (1 - s) / (s - 1) +
          ((20 : ℂ) + (a : ℂ) / 17) ^ (-s) / 2 +
          (s * ((20 : ℂ) + (a : ℂ) / 17) ^ (-s - 1) / 12))
    have hsum17 : (∑ aa ∈ Finset.Icc 1 17, χ (((aa : ℕ) : ZMod 17)) * body aa) =
        ∑ ri : Fin 16, χ (((ri.val + 1 : ℕ) : ZMod 17)) * body (ri.val + 1) := by
      rw [sum_Icc1_eq_sum_range_gen_e9w4 (f := fun aa : ℕ => χ (((aa : ℕ) : ZMod 17)) * body aa) 17]
      rw [Finset.sum_range_succ]
      have hlast : χ ((((16 + 1 : ℕ)) : ZMod 17)) = 0 := by simpa using hchi17
      rw [hlast, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => χ (((j + 1 : ℕ) : ZMod 17)) * body (j + 1)) 16]
    have hterm_eq : ∀ r : ℕ, 1 ≤ r → r ≤ 16 →
        (17 : ℂ) ^ (-s) * ((∑ n ∈ Finset.range 20, ((n : ℂ) + (r : ℂ) / 17) ^ (-s)) +
          ((20 : ℂ) + (r : ℂ) / 17) ^ (1 - s) / (s - 1) +
          ((20 : ℂ) + (r : ℂ) / 17) ^ (-s) / 2 +
          (s * ((20 : ℂ) + (r : ℂ) / 17) ^ (-s - 1) / 12)) =
        (∑ j : Fin 20, ((r + 17 * j.val : ℕ) : ℂ) ^ (-s)) + Cex r * ((r + 340 : ℕ) : ℂ) ^ (-s) := by
      intro r hr1 hr16
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have h17pos : (0 : ℝ) < 17 := by norm_num
      have h17C : (17 : ℂ) ≠ 0 := by norm_num
      have hR17C : ((r + 17 : ℕ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < ((r + 17 : ℕ) : ℝ) := by positivity
        exact_mod_cast (ne_of_gt this)
      have hR340C : ((r + 340 : ℕ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < ((r + 340 : ℕ) : ℝ) := by positivity
        exact_mod_cast (ne_of_gt this)
      have h17nz : (17 : ℂ) ^ (-s) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]; exact Or.inl h17C
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        rw [Complex.sub_re, Complex.one_re, hsre] at hre
        norm_num at hre
      have hmul : ∀ n : ℕ, (17 : ℂ) ^ (-s) * (((n : ℂ) + (r : ℂ) / 17) ^ (-s)) = ((17 * n + r : ℕ) : ℂ) ^ (-s) := by
        intro n
        have hbase : (n : ℂ) + (r : ℂ) / 17 = (((17 * n + r : ℕ) : ℂ) / 17) := by push_cast; field_simp
        rw [hbase]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((17 * n + r : ℕ) : ℝ)) (b := (17 : ℝ)) (by positivity) (by norm_num) (-s)
        have hdiv' : ((((17 * n + r : ℕ) : ℂ)) / 17) ^ (-s) = (((17 * n + r : ℕ) : ℂ) ^ (-s)) / ((17 : ℂ) ^ (-s)) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have hPsum : (17 : ℂ) ^ (-s) * (∑ n ∈ Finset.range 20, ((n : ℂ) + (r : ℂ) / 17) ^ (-s)) =
          ∑ j : Fin 20, ((r + 17 * j.val : ℕ) : ℂ) ^ (-s) := by
        rw [Finset.mul_sum]
        trans (∑ n ∈ Finset.range 20, ((r + 17 * n : ℕ) : ℂ) ^ (-s))
        · apply Finset.sum_congr rfl
          intro n _
          simpa [Nat.add_comm] using hmul n
        · rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ((r + 17 * j : ℕ) : ℂ) ^ (-s)) 20]
      have hbase2 : ((20 : ℂ) + (r : ℂ) / 17) = (((r + 340 : ℕ) : ℂ) / 17) := by push_cast; field_simp; ring
      have h2 : (17 : ℂ) ^ (-s) * (((20 : ℂ) + (r : ℂ) / 17) ^ (1 - s) / (s - 1)) =
          (((r + 340 : ℕ) : ℂ) / (17 * (s - 1))) * (((r + 340 : ℕ) : ℂ) ^ (-s)) := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r + 340 : ℕ) : ℝ)) (b := (17 : ℝ)) (by positivity) (by norm_num) (1 - s)
        have hdiv' : ((((r + 340 : ℕ) : ℂ) / 17) ^ (1 - s)) = (((r + 340 : ℕ) : ℂ) ^ (1 - s)) / ((17 : ℂ) ^ (1 - s)) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r + 340 : ℕ) : ℂ)) ^ (1 - s) = (((r + 340 : ℕ) : ℂ)) * (((r + 340 : ℕ) : ℂ) ^ (-s)) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hR340C, Complex.cpow_one]
        have h17split : (17 : ℂ) ^ (1 - s) = 17 * (17 : ℂ) ^ (-s) := by
          rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hs1] <;> ring
      have h3 : (17 : ℂ) ^ (-s) * ((((20 : ℂ) + (r : ℂ) / 17) ^ (-s)) / 2) = (((r + 340 : ℕ) : ℂ) ^ (-s)) / 2 := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r + 340 : ℕ) : ℝ)) (b := (17 : ℝ)) (by positivity) (by norm_num) (-s)
        have hdiv' : ((((r + 340 : ℕ) : ℂ) / 17) ^ (-s)) = (((r + 340 : ℕ) : ℂ) ^ (-s)) / ((17 : ℂ) ^ (-s)) := by simpa using hdiv
        rw [hdiv']
        field_simp [h17nz] <;> ring
      have h4 : (17 : ℂ) ^ (-s) * (s * ((20 : ℂ) + (r : ℂ) / 17) ^ (-s - 1) / 12) =
          17 * s * ((r + 340 : ℕ) : ℂ) ^ (-s) / (12 * ((r + 340 : ℕ) : ℂ)) := by
        rw [hbase2]
        have hdiv := Complex.div_cpow_ofReal_nonneg (a := ((r + 340 : ℕ) : ℝ)) (b := (17 : ℝ)) (by positivity) (by norm_num) (-s - 1)
        have hdiv' : ((((r + 340 : ℕ) : ℂ) / 17) ^ (-s - 1)) = (((r + 340 : ℕ) : ℂ) ^ (-s - 1)) / ((17 : ℂ) ^ (-s - 1)) := by simpa using hdiv
        rw [hdiv']
        have hRsplit : (((r + 340 : ℕ) : ℂ)) ^ (-s - 1) = (((r + 340 : ℕ) : ℂ) ^ (-s)) / (((r + 340 : ℕ) : ℂ)) := by
          rw [show (-s - 1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 hR340C, Complex.cpow_one]
        have h17split : (17 : ℂ) ^ (-s - 1) = (17 : ℂ) ^ (-s) / 17 := by
          rw [show (-s - 1 : ℂ) = (-s) - 1 by ring, Complex.cpow_sub (-s) 1 h17C, Complex.cpow_one]
        rw [hRsplit, h17split]
        field_simp [h17nz, h17C, hR340C] <;> ring
      calc (17 : ℂ) ^ (-s) * ((∑ n ∈ Finset.range 20, ((n : ℂ) + (r : ℂ) / 17) ^ (-s)) +
            ((20 : ℂ) + (r : ℂ) / 17) ^ (1 - s) / (s - 1) +
            ((20 : ℂ) + (r : ℂ) / 17) ^ (-s) / 2 +
            (s * ((20 : ℂ) + (r : ℂ) / 17) ^ (-s - 1) / 12))
          = (17 : ℂ) ^ (-s) * (∑ n ∈ Finset.range 20, ((n : ℂ) + (r : ℂ) / 17) ^ (-s)) +
            (17 : ℂ) ^ (-s) * (((20 : ℂ) + (r : ℂ) / 17) ^ (1 - s) / (s - 1)) +
            (17 : ℂ) ^ (-s) * (((20 : ℂ) + (r : ℂ) / 17) ^ (-s) / 2) +
            (17 : ℂ) ^ (-s) * (s * ((20 : ℂ) + (r : ℂ) / 17) ^ (-s - 1) / 12) := by ring
        _ = (∑ j : Fin 20, ((r + 17 * j.val : ℕ) : ℂ) ^ (-s)) +
            (((r + 340 : ℕ) : ℂ) / (17 * (s - 1))) * (((r + 340 : ℕ) : ℂ) ^ (-s)) +
            (((r + 340 : ℕ) : ℂ) ^ (-s)) / 2 +
            17 * s * (((r + 340 : ℕ) : ℂ) ^ (-s)) / (12 * ((r + 340 : ℕ) : ℂ)) := by rw [hPsum, h2, h3, h4]
        _ = (∑ j : Fin 20, ((r + 17 * j.val : ℕ) : ℂ) ^ (-s)) + Cex r * (((r + 340 : ℕ) : ℂ) ^ (-s)) := by
          dsimp only [Cex]
          have hRcast : (340 + (r : ℂ)) = ((r + 340 : ℕ) : ℂ) := by push_cast; ring
          rw [hRcast]
          ring
    dsimp only [AEM, Aex]
    rw [hsum17, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ri _
    have h := hterm_eq (ri.val + 1) (by omega) (by omega)
    calc (17 : ℂ) ^ (-s) * (χ (((ri.val + 1 : ℕ) : ZMod 17)) * body (ri.val + 1))
        = χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((17 : ℂ) ^ (-s) * body (ri.val + 1)) := by ring
      _ = χ (((ri.val + 1 : ℕ) : ZMod 17)) * ((∑ j : Fin 20, ((ri.val + 1 + 17 * j.val : ℕ) : ℂ) ^ (-s)) + Cex (ri.val + 1) * ((ri.val + 1 + 340 : ℕ) : ℂ) ^ (-s)) := by rw [h]
  have hEbound : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤ 2737 / 988800 := by
    have h := LeanLab.HelfgottMajor.Feed1127HurwitzEM2.LFunction_EM2_bound_of_hurwitz (q := 17) χ (s := s)
      (by rw [hsre]; norm_num)
      (by intro h; have := congrArg Complex.re h; rw [Complex.one_re, hsre] at this; norm_num at this) 20
    have hformula : ‖DirichletCharacter.LFunction χ s - AEM‖ ≤
        ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-s.re) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-s.re - 1)) / (s.re + 1) := by
      simpa [AEM] using h
    refine hformula.trans ?_
    rw [hsre]
    have hchi17 : χ (((17 : ℕ) : ZMod 17)) = 0 := by
      have h17 : ((17 : ℕ) : ZMod 17) = 0 := ZMod.natCast_self 17
      rw [h17]
      haveI : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
      exact MulChar.map_zero χ
    have hsum_le : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤ 1725 / 10000 := by
      have hsplit : (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) =
          (∑ aa ∈ Finset.Icc 1 16, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) := by
        have h17c : χ (((16 + 1 : ℕ) : ZMod 17)) = 0 := by simpa using hchi17
        have hf17 : ‖χ (((16 + 1 : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (((16 + 1 : ℕ)) : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) = 0 := by rw [h17c]; simp
        rw [Finset.sum_Icc_succ_top (a := 1) (b := 16) (by norm_num : 1 ≤ 16 + 1)]
        rw [hf17, add_zero]
      rw [hsplit]
      refine (Finset.sum_le_sum (fun aa haa => ?_)).trans sum16_bound_N20_e9w4
      have h1 := DirichletCharacter.norm_le_one χ (((aa : ℕ) : ZMod 17))
      have h2 : (0 : ℝ) ≤ ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by positivity
      calc ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)
          ≤ 1 * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := mul_le_mul_of_nonneg_right h1 h2
        _ = ((20 : ℝ) + (aa : ℝ) / 17) ^ (-((3 : ℝ) / 2)) := by rw [one_mul]; congr 1; norm_num
    have h17rpow : (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 / 412 := by
      have hsqrt : (412 / 100 : ℝ) ≤ Real.sqrt 17 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsqpos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
      have hinv : (1 : ℝ) / Real.sqrt 17 ≤ 1 / (412 / 100) := one_div_le_one_div_of_le (by norm_num) hsqrt
      have heq : (17 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 17 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      rw [heq]; norm_num at hinv ⊢; linarith
    have hcoef1 : ‖s‖ * ‖s + 1‖ / 12 ≤ (119 / 100) / 12 := by
      apply div_le_div_of_nonneg_right hsp (by norm_num)
    have hden : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [hden]
    have hstep1 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((119 / 100) / 12) * (100 / 412) := by
      exact mul_le_mul hcoef1 h17rpow (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hstep2 : ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) ≤
        ((119 / 100) / 12) * (100 / 412) * (1725 / 10000) := by
      have hpossum : (0 : ℝ) ≤ ∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1) := by
        apply Finset.sum_nonneg; intro aa _; positivity
      exact mul_le_mul hstep1 hsum_le hpossum (by positivity)
    calc ‖s‖ * ‖s + 1‖ / 12 * (17 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ aa ∈ Finset.Icc 1 17, ‖χ (((aa : ℕ) : ZMod 17))‖ * ((20 : ℝ) + (aa : ℝ) / 17) ^ (-(1 / 2 : ℝ) - 1)) / (3 / 2)
        ≤ (((119 / 100) / 12) * (100 / 412) * (1725 / 10000)) / (3 / 2) := by
          apply div_le_div_of_nonneg_right hstep2 (by norm_num)
      _ = 2737 / 988800 := by norm_num
  have hLfinal : (10875000 / 1000000000 : ℝ) - 1 / 10000 - 2737 / 988800 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    have h := norm_sub_norm_le Aex (DirichletCharacter.LFunction χ s)
    rw [norm_sub_rev] at h
    have hb := hEbound
    rw [hAEM_eq] at hb
    linarith [h, hb, hAex_ge]
  have hgoal : (8 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
    linarith [hLfinal]
  exact hgoal
end LeanLab.HelfgottMajor.B1129S3_czh