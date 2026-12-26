import LeanLab.HelfgottMajor.SPLIT_seventeen_right_rectangle_bound_F9917
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17M_r8k2d
open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17
namespace LeanLab.HelfgottMajor.B1129S3_czh

private theorem gen17_h5n8 :
    ∀ x : (ZMod 17)ˣ, ∃ k : Fin 16,
      (ZMod.unitOfCoprime 3 (by norm_num)) ^ (k : ℕ) = x := by decide

private theorem nat17_zero_h5n8 : ((17:ℕ) : ZMod 17) = 0 := by decide

private theorem kmap_pow_h5n8 :
    ∀ a : ℕ, 1 ≤ a → a ≤ 16 →
      ((a:ℕ) : ZMod 17) = (3 : ZMod 17) ^ ((fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) a) := by
  intro a ha1 ha16
  interval_cases a <;> decide


private theorem rpow_neg_two_le_of_le_h5n8 (b : ℕ) (hb : 1 ≤ b) (u : ℚ) (hu : 0 < u)
    (h : 1 ≤ (u:ℝ) * (b:ℝ)^2) : ((b:ℝ)) ^ ((-2:ℝ)) ≤ (u:ℝ) := by
  have hbpos : (0:ℝ) < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb2pos : 0 < (b:ℝ)^2 := pow_pos hbpos 2
  have hpow : ((b:ℝ)) ^ ((-2:ℝ)) = (((b:ℝ)^2))⁻¹ := by
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg hbpos.le]
    simp [Real.rpow_ofNat]
  rw [hpow]
  have h1 : (1:ℝ) ≤ (u:ℝ) * (b:ℝ)^2 := h
  have := div_le_div_of_nonneg_right h1 hb2pos.le
  rw [one_div] at this
  have h2 : ((u:ℝ) * (b:ℝ)^2) / (b:ℝ)^2 = (u:ℝ) := by field_simp [hb2pos.ne']
  rwa [h2] at this

private theorem y_facts_h5n8 :
    let y : ℂ := Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    y ≠ 1 ∧ y ≠ 0 ∧ ‖y‖ = 1 ∧
    |y.re - ((-7071067:ℝ)/10000000)| ≤ 1/1000000 ∧
    |y.im - ((7071068:ℝ)/10000000)| ≤ 1/1000000 := by
  intro y
  have hyre : y.re = Real.cos (3 * Real.pi / 4) := by
    show (Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)).re = _
    exact Complex.exp_ofReal_mul_I_re _
  have hyim : y.im = Real.sin (3 * Real.pi / 4) := by
    show (Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)).im = _
    exact Complex.exp_ofReal_mul_I_im _
  have hreneg : y.re < 0 := by
    rw [hyre]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have himnonneg : 0 ≤ y.im := by
    rw [hyim]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hyne1 : y ≠ 1 := by
    intro hy1
    have h1 : y.re = 1 := by rw [hy1]; simp
    linarith
  have hy0 : y ≠ 0 := Complex.exp_ne_zero _
  have hync : ‖y‖ = 1 := by simp [y, Complex.norm_exp]
  have hy2 : y^2 = -Complex.I := by
    have h1 : y^2 = Complex.exp ((2:ℕ) * ((((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))) := by
      show (Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))^2 = _
      rw [← Complex.exp_nat_mul]
    rw [h1]
    have harg : (2:ℕ) * ((((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        ((Real.pi : ℂ) * Complex.I) + ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  have hre2sub : y.re^2 - y.im^2 = 0 := by
    have h := (complex_sq_re_im_r8k2d y).1
    have hre2 : (y^2).re = 0 := by rw [hy2]; simp
    rw [h] at hre2; exact hre2
  have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
  have hre2 : y.re^2 = 1/2 := by linarith
  have him2 : y.im^2 = 1/2 := by linarith
  have hreclose : |y.re - ((-7071067:ℝ)/10000000)| ≤ 1/1000000 := by
    exact sqrt2_half_close_neg_lo_r8k2d y.re (le_of_lt hreneg) hre2
  have himclose : |y.im - ((7071068:ℝ)/10000000)| ≤ 1/1000000 := by
    have hyim2 : y.im^2 = 1/2 := him2
    exact sqrt2_half_close_hi_r8k2d y.im himnonneg hyim2
  exact ⟨hyne1, hy0, hync, hreclose, himclose⟩


private theorem exists_chi_row7_h5n8 :
    ∃ χ : DirichletCharacter ℂ 17, χ.IsPrimitive ∧
      let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
      let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
      ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let y : ℂ := Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  obtain ⟨hyne1, hy0, hync, hreclose, himclose⟩ := y_facts_h5n8
  let ζ : ℂˣ := Units.mk0 y hy0
  have hcard : Fintype.card (ZMod 17)ˣ = 16 := by
    rw [Fintype.card_units, ZMod.card]
  have hζ : ζ ∈ rootsOfUnity (Fintype.card (ZMod 17)ˣ) ℂ := by
    rw [hcard, Complex.mem_rootsOfUnity]
    refine ⟨6, by norm_num, ?_⟩
    have hcoe : (ζ : ℂ) = y := rfl
    rw [hcoe]
    show Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((6 : ℂ) / 16)) =
      Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  let g : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  have hg : ∀ x : (ZMod 17)ˣ, x ∈ Subgroup.zpowers g := by
    intro x
    rw [Subgroup.mem_zpowers_iff]
    obtain ⟨k, hk⟩ := gen17_h5n8 x
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    exact hk
  let χ : DirichletCharacter ℂ 17 := MulChar.ofRootOfUnity hζ hg
  have hχ3 : χ (3 : ZMod 17) = y := by
    have hspec := MulChar.ofRootOfUnity_spec hζ hg
    have hgval : ((g : (ZMod 17)ˣ) : ZMod 17) = (3 : ZMod 17) := by
      simp [g, ZMod.coe_unitOfCoprime]
    have hzval : ((ζ : ℂˣ) : ℂ) = y := rfl
    rw [← hgval, ← hzval]
    exact hspec
  have hχne1 : χ ≠ 1 := by
    intro heq
    have h1 : χ (3 : ZMod 17) = 1 := by
      rw [heq]
      exact MulChar.one_apply (by
        refine ⟨ZMod.unitOfCoprime 3 (by norm_num), ?_⟩
        simp [ZMod.coe_unitOfCoprime])
    rw [hχ3] at h1
    exact hyne1 h1
  have hχprim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : χ.conductor ∣ 17 := DirichletCharacter.conductor_dvd_level χ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvd with h1 | h17
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχne1
    · exact h17
  refine ⟨χ, hχprim, ?_⟩
  intro TC w
  have hval : ∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ ((fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) a)) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    by_cases h17 : a = 17
    · subst h17
      simp
      change χ ((17:ℕ) : ZMod 17) = 0
      rw [nat17_zero_h5n8, MulChar.map_zero]
    · have ha16 : a ≤ 16 := by omega
      rw [if_neg h17]
      have := kmap_pow_h5n8 a ha1 ha16
      rw [this, map_pow, hχ3]
  have hbase := base_norm_r8k2d ⟨6, by decide⟩
  have hv : ‖y - TC (w 3)‖ ≤ 2 / 1000000 := by
    have hdef : TC (w 3) = ((((-7071067:ℝ)/10000000) : ℝ) : ℂ) + ((((7071068:ℝ)/10000000) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TC, w] <;> norm_num
    rw [hdef]
    exact close_norm_r8k2d y _ _ hreclose himclose
  have hrow := row_bound_from_close_r8k2d χ ⟨6, by decide⟩ y hval hv hbase (le_of_eq hync)
  exact hrow

theorem not_seventeen_right_rect_upper_right_F9917_om7d :
    ¬ (type_of% @seventeen_right_rect_upper_right_F9917_om7d) := by
  intro hleaf
  obtain ⟨χ, hχprim, hrow_raw⟩ := exists_chi_row7_h5n8
  let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
  let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then ((((1:ℚ)/(1)), ((0:ℚ)/(1)))) else if n = 2 then (((91728437:ℚ)/(1000000000)), ((-245756849:ℚ)/(500000000))) else if n = 3 then (((-195418257:ℚ)/(1000000000)), ((-270042117:ℚ)/(1000000000))) else if n = 4 then (((-58292923:ℚ)/(250000000)), ((-90171607:ℚ)/(1000000000))) else if n = 5 then (((-199402957:ℚ)/(1000000000)), ((3088251:ℚ)/(200000000))) else if n = 6 then (((-75327433:ℚ)/(500000000)), ((7128023:ℚ)/(100000000))) else if n = 7 then (((-104504773:ℚ)/(1000000000)), ((48700363:ℚ)/(500000000))) else if n = 8 then (((-65709083:ℚ)/(1000000000)), ((53167909:ℚ)/(500000000))) else if n = 9 then (((-34734463:ℚ)/(1000000000)), ((2110847:ℚ)/(20000000))) else if n = 10 then (((-10701341:ℚ)/(1000000000)), ((99425721:ℚ)/(1000000000))) else if n = 11 then (((302927:ℚ)/(40000000)), ((90593069:ℚ)/(1000000000))) else if n = 12 then (((10607939:ℚ)/(500000000)), ((80587381:ℚ)/(1000000000))) else if n = 13 then (((31191173:ℚ)/(1000000000)), ((1757887:ℚ)/(25000000))) else if n = 14 then (((299123:ℚ)/(7812500)), ((942187:ℚ)/(15625000))) else if n = 15 then (((43136779:ℚ)/(1000000000)), ((5082971:ℚ)/(100000000))) else if n = 16 then (((11559533:ℚ)/(250000000)), ((42050949:ℚ)/(1000000000))) else if n = 17 then (((47985723:ℚ)/(1000000000)), ((6804633:ℚ)/(200000000))) else if n = 18 then (((48689389:ℚ)/(1000000000)), ((26753711:ℚ)/(1000000000))) else if n = 19 then (((379631:ℚ)/(7812500)), ((101097:ℚ)/(5000000))) else if n = 20 then (((2992969:ℚ)/(62500000)), ((3595007:ℚ)/(250000000))) else if n = 21 then (((23362227:ℚ)/(500000000)), ((4593407:ℚ)/(500000000))) else if n = 22 then (((22611213:ℚ)/(500000000)), ((917529:ℚ)/(200000000))) else if n = 23 then (((43475011:ℚ)/(1000000000)), ((132571:ℚ)/(250000000))) else if n = 24 then (((41555917:ℚ)/(1000000000)), ((-3035739:ℚ)/(1000000000))) else if n = 25 then (((19761561:ℚ)/(500000000)), ((-3079033:ℚ)/(500000000))) else if n = 26 then (((4677769:ℚ)/(125000000)), ((-2220241:ℚ)/(250000000))) else if n = 27 then (((110277:ℚ)/(3125000)), ((-11245137:ℚ)/(1000000000))) else if n = 28 then (((33150347:ℚ)/(1000000000)), ((-13287733:ℚ)/(1000000000))) else if n = 29 then (((6205753:ℚ)/(200000000)), ((-752123:ℚ)/(50000000))) else if n = 30 then (((28940381:ℚ)/(1000000000)), ((-8269897:ℚ)/(500000000))) else if n = 31 then (((5379537:ℚ)/(200000000)), ((-8903603:ℚ)/(500000000))) else if n = 32 then (((24909979:ℚ)/(1000000000)), ((-3773883:ℚ)/(200000000))) else if n = 33 then (((1436501:ℚ)/(62500000)), ((-9874311:ℚ)/(500000000))) else if n = 34 then (((4224903:ℚ)/(200000000)), ((-4092951:ℚ)/(200000000))) else if n = 35 then (((19334579:ℚ)/(1000000000)), ((-10517843:ℚ)/(500000000))) else if n = 36 then (((17616023:ℚ)/(1000000000)), ((-10738717:ℚ)/(500000000))) else if n = 37 then (((15969649:ℚ)/(1000000000)), ((-10902179:ℚ)/(500000000))) else if n = 38 then (((14395457:ℚ)/(1000000000)), ((-5507331:ℚ)/(250000000))) else if n = 39 then (((12892821:ℚ)/(1000000000)), ((-11081933:ℚ)/(500000000))) else if n = 40 then (((11460631:ℚ)/(1000000000)), ((-4443663:ℚ)/(200000000))) else if n = 41 then (((5048707:ℚ)/(500000000)), ((-11100967:ℚ)/(500000000))) else if n = 42 then (((8801409:ℚ)/(1000000000)), ((-11061513:ℚ)/(500000000))) else if n = 43 then (((946333:ℚ)/(125000000)), ((-10994517:ℚ)/(500000000))) else if n = 44 then (((1600769:ℚ)/(250000000)), ((-21806633:ℚ)/(1000000000))) else if n = 45 then (((105929:ℚ)/(20000000)), ((-21581809:ℚ)/(1000000000))) else if n = 46 then (((4248539:ℚ)/(1000000000)), ((-2131993:ℚ)/(100000000))) else if n = 47 then (((651413:ℚ)/(200000000)), ((-21025813:ℚ)/(1000000000))) else if n = 48 then (((2319753:ℚ)/(1000000000)), ((-828151:ℚ)/(40000000))) else if n = 49 then (((717173:ℚ)/(500000000)), ((-2035769:ℚ)/(100000000))) else if n = 50 then (((598621:ℚ)/(1000000000)), ((-19991033:ℚ)/(1000000000))) else if n = 51 then (((-94799:ℚ)/(500000000)), ((-19606921:ℚ)/(1000000000))) else if n = 52 then (((-932439:ℚ)/(1000000000)), ((-3841629:ℚ)/(200000000))) else if n = 53 then (((-1631963:ℚ)/(1000000000)), ((-18797209:ℚ)/(1000000000))) else if n = 54 then (((-2290167:ℚ)/(1000000000)), ((-4594089:ℚ)/(250000000))) else if n = 55 then (((-581797:ℚ)/(200000000)), ((-8973797:ℚ)/(500000000))) else if n = 56 then (((-1745137:ℚ)/(500000000)), ((-218909:ℚ)/(12500000))) else if n = 57 then (((-161433:ℚ)/(40000000)), ((-853667:ℚ)/(50000000))) else if n = 58 then (((-1136839:ℚ)/(250000000)), ((-16630891:ℚ)/(1000000000))) else if n = 59 then (((-1256629:ℚ)/(250000000)), ((-16186653:ℚ)/(1000000000))) else if n = 60 then (((-5474881:ℚ)/(1000000000)), ((-15741769:ℚ)/(1000000000))) else if n = 61 then (((-5893963:ℚ)/(1000000000)), ((-3059451:ℚ)/(200000000))) else if n = 62 then (((-1257041:ℚ)/(200000000)), ((-7427007:ℚ)/(500000000))) else if n = 63 then (((-6649987:ℚ)/(1000000000)), ((-14412847:ℚ)/(1000000000))) else if n = 64 then (((-55917:ℚ)/(8000000)), ((-13974463:ℚ)/(1000000000))) else if n = 65 then (((-3652687:ℚ)/(500000000)), ((-13539489:ℚ)/(1000000000))) else if n = 66 then (((-7598433:ℚ)/(1000000000)), ((-6554237:ℚ)/(500000000))) else if n = 67 then (((-3934971:ℚ)/(500000000)), ((-6340951:ℚ)/(500000000))) else if n = 68 then (((-253781:ℚ)/(31250000)), ((-6130097:ℚ)/(500000000))) else (((0:ℚ)/(1)), ((0:ℚ)/(1)))
  let sq : ℚ × ℚ := ((((1:ℚ))), (((2:ℚ))))
  let s : ℂ := TC sq
  have hrow : ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
    intro a ha
    exact hrow_raw a ha
  have hsre : s.re = (1 : ℝ) := by simp [s, TC, sq]
  have hsim : s.im = (2 : ℝ) := by simp [s, TC, sq]
  have hsrepos : 0 < s.re := by norm_num [hsre]
  have hsrehalf : 1/2 ≤ s.re := by norm_num [hsre]
  have hsre1 : s.re ≤ 1 := by norm_num [hsre]
  have hsimhalf : 1/2 ≤ s.im := by norm_num [hsim]
  have hsim2 : s.im ≤ 2 := by norm_num [hsim]
  have hsne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim] at this
    norm_num at this
  let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2)
  let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2)
  let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
  let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2)
  let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
  let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w)
  let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|
  let Rq : ℕ → ℚ × ℚ := fun a => let M := 3*17 + a; let inv := gdiv (1,0) (gsub sq (1,0));
    gadd (gadd (gscale ((M : ℚ)/(17 : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale ((17 : ℚ)/(12 * (M : ℚ))) sq)
  let A0 := (Finset.Icc 1 17).sum fun a => gmul (w a)
    (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
  have hcert : ((A0.1)^2 + (A0.2)^2 ≥ (((21:ℚ)/10))^2) ∧
      ((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) ≤ (64:ℚ)) := by
    decide +kernel
  have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 68 →
      ‖(n : ℂ)^(-s) - TC (B n)‖ ≤ 1/50000 := by
    intro n hn2 hn68
    have h := base_chain_approx32_r8k2d n hn2 hn68 (((1:ℚ))) (((2:ℚ)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
      (by interval_cases n <;> decide +kernel)
    have hexp : -(((((1:ℚ)) : ℚ) : ℂ) + ((((2:ℚ)) : ℚ) : ℂ) * Complex.I) = -s := by
      simp only [s, TC, sq]
    rw [hexp] at h
    simpa [TC] using h
  have hB_all : ∀ b : ℕ, 1 ≤ b → b ≤ 68 → ‖(b : ℂ)^(-s) - TC (B b)‖ ≤ 1/50000 := by
    intro b hb1 hb68
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · subst h1
      have hpow1 : (((1:ℕ)):ℂ)^(-s) = 1 := by simp
      have hTB1 : TC (B 1) = 1 := by
        have hb1v : B 1 = ((1:ℚ),(0:ℚ)) := by decide +kernel
        rw [hb1v]; simp [TC]
      rw [hpow1, hTB1]; norm_num
    · exact hB b (by omega) hb68
  have hRq : ∀ a : ℕ, TC (Rq a) =
      (((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s - 1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))) := by
    intro a
    have hx : ((((((1:ℚ)) : ℚ) : ℂ) + ((((2:ℚ)) : ℚ) : ℂ) * Complex.I) - 1 ≠ 0) := by
      intro hzero
      have h := congrArg Complex.im hzero
      simp [sq] at h
    have hspec := Rcoef_spec_r8k2d 17 (by norm_num) (((1:ℚ))) (((2:ℚ))) hx a 0
    simp only [if_true] at hspec
    convert hspec using 1
    simp only [TC, sq, s]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  let Tactual : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s))) +
    (((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))
  let Tappr : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => TC (B (17*n+a))) +
    TC (B (51+a)) * TC (Rq a)
  let mainχ : ℂ := (Finset.Icc 1 17).sum (fun a : ℕ => χ a * Tactual a)
  let mainw : ℂ := (Finset.Icc 1 17).sum (fun a => TC (w a) * Tactual a)
  let approx : ℂ := (Finset.Icc 1 17).sum (fun a => TC (w a) * Tappr a)
  have hsumR : (Finset.Icc 1 17).sum (fun a : ℕ => ((gabs1 (Rq a) : ℚ) : ℝ)) =
      (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) := by
    push_cast; rfl
  have hcard17 : (Finset.Icc 1 17).card = 17 := by decide
  have hwnorm : ∀ a ∈ Finset.Icc 1 17, ‖TC (w a)‖ ≤ 1 := by
    intro a ha
    obtain ⟨ha1,ha17⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;>
      (apply norm_le_one_of_sq_le_r8k2d
       rw [Complex.sq_norm, Complex.normSq_apply]
       simp [TC, w]
       try norm_num)
  have hBerr : ‖mainw - approx‖ ≤ (115:ℝ)/50000 := by
    have hsub : mainw - approx =
        (Finset.Icc 1 17).sum (fun a => TC (w a) * (Tactual a - Tappr a)) := by
      dsimp only [mainw, approx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_; intro a ha; ring
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : ℕ, a ∈ Finset.Icc 1 17 →
        ‖TC (w a) * (Tactual a - Tappr a)‖ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
      intro a ha
      obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
      have hRqa := hRq a
      have hsplit : Tactual a - Tappr a =
          ((Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))) +
          ((((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)) := by
        dsimp only [Tactual, Tappr]
        rw [hRqa]
        simp only [Finset.sum_sub_distrib]
        ring
      have hTdiff : ‖Tactual a - Tappr a‖ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
        rw [hsplit]
        have hsum : ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))‖ ≤ (3:ℝ)/50000 := by
          refine (norm_sum_le _ _).trans ?_
          have hterm' : ∀ n ∈ Finset.range 3, ‖(((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a)))‖ ≤ (1:ℝ)/50000 := by
            intro n hn
            have hn3 : n < 3 := Finset.mem_range.mp hn
            exact hB_all (17*n+a) (by omega) (by omega)
          calc (Finset.range 3).sum (fun n => ‖(((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a)))‖)
              ≤ (Finset.range 3).sum (fun _ => (1:ℝ)/50000) := Finset.sum_le_sum hterm'
            _ = (3:ℝ)/50000 := by norm_num
        have hpole : ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
          rw [norm_mul]
          have h1 : ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a)))‖ ≤ (1:ℝ)/50000 :=
            hB_all (51+a) (by omega) (by omega)
          have h2 : ‖TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
            simpa [TC, gabs1] using TC_norm_le_gabs1_r8k2d (Rq a)
          calc ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a)))‖ * ‖TC (Rq a)‖
              ≤ (1:ℝ)/50000 * ((gabs1 (Rq a) : ℚ) : ℝ) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
            _ = ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by ring
        calc ‖((Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))) +
              ((((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a))‖
            ≤ ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))‖ +
              ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)‖ := norm_add_le _ _
          _ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := add_le_add hsum hpole
      rw [norm_mul]
      have hw := hwnorm a ha
      calc ‖TC (w a)‖ * ‖Tactual a - Tappr a‖
          ≤ 1 * ((3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000) :=
            mul_le_mul hw hTdiff (norm_nonneg _) (by norm_num)
        _ = (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := one_mul _
    calc (Finset.Icc 1 17).sum (fun a : ℕ => ‖TC (w a) * (Tactual a - Tappr a)‖)
        ≤ (Finset.Icc 1 17).sum (fun a : ℕ => (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000) :=
          Finset.sum_le_sum hterm
      _ = (17:ℝ) * ((3:ℝ)/50000) + (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)/50000 := by
          rw [Finset.sum_add_distrib]
          have hc : (Finset.Icc 1 17).sum (fun _ : ℕ => (3:ℝ)/50000) = 17 * ((3:ℝ)/50000) := by
            rw [Finset.sum_const, hcard17]; norm_num
          have hg : (Finset.Icc 1 17).sum (fun a : ℕ => ((gabs1 (Rq a) : ℚ) : ℝ)/50000)
              = (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)/50000 := by
            rw [← Finset.sum_div, hsumR]
          rw [hc, hg]
      _ ≤ (17:ℝ) * ((3:ℝ)/50000) + (64:ℝ)/50000 := by
          have hc2 : (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) ≤ (64:ℝ) := by
            exact_mod_cast hcert.2
          linarith
      _ = (115:ℝ)/50000 := by norm_num
  have hTactual_norm : ∀ a ∈ Finset.Icc 1 17,
      ‖Tactual a‖ ≤ (3:ℝ) + ((gabs1 (Rq a) : ℚ) : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    have hRqa := hRq a
    have hpow : ∀ b : ℕ, 1 ≤ b → ‖((b:ℕ):ℂ)^(-s)‖ ≤ (1:ℝ) := by
      intro b hb
      exact nat_cpow_norm_le_one_r8k2d b hb s (le_of_lt hsrepos)
    have hsum : ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s)))‖ ≤ (3:ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.range 3, ‖(((17*n+a:ℕ):ℂ)^(-s))‖ ≤ (1:ℝ) := by
        intro n hn
        have hn3 : n < 3 := Finset.mem_range.mp hn
        exact hpow (17*n+a) (by omega)
      calc (Finset.range 3).sum (fun n => ‖(((17*n+a:ℕ):ℂ)^(-s))‖)
          ≤ (Finset.range 3).sum (fun _ => (1:ℝ)) := Finset.sum_le_sum hterm
        _ = 3 := by norm_num
    have hpole : ‖(((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖
        ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
      rw [← hRqa, norm_mul]
      have h1 := hpow (51+a) (by omega)
      have h2 : ‖TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
        simpa [TC, gabs1] using TC_norm_le_gabs1_r8k2d (Rq a)
      calc ‖(((3*17+a:ℕ):ℂ)^(-s))‖ * ‖TC (Rq a)‖
          ≤ 1 * ((gabs1 (Rq a) : ℚ) : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = ((gabs1 (Rq a) : ℚ) : ℝ) := one_mul _
    calc ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s))) +
          (((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖
        ≤ ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s)))‖ +
          ‖(((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖ := norm_add_le _ _
      _ ≤ 3 + ((gabs1 (Rq a) : ℚ) : ℝ) := add_le_add hsum hpole
  have hwerr : ‖mainχ - mainw‖ ≤ (115:ℝ)/25000 := by
    have hsub : mainχ - mainw =
        (Finset.Icc 1 17).sum (fun a : ℕ => (χ a - TC (w a)) * Tactual a) := by
      dsimp only [mainχ, mainw]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha
      ring
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : ℕ, a ∈ Finset.Icc 1 17 →
        ‖(χ a - TC (w a)) * Tactual a‖ ≤ (1:ℝ)/25000 * (3 + ((gabs1 (Rq a) : ℚ) : ℝ)) := by
      intro a ha
      rw [norm_mul]
      have h1 : ‖χ a - TC (w a)‖ ≤ (1:ℝ)/25000 := by
        rw [norm_sub_rev]
        exact hrow a ha
      have h2 := hTactual_norm a ha
      exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum_eq : (Finset.Icc 1 17).sum
        (fun a : ℕ => (1:ℝ)/25000 * (3 + ((gabs1 (Rq a) : ℚ) : ℝ)))
        = (1:ℝ)/25000 * ((17:ℝ)*3 + (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, hsumR]
      have hc : (Finset.Icc 1 17).sum (fun _ : ℕ => (3:ℝ)) = (17:ℝ)*3 := by
        rw [Finset.sum_const, hcard17]; norm_num
      rw [hc]
    rw [hsum_eq]
    have hc2 : (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) ≤ (64:ℝ) := by
      exact_mod_cast hcert.2
    nlinarith
  have hA0_eq : TC A0 = approx := by
    have hleft : TC A0 = (Finset.Icc 1 17).sum (fun a : ℕ =>
        TC (gmul (w a)
          (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))))) := by
      dsimp only [A0, TC]
      rw [pair_sum_toC_r8k2d]
    rw [hleft]
    dsimp only [approx, Tappr]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have h1 : TC (gmul (w a)
        (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))))
        = TC (w a) * TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))) := by
      simpa only [TC, gmul] using pair_mul_toC_r8k2d (w a)
        (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
    have hX : TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
        = (Finset.range 3).sum (fun n => TC (B (17*n+a))) + TC (B (51+a)) * TC (Rq a) := by
      have e1 : TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
          = TC (gadd (gadd (B a) (B (17+a))) (B (34+a))) + TC (gmul (B (51+a)) (Rq a)) := by
        simpa only [TC, gadd] using pair_add_toC_r8k2d
          (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))
      have e2 : TC (gmul (B (51+a)) (Rq a)) = TC (B (51+a)) * TC (Rq a) := by
        simpa only [TC, gmul] using pair_mul_toC_r8k2d (B (51+a)) (Rq a)
      have e3 : TC (gadd (gadd (B a) (B (17+a))) (B (34+a)))
          = TC (B a) + TC (B (17+a)) + TC (B (34+a)) := by
        have e31 : TC (gadd (gadd (B a) (B (17+a))) (B (34+a)))
            = TC (gadd (B a) (B (17+a))) + TC (B (34+a)) := by
          simpa only [TC, gadd] using pair_add_toC_r8k2d (gadd (B a) (B (17+a))) (B (34+a))
        have e32 : TC (gadd (B a) (B (17+a))) = TC (B a) + TC (B (17+a)) := by
          simpa only [TC, gadd] using pair_add_toC_r8k2d (B a) (B (17+a))
        rw [e31, e32]
      rw [e1, e2, e3]
      have es : (Finset.range 3).sum (fun n => TC (B (17*n+a)))
          = TC (B a) + TC (B (17+a)) + TC (B (34+a)) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num
      rw [es]
    rw [h1, hX]
  have hnormA0 : (21:ℝ)/10 ≤ ‖TC A0‖ := by
    have hcast1 : (((((21:ℚ)/10))^2 : ℚ) : ℝ) ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := by
      exact_mod_cast hcert.1
    have hcast2 : ((21:ℝ)/10)^2 ≤ ‖TC A0‖^2 := by
      calc ((21:ℝ)/10)^2 = (((((21:ℚ)/10))^2 : ℚ) : ℝ) := by push_cast; ring
        _ ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := hcast1
        _ = ‖TC A0‖^2 := by rw [TC_norm_sq_r8k2d A0]
    by_contra hlt
    push_neg at hlt
    have hpos : 0 ≤ ‖TC A0‖ := norm_nonneg _
    have hsq : ‖TC A0‖^2 < ((21:ℝ)/10)^2 := by nlinarith
    linarith
  have happrox_low : (21:ℝ)/10 ≤ ‖approx‖ := by
    rw [← hA0_eq]; exact hnormA0
  have hmain_low : ‖mainχ‖ ≥ (21:ℝ)/10 - (115:ℝ)/50000 - (115:ℝ)/25000 := by
    have htri1 : ‖approx‖ ≤ ‖mainw‖ + ‖mainw - approx‖ := by
      calc ‖approx‖ = ‖mainw - (mainw - approx)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have htri2 : ‖mainw‖ ≤ ‖mainχ‖ + ‖mainχ - mainw‖ := by
      calc ‖mainw‖ = ‖mainχ - (mainχ - mainw)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [happrox_low, hBerr, hwerr, htri1, htri2]
  have hRbound : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
      ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1) ≤ (32:ℝ)/1000 := by
    have hnorm_s : ‖s‖ ≤ (224:ℝ)/100 := by
      have hsq : ‖s‖^2 ≤ ((224:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]; norm_num
      nlinarith [norm_nonneg s]
    have hnorm_s1 : ‖s + 1‖ ≤ (283:ℝ)/100 := by
      have hsq : ‖s + 1‖^2 ≤ ((283:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
        rw [hsre, hsim]; norm_num
      nlinarith [norm_nonneg (s + 1)]
    have hsum_le : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) ≤ (17:ℝ) * ((7:ℝ)/1000) := by
      have hprod := q_rpow_sum_eq_r8k2d (q := 17) χ s.re
      have hprod' : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))
          = (17:ℝ) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))) := by
        simpa using hprod
      rw [hprod']
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc (Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))
          ≤ (Finset.Icc 1 17).sum (fun a : ℕ => ((3*17+a:ℕ):ℝ)^(-s.re-1)) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            have hχle : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            have hpos : (0:ℝ) ≤ ((3*17+a:ℕ):ℝ)^(-s.re-1) := Real.rpow_nonneg (by positivity) _
            calc ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1)
                ≤ 1 * ((3*17+a:ℕ):ℝ)^(-s.re-1) := mul_le_mul_of_nonneg_right hχle hpos
              _ = ((3*17+a:ℕ):ℝ)^(-s.re-1) := one_mul _
        _ = (Finset.Icc 1 17).sum (fun a : ℕ => ((51+a:ℕ):ℝ)^(-2:ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            have hexp : -s.re - 1 = (-2:ℝ) := by rw [hsre]; norm_num
            rw [show 3*17+a = 51+a by norm_num, hexp]
        _ ≤ (Finset.Icc 1 17).sum (fun _ : ℕ => (1:ℝ)/2500) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have hb : 1 ≤ 51 + a := by omega
            have hu : (0:ℚ) < (1:ℚ)/2500 := by norm_num
            have hcond : 1 ≤ ((((1:ℚ)/2500 : ℚ) : ℝ)) * ((51+a:ℕ):ℝ)^2 := by
              have hcast : ((((1:ℚ)/2500 : ℚ) : ℝ)) = (1:ℝ)/2500 := by norm_num
              rw [hcast]
              have hbge : (52:ℝ) ≤ ((51+a:ℕ):ℝ) := by exact_mod_cast (by omega : 52 ≤ 51+a)
              have hb2 : (52:ℝ)^2 ≤ ((51+a:ℕ):ℝ)^2 :=
                pow_le_pow_left₀ (by norm_num) hbge 2
              nlinarith
            have hres := rpow_neg_two_le_of_le_h5n8 (51+a) hb ((1:ℚ)/2500) hu hcond
            have hEq : ((((1:ℚ)/2500 : ℚ) : ℝ)) = (1:ℝ)/2500 := by norm_num
            rwa [hEq] at hres
        _ = (17:ℝ) * ((1:ℝ)/2500) := by
            rw [Finset.sum_const, hcard17]
            norm_num
        _ ≤ (7:ℝ)/1000 := by norm_num
    have hfac : ‖s‖ * ‖s + 1‖ / 12 ≤ ((224:ℝ)/100)*((283:ℝ)/100)/12 := by
      have hm : ‖s‖ * ‖s + 1‖ ≤ ((224:ℝ)/100)*((283:ℝ)/100) :=
        mul_le_mul hnorm_s hnorm_s1 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right hm (by norm_num)
    have hre1 : s.re + 1 = (2:ℝ) := by rw [hsre]; norm_num
    have hmain_eq : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
        ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1)
        = (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / (s.re+1) := by ring
    have hsum_le' : (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / (s.re+1)
        ≤ (((224:ℝ)/100)*((283:ℝ)/100)/12) * ((17:ℝ) * ((7:ℝ)/1000)) / (2:ℝ) := by
      rw [hre1]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul hfac hsum_le (by positivity) (by norm_num)
    rw [hmain_eq]
    calc (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / (s.re+1)
        ≤ (((224:ℝ)/100)*((283:ℝ)/100)/12) * ((17:ℝ) * ((7:ℝ)/1000)) / (2:ℝ) := hsum_le'
      _ ≤ (32:ℝ)/1000 := by norm_num

  have hEM := LFunction_sub_Tactual_bound_r8k2d (q := 17) χ hsrepos hsne1
  have hEM' : ‖DirichletCharacter.LFunction χ s - mainχ‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
        ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1) := by
    simpa [mainχ, Tactual] using hEM
  have hLgt : 2 < ‖DirichletCharacter.LFunction χ s‖ := by
    have htri : ‖mainχ‖ ≤ ‖DirichletCharacter.LFunction χ s‖ +
        ‖DirichletCharacter.LFunction χ s - mainχ‖ := by
      calc ‖mainχ‖ = ‖DirichletCharacter.LFunction χ s - (DirichletCharacter.LFunction χ s - mainχ)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [hmain_low, hRbound, hEM', htri]
  have hsre_ge1 : 1 ≤ s.re := by norm_num [hsre]
  have hsre_le : s.re ≤ 3/2 := by norm_num [hsre]
  have hbound := hleaf χ hχprim rfl s hsre_ge1 hsre_le hsimhalf hsim2
  linarith [hbound, hLgt]
end LeanLab.HelfgottMajor.B1129S3_czh
