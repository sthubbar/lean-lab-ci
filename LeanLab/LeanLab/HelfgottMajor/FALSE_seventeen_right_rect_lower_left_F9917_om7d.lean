import LeanLab.HelfgottMajor.SPLIT_seventeen_right_rectangle_bound_F9917
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17M_r8k2d
open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17
namespace LeanLab.HelfgottMajor.B1129S3_czh

private theorem gen17_g7p3 :
    ∀ x : (ZMod 17)ˣ, ∃ k : Fin 16,
      (ZMod.unitOfCoprime 3 (by norm_num)) ^ (k : ℕ) = x := by decide

private theorem nat17_zero_g7p3 : ((17:ℕ) : ZMod 17) = 0 := by decide

private theorem kmap_pow_g7p3 :
    ∀ a : ℕ, 1 ≤ a → a ≤ 16 →
      ((a:ℕ) : ZMod 17) = (3 : ZMod 17) ^ ((fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) a) := by
  intro a ha1 ha16
  interval_cases a <;> decide


private theorem rpow_neg_two_le_of_le_g7p3 (b : ℕ) (hb : 1 ≤ b) (u : ℚ) (hu : 0 < u)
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

private theorem y_facts_g7p3 :
    let y : ℂ := Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    y ≠ 1 ∧ y ≠ 0 ∧ ‖y‖ = 1 ∧
    |y.re - ((-9238795:ℝ)/10000000)| ≤ 1/1000000 ∧
    |y.im - ((-3826834:ℝ)/10000000)| ≤ 1/1000000 := by
  intro y
  have hyre : y.re = Real.cos (9 * Real.pi / 8) := by
    show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)).re = _
    exact Complex.exp_ofReal_mul_I_re _
  have hyim : y.im = Real.sin (9 * Real.pi / 8) := by
    show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)).im = _
    exact Complex.exp_ofReal_mul_I_im _
  have hreneg : y.re < 0 := by
    rw [hyre]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have himneg : y.im < 0 := by
    rw [hyim]
    have h : (9 * Real.pi / 8 : ℝ) = Real.pi / 8 + Real.pi := by ring
    rw [h, Real.sin_add_pi]
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hyne1 : y ≠ 1 := by
    intro hy1
    have h1 : y.re = 1 := by rw [hy1]; simp
    linarith
  have hy0 : y ≠ 0 := Complex.exp_ne_zero _
  have hync : ‖y‖ = 1 := by simp [y, Complex.norm_exp]
  have hy4 : y^4 = Complex.I := by
    have h1 : y^4 = Complex.exp ((4:ℕ) * ((((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I))) := by
      show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I))^4 = _
      rw [← Complex.exp_nat_mul]
    rw [h1]
    have harg : (4:ℕ) * ((((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)) =
        ((2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    have h4 : Complex.exp ((2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      rw [show (2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (2:ℕ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
      norm_num
    rw [harg, Complex.exp_add, h4, Complex.exp_pi_div_two_mul_I]
    ring
  have hre4zero : (y^4).re = 0 := by rw [hy4]; simp
  have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by
    rw [← re_pow_four_r8k2d y]; exact hre4zero
  have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_r8k2d y hync
  have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
    linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
  have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
    linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
  have hre2gt : 1/2 < y.re^2 := by
    rw [hyre]
    have h9 : 9 * Real.pi / 8 = Real.pi - (-(Real.pi / 8)) := by ring
    rw [h9, Real.cos_pi_sub, Real.cos_neg]
    have hcos : √2/2 < Real.cos (Real.pi / 8) := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 8) (y := Real.pi / 4)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.cos_pi_div_four] at this
    have hsq : (√2/2)^2 < (Real.cos (Real.pi / 8))^2 := by
      have hpos : 0 < √2/2 := by positivity
      nlinarith [hcos]
    have e1 : (-Real.cos (Real.pi / 8))^2 = (Real.cos (Real.pi / 8))^2 := by ring
    have e2 : (√2/2)^2 = (1:ℝ)/2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [e1]; linarith
  have him2le : y.im^2 ≤ 1/2 := by
    rw [hyim]
    have h9 : 9 * Real.pi / 8 = Real.pi - (-(Real.pi / 8)) := by ring
    rw [h9, Real.sin_pi_sub, Real.sin_neg]
    have hpos8 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlt : Real.sin (Real.pi / 8) < √2/2 := by
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.sin_pi_div_four] at this
    have e2 : (√2/2)^2 = (1:ℝ)/2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    have hsq : (Real.sin (Real.pi / 8))^2 < (√2/2)^2 := by nlinarith [hpos8, hlt]
    have eneg : (-Real.sin (Real.pi / 8))^2 = (Real.sin (Real.pi / 8))^2 := by ring
    rw [eneg]; linarith
  have hreclose : |y.re - ((-9238795:ℝ)/10000000)| ≤ 1/1000000 := by
    rcases quartic_root_close_neg_r8k2d y.re (le_of_lt hreneg) hpoly_x with ⟨hsmall, hcl⟩ | ⟨hlarge, hcl⟩
    · exfalso; linarith
    · exact hcl
  have himclose : |y.im - ((-3826834:ℝ)/10000000)| ≤ 1/1000000 := by
    rcases quartic_root_close_neg_r8k2d y.im (le_of_lt himneg) hpoly_z with ⟨hsmall, hcl⟩ | ⟨hlarge, hcl⟩
    · exact hcl
    · exfalso; linarith
  exact ⟨hyne1, hy0, hync, hreclose, himclose⟩


private theorem exists_chi_row7_g7p3 :
    ∃ χ : DirichletCharacter ℂ 17, χ.IsPrimitive ∧
      let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
      let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
      ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let y : ℂ := Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
  obtain ⟨hyne1, hy0, hync, hreclose, himclose⟩ := y_facts_g7p3
  let ζ : ℂˣ := Units.mk0 y hy0
  have hcard : Fintype.card (ZMod 17)ˣ = 16 := by
    rw [Fintype.card_units, ZMod.card]
  have hζ : ζ ∈ rootsOfUnity (Fintype.card (ZMod 17)ˣ) ℂ := by
    rw [hcard, Complex.mem_rootsOfUnity]
    refine ⟨9, by norm_num, ?_⟩
    have hcoe : (ζ : ℂ) = y := rfl
    rw [hcoe]
    show Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((9 : ℂ) / 16)) =
      Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  let g : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  have hg : ∀ x : (ZMod 17)ˣ, x ∈ Subgroup.zpowers g := by
    intro x
    rw [Subgroup.mem_zpowers_iff]
    obtain ⟨k, hk⟩ := gen17_g7p3 x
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
      rw [nat17_zero_g7p3, MulChar.map_zero]
    · have ha16 : a ≤ 16 := by omega
      rw [if_neg h17]
      have := kmap_pow_g7p3 a ha1 ha16
      rw [this, map_pow, hχ3]
  have hbase := base_norm_r8k2d ⟨9, by decide⟩
  have hv : ‖y - TC (w 3)‖ ≤ 2 / 1000000 := by
    have hdef : TC (w 3) = ((((-9238795:ℝ)/10000000) : ℝ) : ℂ) + ((((-3826834:ℝ)/10000000) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TC, w] <;> norm_num
    rw [hdef]
    exact close_norm_r8k2d y _ _ hreclose himclose
  have hrow := row_bound_from_close_r8k2d χ ⟨9, by decide⟩ y hval hv hbase (le_of_eq hync)
  exact hrow

theorem not_seventeen_right_rect_lower_left_F9917_om7d :
    ¬ (type_of% @seventeen_right_rect_lower_left_F9917_om7d) := by
  intro hleaf
  obtain ⟨χ, hχprim, hrow_raw⟩ := exists_chi_row7_g7p3
  let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
  let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then ((((1:ℚ)/(1)), ((0:ℚ)/(1)))) else if n = 2 then (((54393387:ℚ)/(100000000)), ((451813681:ℚ)/(1000000000))) else if n = 3 then (((52519507:ℚ)/(200000000)), ((5141747:ℚ)/(10000000))) else if n = 4 then (((22932117:ℚ)/(250000000)), ((491513683:ℚ)/(1000000000))) else if n = 5 then (((-17276719:ℚ)/(1000000000)), ((446879589:ℚ)/(1000000000))) else if n = 6 then (((-11184439:ℚ)/(125000000)), ((398322331:ℚ)/(1000000000))) else if n = 7 then (((-69238989:ℚ)/(500000000)), ((175841471:ℚ)/(500000000))) else if n = 8 then (((-86089229:ℚ)/(500000000)), ((61759043:ℚ)/(200000000))) else if n = 9 then (((-195418237:ℚ)/(1000000000)), ((135021061:ℚ)/(500000000))) else if n = 10 then (((-105651893:ℚ)/(500000000)), ((5881679:ℚ)/(25000000))) else if n = 11 then (((-221903343:ℚ)/(1000000000)), ((51031809:ℚ)/(250000000))) else if n = 12 then (((-228636321:ℚ)/(1000000000)), ((176234803:ℚ)/(1000000000))) else if n = 13 then (((-232501801:ℚ)/(1000000000)), ((151214857:ℚ)/(1000000000))) else if n = 14 then (((-117109057:ℚ)/(500000000)), ((64363029:ℚ)/(500000000))) else if n = 15 then (((-46862219:ℚ)/(200000000)), ((21693251:ℚ)/(200000000))) else if n = 16 then (((-233171681:ℚ)/(1000000000)), ((45085809:ℚ)/(500000000))) else if n = 17 then (((-57773587:ℚ)/(250000000)), ((73613131:ℚ)/(1000000000))) else if n = 18 then (((-1141517:ℚ)/(5000000)), ((58592433:ℚ)/(1000000000))) else if n = 19 then (((-224971429:ℚ)/(1000000000)), ((44937701:ℚ)/(1000000000))) else if n = 20 then (((-110616143:ℚ)/(500000000)), ((32499837:ℚ)/(1000000000))) else if n = 21 then (((-108595263:ℚ)/(500000000)), ((2643651:ℚ)/(125000000))) else if n = 22 then (((-106464147:ℚ)/(500000000)), ((10772753:ℚ)/(1000000000))) else if n = 23 then (((-407247:ℚ)/(1953125)), ((1271611:ℚ)/(1000000000))) else if n = 24 then (((-101994203:ℚ)/(500000000)), ((-930119:ℚ)/(125000000))) else if n = 25 then (((-99701479:ℚ)/(500000000)), ((-15441243:ℚ)/(1000000000))) else if n = 26 then (((-48696653:ℚ)/(250000000)), ((-22796627:ℚ)/(1000000000))) else if n = 27 then (((-190165241:ℚ)/(1000000000)), ((-29566729:ℚ)/(1000000000))) else if n = 28 then (((-92779709:ℚ)/(500000000)), ((-17902251:ℚ)/(500000000))) else if n = 29 then (((-180985477:ℚ)/(1000000000)), ((-4155707:ℚ)/(100000000))) else if n = 30 then (((-8822817:ℚ)/(50000000)), ((-46866503:ℚ)/(1000000000))) else if n = 31 then (((-171982149:ℚ)/(1000000000)), ((-51770483:ℚ)/(1000000000))) else if n = 32 then (((-418927:ℚ)/(2500000)), ((-56302781:ℚ)/(1000000000))) else if n = 33 then (((-81614197:ℚ)/(500000000)), ((-60493799:ℚ)/(1000000000))) else if n = 34 then (((-15895951:ℚ)/(100000000)), ((-3218547:ℚ)/(50000000))) else if n = 35 then (((-77383769:ℚ)/(500000000)), ((-67958939:ℚ)/(1000000000))) else if n = 36 then (((-75327433:ℚ)/(500000000)), ((-3564011:ℚ)/(50000000))) else if n = 37 then (((-73311539:ℚ)/(500000000)), ((-74355099:ℚ)/(1000000000))) else if n = 38 then (((-142673093:ℚ)/(1000000000)), ((-4825129:ℚ)/(62500000))) else if n = 39 then (((-17350663:ℚ)/(125000000)), ((-39918963:ℚ)/(500000000))) else if n = 40 then (((-135019649:ℚ)/(1000000000)), ((-82278041:ℚ)/(1000000000))) else if n = 41 then (((-65657861:ℚ)/(500000000)), ((-8453643:ℚ)/(100000000))) else if n = 42 then (((-63846413:ℚ)/(500000000)), ((-43312957:ℚ)/(500000000))) else if n = 43 then (((-12415003:ℚ)/(100000000)), ((-8855827:ℚ)/(100000000))) else if n = 44 then (((-120686231:ℚ)/(1000000000)), ((-90344291:ℚ)/(1000000000))) else if n = 45 then (((-117300161:ℚ)/(1000000000)), ((-91993901:ℚ)/(1000000000))) else if n = 46 then (((-11399047:ℚ)/(100000000)), ((-18703249:ℚ)/(200000000))) else if n = 47 then (((-11075569:ℚ)/(100000000)), ((-47459871:ℚ)/(500000000))) else if n = 48 then (((-107594313:ℚ)/(1000000000)), ((-24053043:ℚ)/(250000000))) else if n = 49 then (((-4180191:ℚ)/(40000000)), ((-97400719:ℚ)/(1000000000))) else if n = 50 then (((-6342843:ℚ)/(62500000)), ((-49246017:ℚ)/(500000000))) else if n = 51 then (((-1539607:ℚ)/(15625000)), ((-99492277:ℚ)/(1000000000))) else if n = 52 then (((-95651237:ℚ)/(1000000000)), ((-6275447:ℚ)/(62500000))) else if n = 53 then (((-92833051:ℚ)/(1000000000)), ((-25310491:ℚ)/(250000000))) else if n = 54 then (((-2814959:ℚ)/(31250000)), ((-51000821:ℚ)/(500000000))) else if n = 55 then (((-87386567:ℚ)/(1000000000)), ((-6418173:ℚ)/(62500000))) else if n = 56 then (((-21188779:ℚ)/(250000000)), ((-103313601:ℚ)/(1000000000))) else if n = 57 then (((-82182799:ℚ)/(1000000000)), ((-103874127:ℚ)/(1000000000))) else if n = 58 then (((-79668109:ℚ)/(1000000000)), ((-26094013:ℚ)/(250000000))) else if n = 59 then (((-19302387:ℚ)/(250000000)), ((-52411417:ℚ)/(500000000))) else if n = 60 then (((-9350709:ℚ)/(125000000)), ((-26304427:ℚ)/(250000000))) else if n = 61 then (((-72455061:ℚ)/(1000000000)), ((-105563699:ℚ)/(1000000000))) else if n = 62 then (((-35078161:ℚ)/(500000000)), ((-26465911:ℚ)/(250000000))) else if n = 63 then (((-13581621:ℚ)/(200000000)), ((-106120187:ℚ)/(1000000000))) else if n = 64 then (((-65709087:ℚ)/(1000000000)), ((-26583953:ℚ)/(250000000))) else if n = 65 then (((-12711597:ℚ)/(200000000)), ((-2130257:ℚ)/(20000000))) else if n = 66 then (((-61453541:ℚ)/(1000000000)), ((-6665843:ℚ)/(62500000))) else if n = 67 then (((-59394543:ℚ)/(1000000000)), ((-5337989:ℚ)/(50000000))) else if n = 68 then (((-57379809:ℚ)/(1000000000)), ((-106833651:ℚ)/(1000000000))) else (((0:ℚ)/(1)), ((0:ℚ)/(1)))
  let sq : ℚ × ℚ := ((((1:ℚ)/2)), (((-1:ℚ))))
  let s : ℂ := TC sq
  have hrow : ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
    intro a ha
    exact hrow_raw a ha
  have hsre : s.re = (1/2 : ℝ) := by simp [s, TC, sq]
  have hsim : s.im = (-1 : ℝ) := by simp [s, TC, sq]
  have hsrepos : 0 < s.re := by norm_num [hsre]
  have hsrehalf : 1/2 ≤ s.re := by norm_num [hsre]
  have hsre1 : s.re ≤ 1 := by norm_num [hsre]
  have hsimlow : -1 ≤ s.im := by norm_num [hsim]
  have hsimhigh : s.im ≤ 1/2 := by norm_num [hsim]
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
  have hcert : ((A0.1)^2 + (A0.2)^2 ≥ (((22:ℚ)/10))^2) ∧
      ((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) ≤ (64:ℚ)) := by
    decide +kernel
  have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 68 →
      ‖(n : ℂ)^(-s) - TC (B n)‖ ≤ 1/50000 := by
    intro n hn2 hn68
    have h := base_chain_approx32_r8k2d n hn2 hn68 (((1:ℚ)/2)) (((-1:ℚ)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
      (by interval_cases n <;> decide +kernel)
    have hexp : -(((((1:ℚ)/2) : ℚ) : ℂ) + ((((-1:ℚ)) : ℚ) : ℂ) * Complex.I) = -s := by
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
    have hx : ((((((1:ℚ)/2) : ℚ) : ℂ) + ((((-1:ℚ)) : ℚ) : ℂ) * Complex.I) - 1 ≠ 0) := by
      intro hzero
      have h := congrArg Complex.im hzero
      simp [sq] at h
    have hspec := Rcoef_spec_r8k2d 17 (by norm_num) (((1:ℚ)/2)) (((-1:ℚ))) hx a 0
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
  have hnormA0 : (22:ℝ)/10 ≤ ‖TC A0‖ := by
    have hcast1 : (((((22:ℚ)/10))^2 : ℚ) : ℝ) ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := by
      exact_mod_cast hcert.1
    have hcast2 : ((22:ℝ)/10)^2 ≤ ‖TC A0‖^2 := by
      calc ((22:ℝ)/10)^2 = (((((22:ℚ)/10))^2 : ℚ) : ℝ) := by push_cast; ring
        _ ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := hcast1
        _ = ‖TC A0‖^2 := by rw [TC_norm_sq_r8k2d A0]
    by_contra hlt
    push_neg at hlt
    have hpos : 0 ≤ ‖TC A0‖ := norm_nonneg _
    have hsq : ‖TC A0‖^2 < ((22:ℝ)/10)^2 := by nlinarith
    linarith
  have happrox_low : (22:ℝ)/10 ≤ ‖approx‖ := by
    rw [← hA0_eq]; exact hnormA0
  have hmain_low : ‖mainχ‖ ≥ (22:ℝ)/10 - (115:ℝ)/50000 - (115:ℝ)/25000 := by
    have htri1 : ‖approx‖ ≤ ‖mainw‖ + ‖mainw - approx‖ := by
      calc ‖approx‖ = ‖mainw - (mainw - approx)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have htri2 : ‖mainw‖ ≤ ‖mainχ‖ + ‖mainχ - mainw‖ := by
      calc ‖mainw‖ = ‖mainχ - (mainχ - mainw)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [happrox_low, hBerr, hwerr, htri1, htri2]
  have hRbound : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
      ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1) ≤ (71:ℝ)/1000 := by
    have hnorm_s : ‖s‖ ≤ (112:ℝ)/100 := by
      have hsq : ‖s‖^2 ≤ ((112:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]; norm_num
      nlinarith [norm_nonneg s]
    have hnorm_s1 : ‖s + 1‖ ≤ (181:ℝ)/100 := by
      have hsq : ‖s + 1‖^2 ≤ ((181:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
        rw [hsre, hsim]; norm_num
      nlinarith [norm_nonneg (s + 1)]
    have hsum0 := sum_norm_rpow_le_seventeen_r8k2d χ s.re (by rw [hsre])
    have hprod := q_rpow_sum_eq_r8k2d (q := 17) χ s.re
    have hprod' : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))
        = (17:ℝ) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))) := by
      simpa using hprod
    have hsum_le : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) ≤ (629867:ℝ)/1000000 := by
      rw [hprod']
      calc (17:ℝ) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1)))
          ≤ (17:ℝ) * ((37051:ℝ)/1000000) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc (Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))
                ≤ ((37051/1000000 : ℚ) : ℝ) := hsum0
              _ = (37051:ℝ)/1000000 := by norm_num
        _ = (629867:ℝ)/1000000 := by norm_num
    have hfac : ‖s‖ * ‖s + 1‖ / 12 ≤ ((112:ℝ)/100)*((181:ℝ)/100)/12 := by
      have hm : ‖s‖ * ‖s + 1‖ ≤ ((112:ℝ)/100)*((181:ℝ)/100) :=
        mul_le_mul hnorm_s hnorm_s1 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right hm (by norm_num)
    have hre1 : s.re + 1 = (3:ℝ)/2 := by rw [hsre]; norm_num
    have hmain_eq : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
        ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1)
        = (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / (s.re+1) := by ring
    rw [hmain_eq, hre1]
    calc (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / ((3:ℝ)/2)
        ≤ (((112:ℝ)/100)*((181:ℝ)/100)/12) * ((629867:ℝ)/1000000) / ((3:ℝ)/2) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul hfac hsum_le (by positivity) (by norm_num)
      _ ≤ (71:ℝ)/1000 := by norm_num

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
  have hbound := hleaf χ hχprim rfl s hsrehalf hsre1 hsimlow hsimhigh
  linarith [hbound, hLgt]
end LeanLab.HelfgottMajor.B1129S3_czh
