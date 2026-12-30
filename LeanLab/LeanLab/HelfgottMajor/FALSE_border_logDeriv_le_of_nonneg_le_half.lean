import LeanLab.HelfgottMajor.SPLIT_border_norm_logDeriv_le
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1122ZetaEM4
import LeanLab.PNTPort.StrongPNT.Rectangle
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open Complex MeasureTheory Set Filter Topology
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux

namespace Counter19

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance neZero_19 : NeZero 19 := ⟨by norm_num⟩

noncomputable def chi19 : DirichletCharacter ℂ 19 :=
  (quadraticChar (ZMod 19)).ringHomComp (Int.castRingHom ℂ)

lemma chi19_ne_one : chi19 ≠ 1 := by
  intro h1
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod 19) (by rw [ZMod.ringChar_zmod_n]; norm_num)
  have hval : chi19 (u : ZMod 19) = -1 := by
    change ((quadraticChar (ZMod 19)).ringHomComp (Int.castRingHom ℂ)) (u : ZMod 19) = -1
    rw [MulChar.ringHomComp_apply, hu]
    norm_num
  have h1' : chi19 (u : ZMod 19) = 1 := by
    rw [h1]
    exact MulChar.one_apply (show IsUnit ((u : ZMod 19)) from u.isUnit)
  rw [h1'] at hval
  norm_num at hval

lemma chi19_primitive : chi19.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi19.conductor ∣ 19 := DirichletCharacter.conductor_dvd_level chi19
  have hp : Nat.Prime 19 := by norm_num
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exfalso
    have h1 : chi19 = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h
    exact chi19_ne_one h1
  · exact h

def chi19sign : ℕ → ℚ
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => -1
  | 9 => 1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | 13 => -1
  | 14 => -1
  | 15 => -1
  | 16 => 1
  | 17 => 1
  | 18 => -1
  | _ => 0

lemma chi19_val (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    chi19 ((a : ℕ) : ZMod 19) = ((chi19sign a : ℚ) : ℂ) := by
  have hne : (a : ZMod 19) ≠ 0 := by
    interval_cases a <;> decide
  have hpow := quadraticChar_eq_pow_of_char_ne_two (F := ZMod 19)
    (by rw [ZMod.ringChar_zmod_n]; norm_num : ringChar (ZMod 19) ≠ 2) hne
  have hcard : Fintype.card (ZMod 19) / 2 = 9 := by
    norm_num [ZMod.card]
  rw [hcard] at hpow
  change ((quadraticChar (ZMod 19)).ringHomComp (Int.castRingHom ℂ)) (a : ZMod 19) = _
  rw [MulChar.ringHomComp_apply, hpow]
  interval_cases a <;> simp only [chi19sign] <;>
    (try rw [if_pos (by decide)]) <;> (try rw [if_neg (by decide)]) <;> norm_num


def LC19 : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0

def B19 : ℕ → ℚ × ℚ
  | 1 => (1, 0)
  | 2 => (((179060943 : ℚ) / 500000000), ((-304855849 : ℚ) / 500000000))
  | 3 => (((-44482357 : ℚ) / 1000000000), ((-35977121 : ℚ) / 62500000))
  | 4 => (((-243497133 : ℚ) / 1000000000), ((-218351191 : ℚ) / 500000000))
  | 5 => (((-6680313 : ℚ) / 20000000), ((-297377551 : ℚ) / 1000000000))
  | 6 => (((-366900979 : ℚ) / 1000000000), ((-22378223 : ℚ) / 125000000))
  | 7 => (((-368628109 : ℚ) / 1000000000), ((-20872179 : ℚ) / 250000000))
  | 8 => (((-88366083 : ℚ) / 250000000), ((-158593 : ℚ) / 20000000))
  | 9 => (((-164687927 : ℚ) / 500000000), ((51211103 : ℚ) / 1000000000))
  | 10 => (((-300933001 : ℚ) / 1000000000), ((12144483 : ℚ) / 125000000))
  | 11 => (((-2166421 : ℚ) / 8000000), ((33142653 : ℚ) / 250000000))
  | 12 => (((-9621979 : ℚ) / 40000000), ((15959081 : ℚ) / 100000000))
  | 13 => (((-211083461 : ℚ) / 1000000000), ((89953871 : ℚ) / 500000000))
  | 14 => (((-91458959 : ℚ) / 500000000), ((38971557 : ℚ) / 200000000))
  | 15 => (((-156322867 : ℚ) / 1000000000), ((102749433 : ℚ) / 500000000))
  | 16 => (((-65709083 : ℚ) / 500000000), ((42534327 : ℚ) / 200000000))
  | 17 => (((-27057783 : ℚ) / 250000000), ((108523629 : ℚ) / 500000000))
  | 18 => (((-1355199 : ℚ) / 15625000), ((219164211 : ℚ) / 1000000000))
  | 19 => (((-66860601 : ℚ) / 1000000000), ((43891323 : ℚ) / 200000000))
  | 20 => (((-12133413 : ℚ) / 250000000), ((27284511 : ℚ) / 125000000))
  | 21 => (((-31661511 : ℚ) / 1000000000), ((43181739 : ℚ) / 200000000))
  | 22 => (((-4037627 : ℚ) / 250000000), ((53147011 : ℚ) / 250000000))
  | 23 => (((-953691 : ℚ) / 500000000), ((104252809 : ℚ) / 500000000))
  | 24 => (((11158349 : ℚ) / 1000000000), ((101909433 : ℚ) / 500000000))
  | 25 => (((11566529 : ℚ) / 500000000), ((9932879 : ℚ) / 50000000))
  | 26 => (((8524563 : ℚ) / 250000000), ((7725161 : ℚ) / 40000000))
  | 27 => (((4413027 : ℚ) / 100000000), ((93660999 : ℚ) / 500000000))
  | 28 => (((53300177 : ℚ) / 1000000000), ((181310101 : ℚ) / 1000000000))
  | 29 => (((61673907 : ℚ) / 1000000000), ((175154403 : ℚ) / 1000000000))
  | 30 => (((69312437 : ℚ) / 1000000000), ((84452793 : ℚ) / 500000000))
  | 31 => (((76272063 : ℚ) / 1000000000), ((162605703 : ℚ) / 1000000000))
  | 32 => (((82604689 : ℚ) / 1000000000), ((156289617 : ℚ) / 1000000000))
  | 33 => (((11044763 : ℚ) / 125000000), ((18748273 : ℚ) / 125000000))
  | 34 => (((93576343 : ℚ) / 1000000000), ((28743843 : ℚ) / 200000000))
  | 35 => (((98299919 : ℚ) / 1000000000), ((17188539 : ℚ) / 125000000))
  | 36 => (((102566121 : ℚ) / 1000000000), ((131369513 : ℚ) / 1000000000))
  | 37 => (((6650581 : ℚ) / 62500000), ((25063177 : ℚ) / 200000000))
  | 38 => (((109861051 : ℚ) / 1000000000), ((233121 : ℚ) / 1953125))
  | 39 => (((56475263 : ℚ) / 500000000), ((11350413 : ℚ) / 100000000))
  | 40 => (((57852279 : ℚ) / 500000000), ((53880511 : ℚ) / 500000000))
  | 41 => (((11814791 : ℚ) / 100000000), ((3191679 : ℚ) / 31250000))
  | 42 => (((24060683 : ℚ) / 200000000), ((19325213 : ℚ) / 200000000))
  | 43 => (((24438431 : ℚ) / 200000000), ((2281019 : ℚ) / 25000000))
  | 44 => (((12383361 : ℚ) / 100000000), ((4298981 : ℚ) / 50000000))
  | 45 => (((12524577 : ℚ) / 100000000), ((10105463 : ℚ) / 125000000))
  | 46 => (((63222641 : ℚ) / 500000000), ((75833413 : ℚ) / 1000000000))
  | 47 => (((248921 : ℚ) / 1953125), ((35474297 : ℚ) / 500000000))
  | 48 => (((128266837 : ℚ) / 1000000000), ((1323773 : ℚ) / 20000000))
  | 49 => (((128916353 : ℚ) / 1000000000), ((61552603 : ℚ) / 1000000000))
  | 50 => (((129408351 : ℚ) / 1000000000), ((14259789 : ℚ) / 250000000))
  | 51 => (((64877093 : ℚ) / 500000000), ((52646763 : ℚ) / 1000000000))
  | 52 => (((32491101 : ℚ) / 250000000), ((48373649 : ℚ) / 1000000000))
  | 53 => (((162561 : ℚ) / 1250000), ((44217883 : ℚ) / 1000000000))
  | 54 => (((5200659 : ℚ) / 40000000), ((20088693 : ℚ) / 500000000))
  | 55 => (((32468971 : ℚ) / 250000000), ((4531247 : ℚ) / 125000000))
  | 56 => (((25926979 : ℚ) / 200000000), ((8108347 : ℚ) / 250000000))
  | 57 => (((25860167 : ℚ) / 200000000), ((14362649 : ℚ) / 500000000))
  | _ => (0, 0)

abbrev TC (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

noncomputable def c19 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.I

lemma B19_approx (m : ℕ) (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    ‖((m : ℂ)) ^ (-c19) - TC (B19 m)‖ ≤ 1 / 50000 := by
  by_cases hm : m = 1
  · subst hm
    have h1 : (1 : ℂ) ^ (-c19) = 1 := Complex.one_cpow _
    norm_num [B19, TC, h1]
  · have hm2 : 2 ≤ m := by omega
    have h := base_chain_approx32_z4q7 m hm2 (by omega) (((1 : ℚ) / 2)) (((3 : ℚ) / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B19 m)
      (by interval_cases m <;> decide +kernel)
    have hc : ((((1 : ℚ) / 2 : ℚ) : ℂ) + ((((3 : ℚ) / 2 : ℚ)) : ℂ) * Complex.I) = c19 := by
      simp only [c19]; norm_num
    rw [hc] at h
    exact h

lemma LC19_approx (m : ℕ) (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    |Real.log m - (LC19 m : ℝ)| ≤ 1 / 10000000 := by
  by_cases hm : m = 1
  · subst hm
    simp [LC19]
  · have hm2 : 2 ≤ m := by omega
    have h := logC_bound_tight_z4q7 m hm2 (by omega)
    simpa only [LC19] using h

lemma log_le_five_of_le57 {m : ℕ} (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    |Real.log (m : ℝ)| ≤ 9 / 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  rw [abs_of_nonneg hnonneg]
  have hle64 : (m : ℝ) ≤ 64 := by exact_mod_cast (show m ≤ 64 by omega)
  have hlogm : Real.log (m : ℝ) ≤ Real.log 64 :=
    Real.log_le_log hmpos hle64
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  rw [hlog64] at hlogm
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

lemma LC19_abs_le_five (m : ℕ) (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    |(LC19 m : ℝ)| ≤ 5 := by
  have hlog := log_le_five_of_le57 hm1 hm57
  have hclose := LC19_approx m hm1 hm57
  rw [abs_le] at hlog ⊢
  rw [abs_le] at hclose
  constructor <;> linarith [hclose.1, hclose.2]

lemma nat_cpow_neg_c19_norm_le_one (m : ℕ) (hm1 : 1 ≤ m) :
    ‖((m : ℂ)) ^ (-c19)‖ ≤ 1 := by
  have h := nat_cpow_norm_le_one_z4q7 m hm1 c19 (by simp only [c19]; norm_num)
  simpa using h

lemma B19_norm_le_two (m : ℕ) (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    ‖TC (B19 m)‖ ≤ 2 := by
  have hB := B19_approx m hm1 hm57
  have hx := nat_cpow_neg_c19_norm_le_one m hm1
  have htri : ‖TC (B19 m)‖ ≤ ‖((m : ℂ)) ^ (-c19) - TC (B19 m)‖ + ‖((m : ℂ)) ^ (-c19)‖ := by
    have h := norm_add_le (TC (B19 m) - ((m : ℂ)) ^ (-c19)) (((m : ℂ)) ^ (-c19))
    have heq : (TC (B19 m) - ((m : ℂ)) ^ (-c19)) + ((m : ℂ)) ^ (-c19) = TC (B19 m) := by ring
    rw [heq] at h
    have hsym : ‖TC (B19 m) - ((m : ℂ)) ^ (-c19)‖ = ‖((m : ℂ)) ^ (-c19) - TC (B19 m)‖ := by
      rw [norm_sub_rev]
    rwa [hsym] at h
  linarith

lemma norm_le_of_rat_sq_counter (z : ℚ × ℚ) {U : ℚ} (hU : 0 ≤ U)
    (h : z.1 ^ 2 + z.2 ^ 2 ≤ U ^ 2) : ‖TC z‖ ≤ (U : ℝ) := by
  have hsq := TC_norm_sq_z4q7 z
  have hUr : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have h2 : ‖TC z‖ ^ 2 ≤ ((U : ℝ)) ^ 2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (TC z)]

lemma norm_ge_of_rat_sq_counter (z : ℚ × ℚ) {L : ℚ} (hL : 0 ≤ L)
    (h : L ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) : (L : ℝ) ≤ ‖TC z‖ := by
  have hsq := TC_norm_sq_z4q7 z
  have hLr : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : ((L : ℝ)) ^ 2 ≤ ‖TC z‖ ^ 2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg (TC z)]



/-! ### Part 3: Hurwitz Euler–Maclaurin to four terms -/

noncomputable def B2f (x : ℝ) : ℝ := (Int.fract x) ^ 2 - Int.fract x + 1 / 6
noncomputable def B3f (x : ℝ) : ℝ := ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * (Int.fract x)) / 3
noncomputable def B4f (x : ℝ) : ℝ := ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12

lemma continuous_B2f' : Continuous B2f := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  exact this

lemma continuous_B3f' : Continuous B3f := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
    (by fun_prop) (by norm_num)
  exact this

lemma continuous_B4f' : Continuous B4f := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12)
    (by fun_prop) (by norm_num)
  exact this

lemma hasDerivWithinAt_B3f (x : ℝ) :
    HasDerivWithinAt B3f (B2f x) (Ioi x) x := by
  have hf := LeanLab.HelfgottMajor.Feed1122ZetaEM4.hasDerivWithinAt_fract x
  have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add (hf.const_mul (1 / 2)))).div_const 3
  convert this using 1
  · funext z
    simp only [B3f, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  · simp only [B2f]
    ring

lemma hasDerivWithinAt_B4f (x : ℝ) :
    HasDerivWithinAt B4f (B3f x) (Ioi x) x := by
  have hf := LeanLab.HelfgottMajor.Feed1122ZetaEM4.hasDerivWithinAt_fract x
  have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const (1 / 30 : ℝ)).div_const 12
  convert this using 1
  · funext z
    simp only [B4f, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  · simp only [B3f]
    ring

lemma integrableOn_weight_shift_cpow {β : ℝ} (hβ : 0 < β) (N : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => (((g x : ℝ)) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ a)
      (Ioi (N : ℝ)) := by
  have hint := (integrableOn_shift_cpow_z4q7 (N := (N : ℝ)) (by positivity) hβ (c := a) ha).norm.const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxN : (N : ℝ) < x := mem_Ioi.mp hx
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hxβ : 0 < x + β := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hxβ]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hxβ.le _)

lemma ibp_gen_shift {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ}
    (hPb : ∀ x, |P x| ≤ C) (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ}
    (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (N : ℝ), ((p x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ a) +
      a * ∫ x in Ioi (N : ℝ), ((P x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (a - 1) =
      -(P0 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_shift_cpow hβ N hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) :=
    integrableOn_weight_shift_cpow hβ N hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi (N : ℝ)) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (N : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hxβ : (0 : ℝ) < x + β := by linarith
    have hshift : HasDerivAt (fun y : ℝ => y + β) 1 x := by
      simpa using (hasDerivAt_id x).add_const β
    have hbase : HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ a) (a * ((x + β : ℝ) : ℂ) ^ (a - 1))
        (x + β) := by
      have h := hasDerivAt_ofReal_cpow_const (x := x + β) hxβ.ne' hr
      simpa using h
    have hp : HasDerivAt (fun y : ℝ => ((((y + β : ℝ)) : ℂ)) ^ a)
        (a * ((((x + β : ℝ)) : ℂ)) ^ (a - 1)) x := by
      have hcomp := HasDerivAt.scomp x hbase hshift
      have hfun : ((fun y : ℝ => ((y : ℂ)) ^ a) ∘ fun y : ℝ => y + β) =
          (fun y : ℝ => ((((y + β : ℝ)) : ℂ)) ^ a) := by
        funext y; rfl
      rw [hfun] at hcomp
      simpa only [one_smul] using hcomp
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hxN : (N : ℝ) ≤ x := hx.1
    have hxβ : (0 : ℝ) < x + β := by linarith
    have hshift : HasDerivAt (fun y : ℝ => y + β) 1 x := by
      simpa using (hasDerivAt_id x).add_const β
    have hbase : HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ a) (a * ((x + β : ℝ) : ℂ) ^ (a - 1))
        (x + β) := by
      have h := hasDerivAt_ofReal_cpow_const (x := x + β) hxβ.ne' hr
      simpa using h
    have hcomp := HasDerivAt.scomp x hbase hshift
    have hfun : ((fun y : ℝ => ((y : ℂ)) ^ a) ∘ fun y : ℝ => y + β) =
        (fun y : ℝ => ((((y + β : ℝ)) : ℂ)) ^ a) := by
      funext y; rfl
    rw [hfun] at hcomp
    have hcont : ContinuousAt (fun y : ℝ => ((((y + β : ℝ)) : ℂ)) ^ a) x := by
      simpa only [one_smul] using hcomp.continuousAt
    exact hcont.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n → ∫ x in (N : ℝ)..n, (f1 x + a * f2 x) = G n - G N := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * ((((n : ℝ) + β : ℝ)) : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (N : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbaseT : Tendsto (fun n : ℕ => ((n : ℝ) + β)) atTop atTop :=
      tendsto_atTop_add_const_right atTop β tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + β) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp hbaseT
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards with n
    have hpos : 0 < (n : ℝ) + β := by
      have hnn : (0 : ℝ) ≤ n := by positivity
      linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ a)) := by
    have : Tendsto (fun n : ℕ => G n - G N) atTop
        (𝓝 ((P0 : ℂ) * 0 - (P0 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ a)) := by
      simp_rw [hGn]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - (P0 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ a) =
      -(P0 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ a by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

lemma hurwitz_B2_integral_B4 {β : ℝ} (hβ0 : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : -1 < s.re) :
    (∫ u in Ioi (N : ℝ), (((B2f u : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ)) ^ (-s - 2)) =
      (s + 2) * ((1 / 360) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 3) +
        (s + 3) * ∫ u in Ioi (N : ℝ), (((B4f u : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ)) ^ (-s - 4)) := by
  have hB3f_meas : Measurable B3f := continuous_B3f'.measurable
  have hB4f_meas : Measurable B4f := continuous_B4f'.measurable
  have hB2f_meas : Measurable B2f := continuous_B2f'.measurable
  have h1 := ibp_gen_shift (β := β) hβ0 (N := N) hN continuous_B3f' hasDerivWithinAt_B3f
    hB3f_meas hB2f_meas (fun x => LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B3_le x)
    (fun x => LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B2_le x) (P0 := 0)
    (by intro n; simp only [B3f, Int.fract_natCast]; norm_num)
    (a := (-s - 2)) (by simp; linarith)
  have hJ3eq : (∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ ((-s - 2) - 1)) =
      ∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 3) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have he : ((-s - 2) - 1 : ℂ) = -s - 3 := by ring
    rw [he]
  rw [hJ3eq] at h1
  have hJ2 : (∫ x in Ioi (N : ℝ), (((B2f x : ℝ)) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 2)) =
      (s + 2) * ∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 3) := by
    have h1' : (∫ x in Ioi (N : ℝ), (((B2f x : ℝ)) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 2)) +
        ((-s - 2) : ℂ) * ∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 3) = 0 := by
      simpa only [Complex.ofReal_zero, neg_zero, zero_mul] using h1
    rw [eq_neg_of_add_eq_zero_left h1']
    ring
  have h2 := ibp_gen_shift (β := β) hβ0 (N := N) hN continuous_B4f' hasDerivWithinAt_B4f
    hB4f_meas hB3f_meas (fun x => LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B4_le x)
    (fun x => LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B3_le x) (P0 := (-1 / 360 : ℝ))
    (by intro n; simp only [B4f, Int.fract_natCast]; norm_num)
    (a := (-s - 3)) (by simp; linarith)
  have hJ4eq : (∫ x in Ioi (N : ℝ), ((B4f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ ((-s - 3) - 1)) =
      ∫ x in Ioi (N : ℝ), ((B4f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have he : ((-s - 3) - 1 : ℂ) = -s - 4 := by ring
    rw [he]
  rw [hJ4eq] at h2
  have hJ3 : (∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 3)) =
      (1 / 360) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 3) +
        (s + 3) * ∫ x in Ioi (N : ℝ), ((B4f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 4) := by
    have h3 : ((∫ x in Ioi (N : ℝ), ((B3f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 3)) +
        ((-s - 3) : ℂ) * ∫ x in Ioi (N : ℝ), ((B4f x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ)) ^ (-s - 4)) =
        (1 / 360 : ℂ) * ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 3) := by
      have hh := h2
      have hrhs : -((-1 / 360 : ℝ) : ℂ) = (1 / 360 : ℂ) := by norm_num
      rw [hrhs] at hh
      exact hh
    linear_combination h3
  rw [hJ2, hJ3]

lemma hurwitzZeta_EM4_shift {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s =
      (∑ n ∈ Finset.range N, ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) +
      ((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s) / (s - 1) +
      ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s) / 2 +
      s * ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * ((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 3) -
      s * (s + 1) * (s + 2) * (s + 3) / 2 *
        ∫ u in Ioi (N : ℝ), (((B4f u : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ)) ^ (-s - 4) := by
  have hEM := hurwitzZeta_EM2_z4q7 hβ0 hβ1 hs hs1 N
  have hrel := hurwitz_B2_integral_B4 hβ0 hN (by linarith : -1 < s.re)
  simp only [B2f] at hrel
  rw [hrel] at hEM
  rw [sub_eq_iff_eq_add] at hEM
  rw [hEM]
  ring


/-! ### Part 4: The main term and the remainder of `L(s, chi19)` -/

lemma shift_base_eq_div (q N a : ℕ) (hq : 0 < q) :
    ((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ) = (((q * N + a : ℕ)) : ℂ) / (q : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp [hqC]

lemma qpow_mul_shift_cpow (q N a : ℕ) (hq : 0 < q) (hM : 0 < q * N + a) (s : ℂ) :
    (q : ℂ) ^ (-s) * (((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ)) ^ (-s) =
      (((q * N + a : ℕ)) : ℂ) ^ (-s) := by
  rw [shift_base_eq_div q N a hq]
  exact cpow_mul_div_base_nat_z4q7 q (q * N + a) hq hM s

lemma qpow_mul_shift_cpow_one_sub (q N a : ℕ) (hq : 0 < q) (ha1 : 1 ≤ a)
    (hM : 0 < q * N + a) (s : ℂ) :
    (q : ℂ) ^ (-s) * (((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ)) ^ (1 - s) =
      (((q * N + a : ℕ)) : ℂ) ^ (-s) * ((((q * N + a : ℕ)) : ℂ) / (q : ℂ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMpos : (0 : ℝ) < (N : ℝ) + (a : ℝ) / q := by
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hdiv : 0 < (a : ℝ) / q := div_pos haR hqR
    have hN0 : (0 : ℝ) ≤ N := by positivity
    linarith
  set b : ℂ := ((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ) with hb
  have hbne : b ≠ 0 := by
    rw [hb]; exact_mod_cast hMpos.ne'
  have hMposN : 0 < q * N + a := hM
  have hMne : (((q * N + a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hMposN.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbdiv : b = (((q * N + a : ℕ)) : ℂ) / (q : ℂ) := shift_base_eq_div q N a hq
  rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hbne, Complex.cpow_one]
  rw [show (q : ℂ) ^ (-s) * (b * b ^ (-s)) =
      ((q : ℂ) ^ (-s) * b ^ (-s)) * b by ring]
  have hmul : (q : ℂ) ^ (-s) * b ^ (-s) = (((q * N + a : ℕ)) : ℂ) ^ (-s) := by
    rw [hbdiv]
    exact cpow_mul_div_base_nat_z4q7 q (q * N + a) hq hM s
  rw [hmul, hbdiv]

lemma qpow_mul_shift_cpow_neg_sub_one (q N a : ℕ) (hq : 0 < q) (ha1 : 1 ≤ a)
    (hM : 0 < q * N + a) (s : ℂ) :
    (q : ℂ) ^ (-s) * (((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ)) ^ (-s - 1) =
      (((q * N + a : ℕ)) : ℂ) ^ (-s) * ((q : ℂ) / ((((q * N + a : ℕ)) : ℂ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMpos0 : (0 : ℝ) < (N : ℝ) + (a : ℝ) / q := by
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hdiv : 0 < (a : ℝ) / q := div_pos haR hqR
    have hN0 : (0 : ℝ) ≤ N := by positivity
    linarith
  set b : ℂ := ((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ) with hb
  have hbne : b ≠ 0 := by rw [hb]; exact_mod_cast hMpos0.ne'
  have hMne : (((q * N + a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbdiv : b = (((q * N + a : ℕ)) : ℂ) / (q : ℂ) := shift_base_eq_div q N a hq
  rw [show (-s - 1 : ℂ) = -s + (-1) by ring, Complex.cpow_add _ _ hbne, Complex.cpow_neg_one]
  rw [show (q : ℂ) ^ (-s) * (b ^ (-s) * b⁻¹) = ((q : ℂ) ^ (-s) * b ^ (-s)) * b⁻¹ by ring]
  have hmul : (q : ℂ) ^ (-s) * b ^ (-s) = (((q * N + a : ℕ)) : ℂ) ^ (-s) := by
    rw [hbdiv]; exact cpow_mul_div_base_nat_z4q7 q (q * N + a) hq hM s
  rw [hmul, hbdiv]
  field_simp [hqC, hMne]

lemma qpow_mul_shift_cpow_neg_sub_three (q N a : ℕ) (hq : 0 < q) (ha1 : 1 ≤ a)
    (hM : 0 < q * N + a) (s : ℂ) :
    (q : ℂ) ^ (-s) * (((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ)) ^ (-s - 3) =
      (((q * N + a : ℕ)) : ℂ) ^ (-s) * ((q : ℂ) / ((((q * N + a : ℕ)) : ℂ))) ^ (3 : ℕ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMpos0 : (0 : ℝ) < (N : ℝ) + (a : ℝ) / q := by
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hdiv : 0 < (a : ℝ) / q := div_pos haR hqR
    have hN0 : (0 : ℝ) ≤ N := by positivity
    linarith
  set b : ℂ := ((((N : ℝ) + (a : ℝ) / (q : ℝ) : ℝ)) : ℂ) with hb
  have hbne : b ≠ 0 := by rw [hb]; exact_mod_cast hMpos0.ne'
  have hMne : (((q * N + a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbdiv : b = (((q * N + a : ℕ)) : ℂ) / (q : ℂ) := shift_base_eq_div q N a hq
  rw [show (-s - 3 : ℂ) = -s + (-3) by ring, Complex.cpow_add _ _ hbne]
  rw [show (q : ℂ) ^ (-s) * (b ^ (-s) * b ^ (-3 : ℂ)) =
      ((q : ℂ) ^ (-s) * b ^ (-s)) * b ^ (-3 : ℂ) by ring]
  have hmul : (q : ℂ) ^ (-s) * b ^ (-s) = (((q * N + a : ℕ)) : ℂ) ^ (-s) := by
    rw [hbdiv]; exact cpow_mul_div_base_nat_z4q7 q (q * N + a) hq hM s
  have hbneg : b ^ (-3 : ℂ) = ((q : ℂ) / (((q * N + a : ℕ)) : ℂ)) ^ (3 : ℕ) := by
    rw [show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    rw [hbdiv]
    field_simp [hqC, hMne]
  rw [hmul, hbneg]

lemma qpow_mul_shift_cpow_19 (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) :
    (19 : ℂ) ^ (-s) * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (-s) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) := by
  have h := qpow_mul_shift_cpow 19 2 a (by norm_num) (by omega) s
  norm_num at h ⊢
  exact h

lemma qpow_mul_shift_cpow_one_sub_19 (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) :
    (19 : ℂ) ^ (-s) * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (1 - s) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) * ((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) := by
  have h := qpow_mul_shift_cpow_one_sub 19 2 a (by norm_num) ha1 (by omega) s
  norm_num at h ⊢
  exact h

lemma qpow_mul_shift_cpow_neg_sub_one_19 (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) :
    (19 : ℂ) ^ (-s) * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (-s - 1) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) * ((19 : ℂ) / ((((38 + a : ℕ)) : ℂ))) := by
  have h := qpow_mul_shift_cpow_neg_sub_one 19 2 a (by norm_num) ha1 (by omega) s
  norm_num at h ⊢
  exact h

lemma qpow_mul_shift_cpow_neg_sub_three_19 (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) :
    (19 : ℂ) ^ (-s) * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (-s - 3) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) * ((19 : ℂ) / ((((38 + a : ℕ)) : ℂ))) ^ (3 : ℕ) := by
  have h := qpow_mul_shift_cpow_neg_sub_three 19 2 a (by norm_num) ha1 (by omega) s
  norm_num at h ⊢
  exact h

noncomputable def main4 (a : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-s)) +
    (((38 + a : ℕ)) : ℂ) ^ (-s) *
      (((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (19 : ℂ) * s / (12 * (((38 + a : ℕ)) : ℂ)) -
        s * (s + 1) * (s + 2) *
          (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))))

noncomputable def J4 (a : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (2 : ℝ),
    ((((B4f u : ℝ)) : ℂ)) * (((((u : ℝ) + (a : ℝ) / (19 : ℝ) : ℝ)) : ℂ)) ^ (-z - 4)

noncomputable def E4 (z : ℂ) : ℂ :=
  (19 : ℂ) ^ (-z) * (Finset.Icc 1 19).sum (fun a =>
    chi19 ((a : ℕ) : ZMod 19) * (-(z * (z + 1) * (z + 2) * (z + 3) / 2)) * J4 a z)

noncomputable def F4 (z : ℂ) : ℂ :=
  (Finset.Icc 1 19).sum (fun a => chi19 ((a : ℕ) : ZMod 19) * main4 a z)

@[simp] lemma chi19_zero : chi19 (0 : ZMod 19) = 0 := by
  simpa using chi19.map_zero' (show (19 : ℕ) ≠ 1 by norm_num)

@[simp] lemma chi19_natCast_self : chi19 (19 : ZMod 19) = 0 := by
  have h' : (19 : ZMod 19) = ((19 : ℕ) : ZMod 19) := by norm_num
  rw [h', ZMod.natCast_self]
  exact chi19_zero

lemma EM4_single_q19 (a : ℕ) (ha1 : 1 ≤ a) (ha19 : a ≤ 19) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (19 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta ((((a : ℝ) / 19 : ℝ)) : UnitAddCircle) s =
      main4 a s +
        (19 : ℂ) ^ (-s) * (-(s * (s + 1) * (s + 2) * (s + 3) / 2) * J4 a s) := by
  have hq : 0 < 19 := by norm_num
  have hβ0 : (0 : ℝ) < (a : ℝ) / 19 := by
    have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    positivity
  have hβ1 : (a : ℝ) / 19 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast ha19
  have hN : 1 ≤ 2 := by norm_num
  have hMpos : 0 < 19 * 2 + a := by omega
  have hEM := hurwitzZeta_EM4_shift (β := (a : ℝ) / 19) hβ0 hβ1 hs hs1 2 hN
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : (19 : ℂ) ^ (-s) * (∑ n ∈ Finset.range 2,
      ((((n : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    exact qpow_mul_shift_cpow 19 n a hq (by omega) s
  have hpole : (19 : ℂ) ^ (-s) *
      (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (1 - s) / (s - 1)) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) * (((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * (s - 1)⁻¹) := by
    rw [mul_div_assoc']
    rw [qpow_mul_shift_cpow_one_sub_19 a ha1 s]
    ring
  have hhalf : (19 : ℂ) ^ (-s) *
      (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s) / 2) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) / 2 := by
    rw [← mul_div_assoc, qpow_mul_shift_cpow_19 a ha1 s]
  have hMne : (((38 + a : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (38 + a : ℕ) ≠ 0 by omega)
  have hB2 : (19 : ℂ) ^ (-s) *
      (s * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 1)) / 12) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) * ((19 : ℂ) * s / (12 * (((38 + a : ℕ)) : ℂ))) := by
    rw [show s * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 1)) / 12 =
      s / 12 * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 1)) by ring]
    rw [mul_left_comm, qpow_mul_shift_cpow_neg_sub_one_19 a ha1 s]
    field_simp [hMne]
  have hB4 : (19 : ℂ) ^ (-s) *
      (s * (s + 1) * (s + 2) / 720 *
        (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 3))) =
      (((38 + a : ℕ)) : ℂ) ^ (-s) *
        (s * (s + 1) * (s + 2) *
          (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))) := by
    rw [show (19 : ℂ) ^ (-s) *
        (s * (s + 1) * (s + 2) / 720 *
          (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 3))) =
      (s * (s + 1) * (s + 2) / 720) *
        ((19 : ℂ) ^ (-s) * (((((2 : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ) ^ (-s - 3))) by ring]
    rw [qpow_mul_shift_cpow_neg_sub_three_19 a ha1 s]
    have hbase : ((19 : ℂ) / (((38 + a : ℕ)) : ℂ)) ^ (3 : ℕ) =
        ((19 : ℂ) ^ (3 : ℕ)) / ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)) := by
      rw [div_pow]
    rw [hbase]
    field_simp [hMne]
  have hRem : (19 : ℂ) ^ (-s) *
      (s * (s + 1) * (s + 2) * (s + 3) / 2 *
        ∫ u in Ioi (2 : ℝ),
          ((((B4f u : ℝ)) : ℂ)) * (((((u : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (-s - 4)) =
      (19 : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) * (s + 3) / 2 * J4 a s) := by
    rfl
  have hcomb : main4 a s =
      ((∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-s)) +
        (((38 + a : ℕ)) : ℂ) ^ (-s) * (((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * (s - 1)⁻¹)) +
        (((38 + a : ℕ)) : ℂ) ^ (-s) / 2 +
        (((38 + a : ℕ)) : ℂ) ^ (-s) * ((19 : ℂ) * s / (12 * (((38 + a : ℕ)) : ℂ))) -
        (((38 + a : ℕ)) : ℂ) ^ (-s) *
          (s * (s + 1) * (s + 2) *
            (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))) := by
    simp only [main4]; ring
  simp only [Nat.cast_ofNat] at hEM
  rw [hEM]
  have hdist : ∀ (x S B C D E F : ℂ),
      x * (S + B + C + D - E - F) =
        x * S + x * B + x * C + x * D - x * E - x * F := by
    intro x S B C D E F; ring
  rw [hdist]
  rw [hsum, hpole, hhalf, hB2, hB4, hRem, hcomb]
  ring

lemma LFunction_eq_F4_plus_E4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction chi19 s = F4 s + E4 s := by
  rw [LFunction_eq_sum_Icc_z4q7 chi19 s]
  have hq : 0 < 19 := by norm_num
  have hterm : ∀ a ∈ Finset.Icc 1 19,
      (19 : ℂ) ^ (-s) * (chi19 ((a : ℕ) : ZMod 19) *
        HurwitzZeta.hurwitzZeta ((((a : ℝ) / 19 : ℝ)) : UnitAddCircle) s) =
        chi19 ((a : ℕ) : ZMod 19) * main4 a s +
          (19 : ℂ) ^ (-s) * (chi19 ((a : ℕ) : ZMod 19) *
            (-(s * (s + 1) * (s + 2) * (s + 3) / 2) * J4 a s)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha19 : a ≤ 19 := (Finset.mem_Icc.mp ha).2
    rw [show (19 : ℂ) ^ (-s) * (chi19 ((a : ℕ) : ZMod 19) * HurwitzZeta.hurwitzZeta _ s) =
        chi19 ((a : ℕ) : ZMod 19) * ((19 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta _ s) by ring]
    rw [EM4_single_q19 a ha1 ha19 hs hs1]
    ring
  simp only [Nat.cast_ofNat] at hterm ⊢
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hEq : (Finset.Icc 1 19).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) *
        (-(s * (s + 1) * (s + 2) * (s + 3) / 2) * J4 a s)) =
      (Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) *
          (-(s * (s + 1) * (s + 2) * (s + 3) / 2)) * J4 a s) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    ring
  simp only [F4, E4]
  rw [hEq]


/-! ### Part 5: derivatives and bounds for the remainder and main term -/

lemma hasDerivAt_B4_integral_k7q2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -3 < s.re) : HasDerivAt (fun z : ℂ => ∫ u in Ioi (N:ℝ), (((((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 4))) (∫ u in Ioi (N:ℝ), (((((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12 : ℝ)) : ℂ) * (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 4))) s := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  set dd : ℝ := (s.re + 3) / 8 with hdddef; have hdd : 0 < dd := by rw [hdddef]; linarith
  have e1 : 2 * dd - s.re - 4 < -1 := by rw [hdddef]; linarith
  have e2 : -s.re - 4 < -1 := by linarith
  have e3 : -2 * dd - s.re - 4 < -1 := by rw [hdddef]; linarith
  set bound : ℝ → ℝ := fun u => (1/360) / dd *
    ((u + β) ^ (2 * dd - s.re - 4) + 2 * (u + β) ^ (-s.re - 4) + (u + β) ^ (-2 * dd - s.re - 4))
    with hbound
  have hboundint : IntegrableOn bound (Ioi (N:ℝ)) := by rw [hbound]; have h1 := integrableOn_shift_rpow_z4q7 hN0 hβ e1; have h2 := integrableOn_shift_rpow_z4q7 hN0 hβ e2; have h3 := integrableOn_shift_rpow_z4q7 hN0 hβ e3; exact ((h1.add (h2.const_mul 2)).add h3).const_mul _
  set F : ℂ → ℝ → ℂ := fun z u =>
    (((((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 4))
    with hF
  set F' : ℂ → ℝ → ℂ := fun z u =>
    (((((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 4)) with hF'
  have hxβ : ∀ u ∈ Ioi (N:ℝ), (0:ℝ) < u + β := by intro u hu; rw [mem_Ioi] at hu; linarith
  have hmeasBase : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi (N:ℝ))) := by
    intro z
    exact ((Complex.measurable_ofReal.comp continuous_B4f'.measurable).mul
      ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (N:ℝ))) := by
    have hm : Measurable (fun u : ℝ => (((B4f u : ℝ)) : ℂ)) :=
      Complex.measurable_ofReal.comp continuous_B4f'.measurable
    have hl : Measurable (fun u : ℝ => (-(((Real.log (u + β) : ℝ)) : ℂ))) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hc : Measurable (fun u : ℝ => (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 4))) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact ((hm.mul hl).mul hc).aestronglyMeasurable
  have hFint : IntegrableOn (F s) (Ioi (N:ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (1/360) * (u + β) ^ (-s.re - 4)) (Ioi (N:ℝ)) :=
      (integrableOn_shift_rpow_z4q7 hN0 hβ e2).const_mul _
    refine hdom.mono' (hmeasBase s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := hxβ u hu; have hB := LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B4_le u; rw [hF]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hu']; have hpos : (0:ℝ) ≤ (u + β) ^ (-s.re - 4) := Real.rpow_nonneg (le_of_lt hu') _; exact mul_le_mul_of_nonneg_right hB hpos
  have hbdd : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; have ht : (0:ℝ) < u + β := hu'; have hzdd : ‖z - s‖ < dd := by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
    have hre : |z.re - s.re| < dd := by have := Complex.abs_re_le_norm (z - s); simp only [sub_re] at this; linarith
    rw [abs_lt] at hre; have hza : -z.re - 4 ≤ -s.re - 4 + dd := by linarith [hre.1]
    have hzb : -s.re - 4 - dd ≤ -z.re - 4 := by linarith [hre.2]
    have hlogb := abs_log_le_rpow_z4q7 ht hdd; have hnorm : ‖((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 4)‖ = (u + β) ^ (-z.re - 4) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    rw [hF']; simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; rw [hnorm]; have hB := LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B4_le u; have h1 : |((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12| * |Real.log (u + β)| * (u + β) ^ (-z.re - 4)
        ≤ (1/360) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd * (u + β) ^ (-z.re - 4) := by
      have h2 : (0:ℝ) ≤ (u + β) ^ (-z.re - 4) := Real.rpow_nonneg (le_of_lt ht) _; have h3 : |((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12| * |Real.log (u + β)|
          ≤ (1/360) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by
        have h4 : (0:ℝ) < (u + β) ^ dd + (u + β) ^ (-dd) := by have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); linarith
        calc |((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12| * |Real.log (u + β)|
            ≤ (1/360) * |Real.log (u + β)| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
          _ ≤ (1/360) * (((u + β) ^ dd + (u + β) ^ (-dd)) / dd) := by exact mul_le_mul_of_nonneg_left hlogb (by norm_num)
          _ = (1/360) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by ring
      exact mul_le_mul_of_nonneg_right h3 h2
    have h5 : (u + β) ^ (-z.re - 4) ≤ (u + β) ^ (-s.re - 4 + dd) + (u + β) ^ (-s.re - 4 - dd) :=
      rpow_le_two_z4q7 ht hza hzb
    have hsplit : ((u + β) ^ dd + (u + β) ^ (-dd)) * ((u + β) ^ (-s.re - 4 + dd)
        + (u + β) ^ (-s.re - 4 - dd))
        = (u + β) ^ (2 * dd - s.re - 4) + 2 * (u + β) ^ (-s.re - 4) + (u + β) ^ (-2 * dd - s.re - 4) := by
      rw [add_mul, mul_add, mul_add]; have ha : ∀ (a b : ℝ), (u + β) ^ a * (u + β) ^ b = (u + β) ^ (a + b) := fun a b =>
        (Real.rpow_add ht a b).symm
      rw [ha, ha, ha, ha]; have c1 : dd + (-s.re - 4 + dd) = 2 * dd - s.re - 4 := by ring
      have c2 : dd + (-s.re - 4 - dd) = -s.re - 4 := by ring
      have c3 : -dd + (-s.re - 4 + dd) = -s.re - 4 := by ring
      have c4 : -dd + (-s.re - 4 - dd) = -2 * dd - s.re - 4 := by ring
      rw [c1, c2, c3, c4]; ring
    have h6 : (u + β) ^ (-z.re - 4) ≤ (u + β) ^ (-s.re - 4 + dd) + (u + β) ^ (-s.re - 4 - dd) := h5
    calc |((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12| * |Real.log (u + β)| * (u + β) ^ (-z.re - 4)
        ≤ ((1/360) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) * (u + β) ^ (-z.re - 4) := h1
      _ ≤ ((1/360) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) *
            ((u + β) ^ (-s.re - 4 + dd) + (u + β) ^ (-s.re - 4 - dd)) := by
          refine mul_le_mul_of_nonneg_left h6 ?_; have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); have := Real.rpow_pos_of_pos ht (-z.re - 4); positivity
      _ = bound u := by
          rw [hbound]
          linear_combination ((1/360)/dd) * hsplit
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd,
      HasDerivAt (fun z : ℂ => F z u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; set C : ℂ := ((((u : ℝ) + β : ℝ)) : ℂ) with hCdef; set Bv : ℂ := (((((Int.fract u) ^ 4 - 2 * (Int.fract u) ^ 3 + (Int.fract u) ^ 2 - 1 / 30) / 12 : ℝ)) : ℂ) with hBvdef; set Lg : ℂ := ((Real.log (u + β) : ℝ) : ℂ) with hLgdef; have hCne : C ≠ 0 := by rw [hCdef]; simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hu'
    have h1 : HasDerivAt (fun z : ℂ => (-z - 4)) (-1) z := by simpa using (hasDerivAt_id z).neg.sub_const 2
    have hlogc : Complex.log C = Lg := by rw [hCdef, hLgdef, ← Complex.ofReal_log (le_of_lt hu')]
    have h2 : HasDerivAt (fun z : ℂ => C ^ (-z - 4)) ((-1) * C ^ (-z - 4) * Lg) z := by have hh := HasDerivAt.const_cpow (c := C) h1 (Or.inl hCne); rw [hlogc] at hh; simpa [mul_comm, mul_assoc, mul_left_comm] using hh
    have h3 : HasDerivAt (fun z : ℂ => Bv * C ^ (-z - 4)) (Bv * ((-1) * C ^ (-z - 4) * Lg)) z :=
      h2.const_mul _
    have e1 : (fun z : ℂ => Bv * C ^ (-z - 4)) = (fun z : ℂ => F z u) := by funext w; simp only [hF, hCdef, hBvdef]
    have e2 : Bv * ((-1) * C ^ (-z - 4) * Lg) = F' z u := by simp only [hF', hCdef, hBvdef, hLgdef]; ring
    rw [e1, e2] at h3; exact h3
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s dd) (bound := bound)
    (μ := volume.restrict (Ioi (N:ℝ)))
    (Metric.ball_mem_nhds s hdd) (Eventually.of_forall hmeasBase) hFint hmeasF' hbdd
    hboundint hdiff
  exact hmain.2
lemma norm_B4f_integral_le {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -3 < s.re) :
    ‖∫ u in Ioi (N : ℝ), (((B4f u : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ)) ^ (-s - 4)‖ ≤
      (1 / 360) * (((N : ℝ) + β) ^ (-s.re - 3)) / (s.re + 3) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNβ : (0 : ℝ) < (N : ℝ) + β := by linarith
  have hexp : -s.re - 4 < -1 := by linarith
  have hdomInt : IntegrableOn (fun u : ℝ => (1 / 360) * (u + β) ^ (-s.re - 4)) (Ioi (N : ℝ)) :=
    (integrableOn_shift_rpow_z4q7 hN0 hβ hexp).const_mul _
  have hval : ∫ u in Ioi (N : ℝ), (1 / 360) * (u + β) ^ (-s.re - 4) =
      (1 / 360) * (((N : ℝ) + β) ^ (-s.re - 3)) / (s.re + 3) := by
    rw [integral_const_mul, integral_Ioi_shift_rpow_z4q7 hN0 hβ hexp]
    have e : -s.re - 4 + 1 = -s.re - 3 := by ring
    rw [e]
    have h1 : s.re + 3 ≠ 0 := by linarith
    have h3 : -s.re - 3 = -(s.re + 3) := by ring
    rw [h3, neg_div_neg_eq]
    ring
  rw [← hval]
  set f : ℝ → ℂ := fun u => (((B4f u : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ)) ^ (-s - 4) with hf
  have hnn : ∀ u ∈ Ioi (N : ℝ), ‖f u‖ = |B4f u| * (u + β) ^ (-s.re - 4) := by
    intro u hu
    rw [mem_Ioi] at hu
    have hup : 0 < u + β := by linarith [show (0 : ℝ) ≤ N by positivity]
    rw [hf]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    simp
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N : ℝ))) := by
    rw [hf]
    have hm : Measurable (fun u : ℝ => (((B4f u : ℝ)) : ℂ)) :=
      Complex.measurable_ofReal.comp continuous_B4f'.measurable
    have hmpow : Measurable (fun u : ℝ => ((((u + β : ℝ)) : ℂ)) ^ (-s - 4)) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact ((hm.mul hmpow).norm).aestronglyMeasurable
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N : ℝ))),
      ‖f u‖ ≤ (1 / 360) * (u + β) ^ (-s.re - 4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hup : 0 < u + β := by linarith [show (0 : ℝ) ≤ N by positivity]
    rw [hnn u (mem_Ioi.mpr hu)]
    have h1 := LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B4_le u
    have habs : |B4f u| ≤ 1 / 360 := by simpa [B4f] using h1
    have h2 : (0 : ℝ) ≤ (u + β) ^ (-s.re - 4) := Real.rpow_nonneg hup.le _
    nlinarith
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N : ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N : ℝ), f u‖ ≤ ∫ u in Ioi (N : ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle

lemma norm_B4f_log_integral_le {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), (((B4f u : ℝ)) : ℂ) * (-(((Real.log (u + β) : ℝ)) : ℂ)) *
      ((((u + β : ℝ)) : ℂ)) ^ (-s - 4)‖ ≤
      (1 / 180) * (((N : ℝ) + β) ^ (-s.re - 5 / 2)) / (s.re + 5 / 2) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNβ : (0 : ℝ) < (N : ℝ) + β := by linarith
  have hexp : -s.re - 7 / 2 < -1 := by linarith
  have hdomInt : IntegrableOn (fun u : ℝ => (1 / 180) * (u + β) ^ (-s.re - 7 / 2))
      (Ioi (N : ℝ)) :=
    (integrableOn_shift_rpow_z4q7 hN0 hβ hexp).const_mul _
  have hval : ∫ u in Ioi (N : ℝ), (1 / 180) * (u + β) ^ (-s.re - 7 / 2) =
      (1 / 180) * (((N : ℝ) + β) ^ (-s.re - 5 / 2)) / (s.re + 5 / 2) := by
    rw [integral_const_mul, integral_Ioi_shift_rpow_z4q7 hN0 hβ hexp]
    have e : -s.re - 7 / 2 + 1 = -s.re - 5 / 2 := by ring
    rw [e]
    have h1 : s.re + 5 / 2 ≠ 0 := by linarith
    have h3 : -s.re - 5 / 2 = -(s.re + 5 / 2) := by ring
    rw [h3, neg_div_neg_eq]
    ring
  rw [← hval]
  set f : ℝ → ℂ := fun u => (((B4f u : ℝ)) : ℂ) * (-(((Real.log (u + β) : ℝ)) : ℂ)) *
      ((((u + β : ℝ)) : ℂ)) ^ (-s - 4) with hf
  have hnn : ∀ u ∈ Ioi (N : ℝ), ‖f u‖ =
      |B4f u| * |Real.log (u + β)| * (u + β) ^ (-s.re - 4) := by
    intro u hu
    rw [mem_Ioi] at hu
    have hup : 0 < u + β := by linarith [show (0 : ℝ) ≤ N by positivity]
    rw [hf]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    simp
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N : ℝ))) := by
    rw [hf]
    have hm : Measurable (fun u : ℝ => (((B4f u : ℝ)) : ℂ)) :=
      Complex.measurable_ofReal.comp continuous_B4f'.measurable
    have hmlog : Measurable (fun u : ℝ => (-(((Real.log (u + β) : ℝ)) : ℂ))) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hmpow : Measurable (fun u : ℝ => ((((u + β : ℝ)) : ℂ)) ^ (-s - 4)) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact ((hm.mul hmlog).mul hmpow).norm.aestronglyMeasurable
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N : ℝ))),
      ‖f u‖ ≤ (1 / 180) * (u + β) ^ (-s.re - 7 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hup : 0 < u + β := by linarith [show (0 : ℝ) ≤ N by positivity]
    rw [hnn u (mem_Ioi.mpr hu)]
    have hB := LeanLab.HelfgottMajor.Feed1122ZetaEM4.abs_B4_le u
    have habs : |B4f u| ≤ 1 / 360 := by simpa [B4f] using hB
    have hlog := Real.log_le_rpow_div hup.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hlog' : Real.log (u + β) ≤ 2 * (u + β) ^ (1 / 2 : ℝ) := by
      have h1 : (u + β) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * (u + β) ^ (1 / 2 : ℝ) := by ring
      rwa [h1] at hlog
    have hNle : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogpos : 0 ≤ Real.log (u + β) := Real.log_nonneg (by linarith)
    have hlogabs : |Real.log (u + β)| ≤ 2 * (u + β) ^ (1 / 2 : ℝ) := by
      rw [abs_of_nonneg hlogpos]
      exact hlog'
    have hmul : |B4f u| * |Real.log (u + β)| ≤ (1 / 360) * (2 * (u + β) ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul habs hlogabs (abs_nonneg _) (by norm_num)
    calc |B4f u| * |Real.log (u + β)| * (u + β) ^ (-s.re - 4)
        ≤ ((1 / 360) * (2 * (u + β) ^ (1 / 2 : ℝ))) * (u + β) ^ (-s.re - 4) := by
          exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hup.le _)
      _ = (1 / 180) * (u + β) ^ (-s.re - 7 / 2) := by
          have hpow : (u + β) ^ (1 / 2 : ℝ) * (u + β) ^ (-s.re - 4) =
              (u + β) ^ (-s.re - 7 / 2) := by
            rw [← Real.rpow_add hup (1 / 2) (-s.re - 4)]
            congr 1
            ring
          calc ((1 / 360) * (2 * (u + β) ^ (1 / 2 : ℝ))) * (u + β) ^ (-s.re - 4)
              = (1 / 360) * 2 * ((u + β) ^ (1 / 2 : ℝ) * (u + β) ^ (-s.re - 4)) := by ring
            _ = (1 / 180) * (u + β) ^ (-s.re - 7 / 2) := by rw [hpow]; ring
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N : ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N : ℝ), f u‖ ≤ ∫ u in Ioi (N : ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle

noncomputable def RcoefC (a : ℕ) (s : ℂ) : ℂ :=
  ((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
    (19 : ℂ) * s / (12 * (((38 + a : ℕ)) : ℂ)) -
    s * (s + 1) * (s + 2) *
      (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))

noncomputable def RcoefC_deriv (a : ℕ) (s : ℂ) : ℂ :=
  -((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((s - 1) ^ 2)⁻¹ +
    (19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ)) -
    (3 * s ^ 2 + 6 * s + 2) *
      (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))

lemma hasDerivAt_nat_cpow_neg_k7q2 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((m : ℂ)) ^ (-z)) (-(Real.log m : ℂ) * ((m : ℂ)) ^ (-s)) s := by
  have hmc : ((m : ℂ)) ≠ 0 := by exact_mod_cast hm.ne'
  have h : HasDerivAt (fun z : ℂ => ((m : ℂ)) ^ (-z))
      (((m : ℂ)) ^ (-s) * Complex.log ((m : ℂ)) * (-1)) s := by
    simpa using (hasDerivAt_neg' s).const_cpow (c := ((m : ℂ))) (Or.inl hmc)
  have hlog : Complex.log ((m : ℂ)) = (Real.log m : ℂ) := by
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  convert h using 1
  rw [hlog]
  ring

lemma hasDerivAt_RcoefC (a : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (fun z : ℂ => RcoefC a z) (RcoefC_deriv a s) s := by
  have hMne : (((38 + a : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (38 + a : ℕ) ≠ 0 by omega)
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hinv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hden
    convert h using 1
    · funext z; simp only [id_eq, Pi.inv_apply]
    · simp only [id_eq, neg_div, one_div]
  have hlin : HasDerivAt (fun z : ℂ => (19 : ℂ) * z / (12 * (((38 + a : ℕ)) : ℂ)))
      ((19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ))) s := by
    have h1 : HasDerivAt (fun z : ℂ => (19 : ℂ) * z) (19 : ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (19 : ℂ)
    exact h1.div_const (12 * (((38 + a : ℕ)) : ℂ))
  have hpoly : HasDerivAt (fun z : ℂ => z * (z + 1) * (z + 2)) (3 * s ^ 2 + 6 * s + 2) s := by
    have h1 : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun z : ℂ => z + 1) 1 s := (hasDerivAt_id s).add_const 1
    have h3 : HasDerivAt (fun z : ℂ => z + 2) 1 s := (hasDerivAt_id s).add_const 2
    have h12 := h1.mul h2
    have h123 := h12.mul h3
    convert h123 using 1
    simp only [Pi.mul_apply]; ring
  have hconst : HasDerivAt (fun z : ℂ => (z * (z + 1) * (z + 2)) *
      (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))))
      ((3 * s ^ 2 + 6 * s + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))) s :=
    hpoly.mul_const _
  have htotal := ((hinv.const_mul ((((38 + a : ℕ)) : ℂ) / (19 : ℂ))).add_const (1 / 2) |>.add hlin).sub hconst
  convert htotal using 1
  · funext z
    simp only [RcoefC, Pi.add_apply, Pi.sub_apply]
  · simp only [RcoefC_deriv]; ring

noncomputable def main4_deriv (a : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range 2,
      (-(Real.log ((19 * n + a : ℕ) : ℝ) : ℂ)) * (((19 * n + a : ℕ)) : ℂ) ^ (-s)) +
    (-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ) * (((38 + a : ℕ)) : ℂ) ^ (-s)) * RcoefC a s +
    (((38 + a : ℕ)) : ℂ) ^ (-s) * RcoefC_deriv a s

lemma main4_eq_sum_RcoefC (a : ℕ) (s : ℂ) :
    main4 a s = (∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-s)) +
      (((38 + a : ℕ)) : ℂ) ^ (-s) * RcoefC a s := by
  simp only [main4, RcoefC]

lemma hasDerivAt_main4 (a : ℕ) (ha : 1 ≤ a) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (fun z : ℂ => main4 a z) (main4_deriv a s) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => ∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-z))
      (∑ n ∈ Finset.range 2,
        (-(Real.log ((19 * n + a : ℕ) : ℝ) : ℂ)) * (((19 * n + a : ℕ)) : ℂ) ^ (-s)) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    exact hasDerivAt_nat_cpow_neg_k7q2 (19 * n + a) (by omega) s
  have hMpos : 0 < 38 + a := by omega
  have hM := hasDerivAt_nat_cpow_neg_k7q2 (38 + a) hMpos s
  have hR := hasDerivAt_RcoefC a hs1
  have hprod := hM.mul hR
  have htot := hsum.add hprod
  convert htot using 1
  · funext z
    simp only [main4, RcoefC, Pi.add_apply, Pi.mul_apply]
  · simp only [main4_deriv]; ring

noncomputable def F4deriv (s : ℂ) : ℂ :=
  (Finset.Icc 1 19).sum (fun a => chi19 ((a : ℕ) : ZMod 19) * main4_deriv a s)

lemma hasDerivAt_F4 {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt F4 (F4deriv s) s := by
  unfold F4 F4deriv
  refine HasDerivAt.fun_sum ?_
  intro a ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  exact (hasDerivAt_main4 a ha1 hs1).const_mul (chi19 ((a : ℕ) : ZMod 19))

noncomputable def P4c (z : ℂ) : ℂ := z * (z + 1) * (z + 2) * (z + 3) / 2
noncomputable def P4c_deriv (z : ℂ) : ℂ := (4 * z ^ 3 + 18 * z ^ 2 + 22 * z + 6) / 2

noncomputable def J4log (a : ℕ) (s : ℂ) : ℂ :=
  ∫ u in Ioi (2 : ℝ), ((((B4f u : ℝ)) : ℂ)) * (-(((Real.log (u + (a : ℝ) / 19) : ℝ)) : ℂ)) *
    (((((u : ℝ) + (a : ℝ) / 19 : ℝ)) : ℂ)) ^ (-s - 4)

lemma hasDerivAt_J4 (a : ℕ) (ha1 : 1 ≤ a) {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt (fun z : ℂ => J4 a z) (J4log a s) s := by
  have hβ : (0 : ℝ) < (a : ℝ) / 19 := by
    have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    positivity
  have h := hasDerivAt_B4_integral_k7q2 (β := (a : ℝ) / 19) hβ 2 (s := s) hs
  simpa only [J4, J4log, B4f, Nat.cast_ofNat] using h

lemma hasDerivAt_P4c (s : ℂ) :
    HasDerivAt P4c (P4c_deriv s) s := by
  have h1 : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt (fun z : ℂ => z + 1) 1 s := (hasDerivAt_id s).add_const 1
  have h3 : HasDerivAt (fun z : ℂ => z + 2) 1 s := (hasDerivAt_id s).add_const 2
  have h4 : HasDerivAt (fun z : ℂ => z + 3) 1 s := (hasDerivAt_id s).add_const 3
  have hp := (((h1.mul h2).mul h3).mul h4).div_const 2
  convert hp using 1
  · funext z
    simp only [P4c, Pi.mul_apply]
  · simp only [P4c_deriv, Pi.mul_apply]; ring

noncomputable def E4deriv (s : ℂ) : ℂ :=
  (19 : ℂ) ^ (-s) *
    ((Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) *
          (-(P4c_deriv s) * J4 a s + (-(P4c s)) * J4log a s)) -
      (Real.log 19 : ℂ) *
        (Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c s) * J4 a s)))

lemma hasDerivAt_E4 {s : ℂ} (hs : -3 < s.re) :
    HasDerivAt E4 (E4deriv s) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) * (-(P4c z) * J4 a z)))
      ((Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) *
          (-(P4c_deriv s) * J4 a s + (-(P4c s)) * J4log a s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hP := (hasDerivAt_P4c s).neg
    have hJ := hasDerivAt_J4 a ha1 hs
    have hprod := hP.mul hJ
    convert hprod.const_mul (chi19 ((a : ℕ) : ZMod 19)) using 1
  have hq := hasDerivAt_nat_cpow_neg_k7q2 19 (by norm_num) s
  have htot := hq.mul hsum
  convert htot using 1
  · funext z
    simp only [E4, P4c, Pi.mul_apply]
    ring
  · simp only [E4deriv]
    ring_nf
    have hEqSum : (Finset.Icc 1 19).sum (fun x =>
          -(chi19 ((x : ℕ) : ZMod 19) * P4c_deriv s * J4 x s) -
            chi19 ((x : ℕ) : ZMod 19) * P4c s * J4log x s) =
        (Finset.Icc 1 19).sum (fun x =>
          -(P4c_deriv s * chi19 ((x : ℕ) : ZMod 19) * J4 x s) -
            P4c s * chi19 ((x : ℕ) : ZMod 19) * J4log x s) := by
      refine Finset.sum_congr rfl ?_
      intro x hx; ring
    rw [hEqSum]
    ring

lemma norm_c19_le : ‖c19‖ ≤ 8 / 5 := by
  have hsq : ‖c19‖ ^ 2 = (5 / 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c19]
  nlinarith [norm_nonneg c19]

lemma norm_c19_add_one_le : ‖c19 + 1‖ ≤ 9 / 4 := by
  have hsq : ‖c19 + 1‖ ^ 2 = (9 / 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c19]
  nlinarith [norm_nonneg (c19 + 1)]

lemma norm_c19_add_two_le : ‖c19 + 2‖ ≤ 3 := by
  have hsq : ‖c19 + 2‖ ^ 2 = (17 / 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c19]
  nlinarith [norm_nonneg (c19 + 2)]

lemma norm_c19_add_three_le : ‖c19 + 3‖ ≤ 4 := by
  have hsq : ‖c19 + 3‖ ^ 2 = (29 / 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c19]
  nlinarith [norm_nonneg (c19 + 3)]

lemma norm_P4c_c19_le : ‖P4c c19‖ ≤ 22 := by
  have h1 := norm_c19_le
  have h2 := norm_c19_add_one_le
  have h3 := norm_c19_add_two_le
  have h4 := norm_c19_add_three_le
  have hcalc : ‖P4c c19‖ = ‖c19‖ * ‖c19 + 1‖ * ‖c19 + 2‖ * ‖c19 + 3‖ / 2 := by
    simp only [P4c, norm_div, norm_mul]
    norm_num
  rw [hcalc]
  have hn0 : 0 ≤ ‖c19‖ := norm_nonneg _
  have hn1 : 0 ≤ ‖c19 + 1‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖c19 + 2‖ := norm_nonneg _
  have hn3 : 0 ≤ ‖c19 + 3‖ := norm_nonneg _
  calc ‖c19‖ * ‖c19 + 1‖ * ‖c19 + 2‖ * ‖c19 + 3‖ / 2
      ≤ (8 / 5) * (9 / 4) * 3 * 4 / 2 := by gcongr
    _ ≤ 22 := by norm_num

lemma norm_P4c_deriv_c19_le : ‖P4c_deriv c19‖ ≤ 52 := by
  have h1 := norm_c19_le
  have hcalc : ‖P4c_deriv c19‖ =
      ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19 + 6‖ / 2 := by
    simp only [P4c_deriv, norm_div]
    norm_num
  rw [hcalc]
  have hc2 : ‖c19‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hc3 : ‖c19‖ ^ 3 ≤ (8 / 5 : ℝ) ^ 3 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h1 3
  have ht1 : ‖(4 : ℂ) * c19 ^ 3‖ ≤ 4 * (8 / 5 : ℝ) ^ 3 := by
    rw [norm_mul, norm_pow]
    have h4n : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
    rw [h4n]
    exact mul_le_mul_of_nonneg_left hc3 (by norm_num)
  have ht2 : ‖(18 : ℂ) * c19 ^ 2‖ ≤ 18 * (8 / 5 : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow]
    have h18n : ‖(18 : ℂ)‖ = (18 : ℝ) := by norm_num
    rw [h18n]
    exact mul_le_mul_of_nonneg_left hc2 (by norm_num)
  have ht3 : ‖(22 : ℂ) * c19‖ ≤ 22 * (8 / 5) := by
    rw [norm_mul]
    have h22n : ‖(22 : ℂ)‖ = (22 : ℝ) := by norm_num
    rw [h22n]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have ht4 : ‖(6 : ℂ)‖ = 6 := by norm_num
  have htri : ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19 + 6‖ ≤
      ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19‖ + ‖(6 : ℂ)‖ := norm_add_le _ _
  have htri2 : ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19‖ ≤
      ‖4 * c19 ^ 3 + 18 * c19 ^ 2‖ + ‖22 * c19‖ := norm_add_le _ _
  have htri3 : ‖4 * c19 ^ 3 + 18 * c19 ^ 2‖ ≤ ‖4 * c19 ^ 3‖ + ‖18 * c19 ^ 2‖ := norm_add_le _ _
  have hsum : ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19 + 6‖ ≤
      4 * (8 / 5 : ℝ) ^ 3 + 18 * (8 / 5 : ℝ) ^ 2 + 22 * (8 / 5) + 6 := by
    linarith [htri, htri2, htri3, ht1, ht2, ht3, ht4]
  calc ‖4 * c19 ^ 3 + 18 * c19 ^ 2 + 22 * c19 + 6‖ / 2
      ≤ (4 * (8 / 5 : ℝ) ^ 3 + 18 * (8 / 5 : ℝ) ^ 2 + 22 * (8 / 5) + 6) / 2 := by
        exact div_le_div_of_nonneg_right hsum (by norm_num)
    _ ≤ 52 := by norm_num

lemma norm_19_rpow_neg_c19_le_quarter : ‖(19 : ℂ) ^ (-c19)‖ ≤ 1 / 4 := by
  have hbase : ((19 : ℂ)) = ((19 : ℝ) : ℂ) := by norm_num
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 19)]
  have hre : (-c19).re = -(1 / 2 : ℝ) := by simp [c19]
  rw [hre]
  have h19 : (0 : ℝ) < 19 := by norm_num
  have hsqrt : (4 : ℝ) ≤ Real.sqrt 19 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h1 : (19 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 19)⁻¹ := by
    rw [Real.rpow_neg h19.le, ← Real.sqrt_eq_rpow]
  rw [h1]
  have hpos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr h19
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hsqrt
  simpa only [one_div] using h

lemma log_19_le_three : Real.log (19 : ℝ) ≤ 3 := by
  have hpos : (0 : ℝ) < 19 := by norm_num
  rw [Real.log_le_iff_le_exp hpos]
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h3]
  have h1 := Real.exp_one_gt_d9
  have h19 : (19 : ℝ) ≤ (2.7182818283) ^ 3 := by norm_num
  calc (19 : ℝ) ≤ (2.7182818283) ^ 3 := h19
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3

lemma two_rpow_neg_three_k7q2 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

lemma rpow_neg_three_le_eighth_k7q2 {x : ℝ} (hx : 2 ≤ x) : x ^ (-3 : ℝ) ≤ 1 / 8 := by
  rw [← two_rpow_neg_three_k7q2]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)

lemma E4_norm_le : ‖E4 c19‖ ≤ 1 / 90 := by
  have hc_re : c19.re = 1 / 2 := by simp [c19]
  have hq := norm_19_rpow_neg_c19_le_quarter
  have hP := norm_P4c_c19_le
  have hJ : ∀ a ∈ Finset.Icc 1 19, ‖J4 a c19‖ ≤ 1 / 10080 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hβ : (0 : ℝ) < (a : ℝ) / 19 := by
      have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      positivity
    have hint := norm_B4f_integral_le (β := (a : ℝ) / 19) hβ 2
      (s := c19) (by rw [hc_re]; norm_num)
    simp only [Nat.cast_ofNat] at hint
    have hbase : (1 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / 19 := by positivity
      linarith
    have hbase2 : (2 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / 19 := by positivity
      linarith
    have hpow : ((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3) ≤ (1 / 8 : ℝ) := by
      rw [hc_re]
      have hx1 : (1 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by linarith
      have h1 : ((2 : ℝ) + (a : ℝ) / 19) ^ (-1 / 2 - 3 : ℝ) ≤
          ((2 : ℝ) + (a : ℝ) / 19) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : ((2 : ℝ) + (a : ℝ) / 19) ^ (-3 : ℝ) ≤ 1 / 8 :=
        rpow_neg_three_le_eighth_k7q2 hbase2
      linarith
    have hge : (7 : ℝ) / 2 ≤ c19.re + 3 := by rw [hc_re]; norm_num
    calc ‖J4 a c19‖
        ≤ (1 / 360) * (((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3)) / (c19.re + 3) := by
          simpa only [J4] using hint
      _ = (1 / 360) * ((((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3)) / (c19.re + 3)) := by ring
      _ ≤ (1 / 360) * ((1 / 8) / ((7 : ℝ) / 2)) := by
          gcongr
      _ = 1 / 10080 := by norm_num
  have hsum : ‖(Finset.Icc 1 19).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19)) * J4 a c19)‖ ≤
      22 * ((19 : ℝ) * (1 / 10080)) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 19, ‖chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19)) * J4 a c19‖)
        ≤ ∑ _a ∈ Finset.Icc 1 19, (22 * (1 / 10080) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul, norm_mul, norm_neg]
          have hχ := chi19.norm_le_one (a : ZMod 19)
          have h1 := hJ a ha
          have hP' := norm_P4c_c19_le
          calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * ‖P4c c19‖ * ‖J4 a c19‖
              ≤ 1 * 22 * (1 / 10080) := by
                gcongr
            _ = 22 * (1 / 10080) := by ring
      _ = (19 : ℝ) * (22 * (1 / 10080)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 22 * ((19 : ℝ) * (1 / 10080)) := by ring_nf; norm_num
  unfold E4
  rw [norm_mul]
  have hsum_pos : 0 ≤ 22 * ((19 : ℝ) * (1 / 10080)) := by positivity
  calc ‖(19 : ℂ) ^ (-c19)‖ *
        ‖(Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19)) * J4 a c19)‖
      ≤ (1 / 4) * (22 * ((19 : ℝ) * (1 / 10080))) := by
        exact mul_le_mul hq hsum (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 90 := by norm_num

lemma E4deriv_norm_le : ‖E4deriv c19‖ ≤ 1 / 10 := by
  have hc_re : c19.re = 1 / 2 := by simp [c19]
  have hq := norm_19_rpow_neg_c19_le_quarter
  have hP := norm_P4c_c19_le
  have hPd := norm_P4c_deriv_c19_le
  have hlogq := log_19_le_three
  have hJ : ∀ a ∈ Finset.Icc 1 19, ‖J4 a c19‖ ≤ 1 / 10080 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hβ : (0 : ℝ) < (a : ℝ) / 19 := by
      have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      positivity
    have hint := norm_B4f_integral_le (β := (a : ℝ) / 19) hβ 2
      (s := c19) (by rw [hc_re]; norm_num)
    simp only [Nat.cast_ofNat] at hint
    have hbase2 : (2 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / 19 := by positivity
      linarith
    have hpow : ((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3) ≤ (1 / 8 : ℝ) := by
      rw [hc_re]
      have hx1 : (1 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by linarith
      have h1 : ((2 : ℝ) + (a : ℝ) / 19) ^ (-1 / 2 - 3 : ℝ) ≤
          ((2 : ℝ) + (a : ℝ) / 19) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : ((2 : ℝ) + (a : ℝ) / 19) ^ (-3 : ℝ) ≤ 1 / 8 :=
        rpow_neg_three_le_eighth_k7q2 hbase2
      linarith
    have hge : (7 : ℝ) / 2 ≤ c19.re + 3 := by rw [hc_re]; norm_num
    calc ‖J4 a c19‖
        ≤ (1 / 360) * (((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3)) / (c19.re + 3) := by
          simpa only [J4] using hint
      _ = (1 / 360) * ((((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 3)) / (c19.re + 3)) := by ring
      _ ≤ (1 / 360) * ((1 / 8) / ((7 : ℝ) / 2)) := by gcongr
      _ = 1 / 10080 := by norm_num
  have hJlog : ∀ a ∈ Finset.Icc 1 19, ‖J4log a c19‖ ≤ 1 / 4320 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hβ : (0 : ℝ) < (a : ℝ) / 19 := by
      have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      positivity
    have hsre : 0 < c19.re := by rw [hc_re]; norm_num
    have hint := norm_B4f_log_integral_le (β := (a : ℝ) / 19) hβ 2 (by norm_num) (s := c19) hsre
    simp only [Nat.cast_ofNat] at hint
    have hbase2 : (2 : ℝ) ≤ (2 : ℝ) + (a : ℝ) / 19 := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / 19 := by positivity
      linarith
    have hpow : ((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 5 / 2) ≤ (1 / 8 : ℝ) := by
      rw [hc_re]
      have he : (-(1 / 2 : ℝ) - 5 / 2) = -3 := by norm_num
      rw [he]
      exact rpow_neg_three_le_eighth_k7q2 hbase2
    have hge : (3 : ℝ) ≤ c19.re + 5 / 2 := by rw [hc_re]; norm_num
    calc ‖J4log a c19‖
        ≤ (1 / 180) * (((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 5 / 2)) / (c19.re + 5 / 2) := by
          simpa only [J4log] using hint
      _ = (1 / 180) * ((((2 : ℝ) + (a : ℝ) / 19) ^ (-c19.re - 5 / 2)) / (c19.re + 5 / 2)) := by ring
      _ ≤ (1 / 180) * ((1 / 8) / 3) := by gcongr
      _ = 1 / 4320 := by norm_num
  have hsumJ : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 19 → (S.card : ℝ) ≤ 19 := by
    intro S hS
    have := Finset.card_le_card hS
    simpa using this
  -- bound the two sums
  have hS1 : ‖(Finset.Icc 1 19).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19))‖ ≤
      52 * ((19 : ℝ) * (1 / 10080)) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 19,
          ‖chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)‖)
        ≤ ∑ _a ∈ Finset.Icc 1 19, (52 * (1 / 10080) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul, norm_mul, norm_neg]
          have hχ := chi19.norm_le_one ((a : ℕ) : ZMod 19)
          have hJ1 := hJ a ha
          calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * (‖P4c_deriv c19‖ * ‖J4 a c19‖)
              ≤ 1 * (52 * (1 / 10080)) := by gcongr
            _ = 52 * (1 / 10080) := by ring
      _ = (19 : ℝ) * (52 * (1 / 10080)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 52 * ((19 : ℝ) * (1 / 10080)) := by ring_nf; norm_num
  have hS2 : ‖(Finset.Icc 1 19).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19))‖ ≤
      22 * ((19 : ℝ) * (1 / 4320)) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 19,
          ‖chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19)‖)
        ≤ ∑ _a ∈ Finset.Icc 1 19, (22 * (1 / 4320) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul, norm_mul, norm_neg]
          have hχ := chi19.norm_le_one ((a : ℕ) : ZMod 19)
          have hJ1 := hJlog a ha
          calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * (‖P4c c19‖ * ‖J4log a c19‖)
              ≤ 1 * (22 * (1 / 4320)) := by gcongr
            _ = 22 * (1 / 4320) := by ring
      _ = (19 : ℝ) * (22 * (1 / 4320)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 22 * ((19 : ℝ) * (1 / 4320)) := by ring_nf; norm_num
  have hS0 : ‖(Finset.Icc 1 19).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖ ≤
      22 * ((19 : ℝ) * (1 / 10080)) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 19,
          ‖chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19)‖)
        ≤ ∑ _a ∈ Finset.Icc 1 19, (22 * (1 / 10080) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          rw [norm_mul, norm_mul, norm_neg]
          have hχ := chi19.norm_le_one ((a : ℕ) : ZMod 19)
          have hJ1 := hJ a ha
          calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * (‖P4c c19‖ * ‖J4 a c19‖)
              ≤ 1 * (22 * (1 / 10080)) := by gcongr
            _ = 22 * (1 / 10080) := by ring
      _ = (19 : ℝ) * (22 * (1 / 10080)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 22 * ((19 : ℝ) * (1 / 10080)) := by ring_nf; norm_num
  have hinner : ‖(Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) *
          (-(P4c_deriv c19) * J4 a c19 + (-(P4c c19)) * J4log a c19)) -
      (Real.log 19 : ℂ) *
        (Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖ ≤
      52 * ((19 : ℝ) * (1 / 10080)) + 22 * ((19 : ℝ) * (1 / 4320)) +
        3 * (22 * ((19 : ℝ) * (1 / 10080))) := by
    have hsplit : (Finset.Icc 1 19).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) *
          (-(P4c_deriv c19) * J4 a c19 + (-(P4c c19)) * J4log a c19)) =
        (Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
        (Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha; ring
    rw [hsplit]
    have hnormlog : ‖(Real.log 19 : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 19)], hlogq⟩
    calc ‖((Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
        (Finset.Icc 1 19).sum (fun a =>
          chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19))) -
        (Real.log 19 : ℂ) *
          (Finset.Icc 1 19).sum (fun a =>
            chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖
        ≤ ‖(Finset.Icc 1 19).sum (fun a =>
            chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19))‖ +
          ‖(Finset.Icc 1 19).sum (fun a =>
            chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19))‖ +
          ‖(Real.log 19 : ℂ) *
            (Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖ := by
          have h1 := norm_add_le
            ((Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
             (Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19)))
            (-((Real.log 19 : ℂ) *
              (Finset.Icc 1 19).sum (fun a =>
                chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))))
          have h2 := norm_add_le
            ((Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)))
            ((Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19)))
          have habs : ‖-((Real.log 19 : ℂ) *
              (Finset.Icc 1 19).sum (fun a =>
                chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19)))‖ =
              ‖(Real.log 19 : ℂ) *
                (Finset.Icc 1 19).sum (fun a =>
                  chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖ := norm_neg _
          have hrew : ((Finset.Icc 1 19).sum (fun a =>
                chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
              (Finset.Icc 1 19).sum (fun a =>
                chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19))) -
              (Real.log 19 : ℂ) *
                (Finset.Icc 1 19).sum (fun a =>
                  chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19)) =
              ((Finset.Icc 1 19).sum (fun a =>
                  chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
                (Finset.Icc 1 19).sum (fun a =>
                  chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19))) +
                (-((Real.log 19 : ℂ) *
                  (Finset.Icc 1 19).sum (fun a =>
                    chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19)))) := by ring
          rw [hrew]
          have h3 := norm_add_le
            ((Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c_deriv c19) * J4 a c19)) +
             (Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4log a c19)))
            (-((Real.log 19 : ℂ) *
              (Finset.Icc 1 19).sum (fun a =>
                chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))))
          rw [habs] at h3
          linarith
      _ ≤ 52 * ((19 : ℝ) * (1 / 10080)) + 22 * ((19 : ℝ) * (1 / 4320)) +
          3 * (22 * ((19 : ℝ) * (1 / 10080))) := by
        have hlogmul : ‖(Real.log 19 : ℂ) *
            (Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖ ≤
            3 * (22 * ((19 : ℝ) * (1 / 10080))) := by
          rw [norm_mul]
          exact mul_le_mul hnormlog hS0 (norm_nonneg _) (by norm_num)
        linarith [hS1, hS2, hlogmul]
  unfold E4deriv
  rw [norm_mul]
  calc ‖(19 : ℂ) ^ (-c19)‖ *
        ‖(Finset.Icc 1 19).sum (fun a =>
            chi19 ((a : ℕ) : ZMod 19) *
              (-(P4c_deriv c19) * J4 a c19 + (-(P4c c19)) * J4log a c19)) -
          (Real.log 19 : ℂ) *
            (Finset.Icc 1 19).sum (fun a =>
              chi19 ((a : ℕ) : ZMod 19) * (-(P4c c19) * J4 a c19))‖
      ≤ (1 / 4) * (52 * ((19 : ℝ) * (1 / 10080)) + 22 * ((19 : ℝ) * (1 / 4320)) +
          3 * (22 * ((19 : ℝ) * (1 / 10080)))) := by
        exact mul_le_mul hq hinner (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 10 := by norm_num



/-! ### Part 6: rational approximation, error bounds, and the counterexample -/

def gadd (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 + w.1, z.2 + w.2)
def gsub (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 - w.1, z.2 - w.2)
def gmul (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gscale (c : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (c * z.1, c * z.2)
def ginv (z : ℚ × ℚ) : ℚ × ℚ := (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))

def cQ : ℚ × ℚ := ((1 : ℚ) / 2, (3 : ℚ) / 2)
def inv1Q : ℚ × ℚ := ginv (gsub cQ (1, 0))

lemma TC_gadd (z w : ℚ × ℚ) : TC (gadd z w) = TC z + TC w := by
  simpa only [TC, gadd] using pair_add_toC_z4q7 z w

lemma TC_gsub (z w : ℚ × ℚ) : TC (gsub z w) = TC z - TC w := by
  simpa only [TC, gsub] using pair_sub_toC_z4q7 z w

lemma TC_gmul (z w : ℚ × ℚ) : TC (gmul z w) = TC z * TC w := by
  simpa only [TC, gmul] using pair_mul_toC_z4q7 z w

lemma TC_gscale (c : ℚ) (z : ℚ × ℚ) : TC (gscale c z) = (c : ℂ) * TC z := by
  simpa only [TC, gscale] using pair_scale_toC_z4q7 c z

lemma TC_ginv (z : ℚ × ℚ) (hz : TC z ≠ 0) : TC (ginv z) = (TC z)⁻¹ := by
  simpa only [TC, ginv] using pair_inv_toC_z4q7 z hz

lemma TC_cQ : TC cQ = c19 := by
  simp [TC, cQ, c19]

lemma TC_pair_zero (q : ℚ) : TC ((q, 0) : ℚ × ℚ) = (q : ℂ) := by
  simp [TC]

lemma TC_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) :
    TC (s.sum f) = s.sum (fun a => TC (f a)) := by
  simpa only [TC] using pair_sum_toC_z4q7 s f

lemma c19_sub_one_ne_zero : c19 - 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [c19] at hre
  norm_num at hre

lemma TC_inv1Q : TC inv1Q = (c19 - 1)⁻¹ := by
  unfold inv1Q
  have hsub : TC (gsub cQ (1, 0)) = c19 - 1 := by
    rw [TC_gsub, TC_cQ]
    simp [TC]
  rw [TC_ginv _ (by rw [hsub]; exact c19_sub_one_ne_zero), hsub]

def RcoefQ (a : ℕ) : ℚ × ℚ :=
  let M : ℕ := 38 + a
  let A : ℚ := (M : ℚ) / 19
  let Bc : ℚ := 19 / (12 * (M : ℚ))
  let R0 : ℚ × ℚ := gadd (gadd (gscale A inv1Q) ((1 / 2 : ℚ), 0)) (gscale Bc cQ)
  let poly : ℚ × ℚ := gmul cQ (gmul (gadd cQ (1, 0)) (gadd cQ (2, 0)))
  let extra : ℚ × ℚ := gscale (-((19 : ℚ) ^ 3) / (720 * (M : ℚ) ^ 3)) poly
  gadd R0 extra

def RcoefQ' (a : ℕ) : ℚ × ℚ :=
  let M : ℕ := 38 + a
  let A : ℚ := (M : ℚ) / 19
  let Bc : ℚ := 19 / (12 * (M : ℚ))
  let R1 : ℚ × ℚ := gadd (gscale (-A) (gmul inv1Q inv1Q)) ((Bc, 0) : ℚ × ℚ)
  let poly1 : ℚ × ℚ := gadd (gadd (gscale 3 (gmul cQ cQ)) (gscale 6 cQ)) ((2, 0) : ℚ × ℚ)
  let extra1 : ℚ × ℚ := gscale (-((19 : ℚ) ^ 3) / (720 * (M : ℚ) ^ 3)) poly1
  gadd R1 extra1

lemma TC_RcoefQ (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    TC (RcoefQ a) = RcoefC a c19 := by
  have hM : (((38 + a : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (38 + a : ℕ) ≠ 0 by omega)
  unfold RcoefQ RcoefC
  simp only [TC_gadd, TC_gmul, TC_gscale, TC_inv1Q, TC_cQ]
  push_cast
  ring

lemma TC_RcoefQ' (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    TC (RcoefQ' a) = RcoefC_deriv a c19 := by
  have hM : (((38 + a : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (38 + a : ℕ) ≠ 0 by omega)
  unfold RcoefQ' RcoefC_deriv
  simp only [TC_gadd, TC_gmul, TC_gscale, TC_inv1Q, TC_cQ, TC_pair_zero]
  push_cast
  have hc : c19 - 1 ≠ 0 := c19_sub_one_ne_zero
  have hpow : (c19 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hMne : (12 : ℂ) * (((38 + a : ℕ)) : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num); exact hM
  have hMcube : (720 : ℂ) * ((((38 + a : ℕ)) : ℂ) ^ 3) ≠ 0 := by
    apply mul_ne_zero (by norm_num); exact pow_ne_zero 3 hM
  have h456 : (456 : ℂ) + (((a : ℕ)) : ℂ) * 12 ≠ 0 := by
    have hh := hMne
    convert hh using 1
    push_cast; ring
  have hpoly : (54872 : ℂ) + (((a : ℕ)) : ℂ) * 4332 +
      (((a : ℕ)) : ℂ) ^ 2 * 114 + (((a : ℕ)) : ℂ) ^ 3 ≠ 0 := by
    have hh := pow_ne_zero 3 hM
    convert hh using 1
    push_cast; ring
  have hpoly720 : (720 : ℂ) * ((54872 : ℂ) + (((a : ℕ)) : ℂ) * 4332 +
      (((a : ℕ)) : ℂ) ^ 2 * 114 + (((a : ℕ)) : ℂ) ^ 3) ≠ 0 :=
    mul_ne_zero (by norm_num) hpoly
  field_simp [hc, hpow, h456, hpoly, hpoly720, hMne, hMcube, hM]
  ring

def v4Q (a : ℕ) : ℚ × ℚ :=
  let M : ℕ := 38 + a
  gadd (gadd (B19 a) (B19 (19 + a))) (gmul (B19 M) (RcoefQ a))

def v4Q' (a : ℕ) : ℚ × ℚ :=
  let M : ℕ := 38 + a
  let t1 : ℚ × ℚ := gscale (-(LC19 a)) (B19 a)
  let t2 : ℚ × ℚ := gscale (-(LC19 (19 + a))) (B19 (19 + a))
  let t3 : ℚ × ℚ := gscale (-(LC19 M)) (gmul (B19 M) (RcoefQ a))
  let t4 : ℚ × ℚ := gmul (B19 M) (RcoefQ' a)
  gadd (gadd (gadd t1 t2) t3) t4

def Pbox0Q : ℚ × ℚ :=
  (Finset.Icc 1 18).sum (fun a => gscale (chi19sign a) (v4Q a))

def Pbox1Q : ℚ × ℚ :=
  (Finset.Icc 1 18).sum (fun a => gscale (chi19sign a) (v4Q' a))

lemma norm_c19_sub_one_ge_one : (1 : ℝ) ≤ ‖c19 - 1‖ := by
  have hsq : ‖c19 - 1‖ ^ 2 = (5 / 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c19]
  nlinarith [norm_nonneg (c19 - 1)]

lemma norm_c19_sub_one_inv_le_one : ‖(c19 - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ norm_c19_sub_one_ge_one

lemma norm_RcoefC_c19_le_four (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    ‖RcoefC a c19‖ ≤ 4 := by
  have hMlo : (38 : ℝ) + a ≥ 39 := by
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    linarith
  have hMpos : (0 : ℝ) < (((38 + a : ℕ)) : ℝ) := by
    have : (0 : ℕ) < 38 + a := by omega
    exact_mod_cast this
  have hMge19 : (19 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by
    have hh : (38 : ℕ) ≤ 38 + a := by omega
    have : (38 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by exact_mod_cast hh
    norm_num at this ⊢; linarith
  have hA : ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ)‖ ≤ 3 := by
    rw [norm_div]
    have h1 : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
    have h2 : ‖(19 : ℂ)‖ = (19 : ℝ) := by norm_num
    rw [h1, h2]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 19)]
    have haR : (a : ℝ) ≤ 18 := by exact_mod_cast ha18
    have hle : (((38 + a : ℕ)) : ℝ) ≤ 56 := by
      have hh : 38 + a ≤ 56 := by omega
      exact_mod_cast hh
    linarith
  have hinv := norm_c19_sub_one_inv_le_one
  have h1 : ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹‖ ≤ 3 := by
    rw [norm_mul]
    calc ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ)‖ * ‖(c19 - 1)⁻¹‖
        ≤ 3 * 1 := mul_le_mul hA hinv (norm_nonneg _) (by norm_num)
      _ = 3 := by ring
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hBc : ‖(19 : ℂ) * c19 / (12 * (((38 + a : ℕ)) : ℂ))‖ ≤ 1 / 10 := by
    rw [norm_div, norm_mul]
    have h19 : ‖(19 : ℂ)‖ = 19 := by norm_num
    have h12M : ‖(12 : ℂ) * (((38 + a : ℕ)) : ℂ)‖ = 12 * (((38 + a : ℕ)) : ℝ) := by
      rw [norm_mul]
      have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
      have hM : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
      rw [h12, hM]
    rw [h19, h12M]
    rw [div_le_iff₀ (by positivity)]
    have hc := norm_c19_le
    have hcR : ‖c19‖ ≤ (8 : ℝ) / 5 := by linarith
    have hM39 : (39 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by
      have hh : 39 ≤ 38 + a := by omega
      exact_mod_cast hh
    have hMp : (0 : ℝ) < (((38 + a : ℕ)) : ℝ) := by linarith
    nlinarith [norm_nonneg c19]
  have hExtra : ‖c19 * (c19 + 1) * (c19 + 2) *
      (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ ≤ 1 / 100 := by
    rw [norm_mul, norm_mul, norm_mul]
    have hc0 : ‖c19‖ ≤ 2 := by linarith [norm_c19_le]
    have hc1 : ‖c19 + 1‖ ≤ 3 := by linarith [norm_c19_add_one_le]
    have hc2 : ‖c19 + 2‖ ≤ 4 := by linarith [norm_c19_add_two_le]
    have hscalar : ‖((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))‖ ≤ 1 / 5000 := by
      rw [norm_div, norm_pow, norm_mul, norm_pow]
      have h19n : ‖(19 : ℂ)‖ = 19 := by norm_num
      have h720n : ‖(720 : ℂ)‖ = 720 := by norm_num
      have hMn : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
      rw [h19n, h720n, hMn]
      rw [div_le_iff₀ (by positivity)]
      have hM39 : (39 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by
        have hh : 39 ≤ 38 + a := by omega
        exact_mod_cast hh
      have hcube : (39 : ℝ) ^ 3 ≤ (((38 + a : ℕ)) : ℝ) ^ 3 := by
        exact pow_le_pow_left₀ (by norm_num) hM39 3
      have hcalc : (19 : ℝ) ^ 3 ≤ ((1 : ℝ) / 5000) * (720 * (((38 + a : ℕ)) : ℝ) ^ 3) := by
        nlinarith [hcube]
      norm_num at hcalc ⊢
      exact hcalc
    have hprod : ‖c19‖ * ‖c19 + 1‖ * ‖c19 + 2‖ ≤ 24 := by
      have h01 : ‖c19‖ * ‖c19 + 1‖ ≤ 2 * 3 :=
        mul_le_mul hc0 hc1 (norm_nonneg _) (by norm_num)
      have h012 : ‖c19‖ * ‖c19 + 1‖ * ‖c19 + 2‖ ≤ (2 * 3) * 4 :=
        mul_le_mul h01 hc2 (norm_nonneg _) (by norm_num)
      norm_num at h012 ⊢
      exact h012
    calc ‖c19‖ * ‖c19 + 1‖ * ‖c19 + 2‖ *
          ‖((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))‖
        ≤ 24 * (1 / 5000) := mul_le_mul hprod hscalar (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  unfold RcoefC
  have htri1 : ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹ + 1 / 2 +
      (19 : ℂ) * c19 / (12 * (((38 + a : ℕ)) : ℂ)) -
      c19 * (c19 + 1) * (c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ ≤
      ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ +
      ‖(19 : ℂ) * c19 / (12 * (((38 + a : ℕ)) : ℂ))‖ +
      ‖c19 * (c19 + 1) * (c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ := by
    have hA := norm_add_le
      ((((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹ + 1 / 2 +
        (19 : ℂ) * c19 / (12 * (((38 + a : ℕ)) : ℂ)))
      (-(c19 * (c19 + 1) * (c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))))
    have hB := norm_add_le
      ((((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹ + 1 / 2)
      ((19 : ℂ) * c19 / (12 * (((38 + a : ℕ)) : ℂ)))
    have hC := norm_add_le
      ((((38 + a : ℕ)) : ℂ) / (19 : ℂ) * (c19 - 1)⁻¹)
      (1 / 2 : ℂ)
    simp only [norm_neg] at hA
    rw [← sub_eq_add_neg] at hA
    linarith
  linarith [h1, h2, hBc, hExtra, htri1]

lemma norm_RcoefC_deriv_c19_le_four (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    ‖RcoefC_deriv a c19‖ ≤ 4 := by
  have hMge19 : (19 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by
    have hh : (38 : ℕ) ≤ 38 + a := by omega
    have : (38 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by exact_mod_cast hh
    norm_num at this ⊢; linarith
  have hM39 : (39 : ℝ) ≤ (((38 + a : ℕ)) : ℝ) := by
    have hh : 39 ≤ 38 + a := by omega
    exact_mod_cast hh
  have hMpos : (0 : ℝ) < (((38 + a : ℕ)) : ℝ) := by linarith
  have hA : ‖(((38 + a : ℕ)) : ℂ) / (19 : ℂ)‖ ≤ 3 := by
    rw [norm_div]
    have h1 : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
    have h2 : ‖(19 : ℂ)‖ = (19 : ℝ) := by norm_num
    rw [h1, h2]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 19)]
    have hle : (((38 + a : ℕ)) : ℝ) ≤ 56 := by
      have hh : 38 + a ≤ 56 := by omega
      exact_mod_cast hh
    linarith
  have hinv1 := norm_c19_sub_one_inv_le_one
  have hinv2 : ‖((c19 - 1) ^ 2)⁻¹‖ ≤ 1 := by
    rw [← inv_pow, norm_pow]
    have h1 : 0 ≤ ‖(c19 - 1)⁻¹‖ := norm_nonneg _
    have h2 : ‖(c19 - 1)⁻¹‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h1 hinv1 2
    norm_num at h2 ⊢; exact h2
  have h1 : ‖-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹‖ ≤ 3 := by
    rw [norm_mul, norm_neg, norm_div]
    have h1' : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
    have h2' : ‖(19 : ℂ)‖ = (19 : ℝ) := by norm_num
    rw [h1', h2']
    have hAle : (((38 + a : ℕ)) : ℝ) / 19 ≤ 3 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 19)]
      have hle : (((38 + a : ℕ)) : ℝ) ≤ 56 := by
        have hh : 38 + a ≤ 56 := by omega
        exact_mod_cast hh
      linarith
    calc (((38 + a : ℕ)) : ℝ) / 19 * ‖((c19 - 1) ^ 2)⁻¹‖
        ≤ 3 * 1 := mul_le_mul hAle hinv2 (norm_nonneg _) (by norm_num)
      _ = 3 := by ring
  have hBc : ‖(19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ))‖ ≤ 1 / 10 := by
    rw [norm_div, norm_mul]
    have h19 : ‖(19 : ℂ)‖ = 19 := by norm_num
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    have hM : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
    rw [h19, h12, hM]
    rw [div_le_iff₀ (by positivity)]
    have hMp : (0 : ℝ) < (((38 + a : ℕ)) : ℝ) := by linarith
    nlinarith
  have hExtra : ‖(3 * c19 ^ 2 + 6 * c19 + 2) *
      (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ ≤ 1 / 100 := by
    rw [norm_mul]
    have hpoly : ‖3 * c19 ^ 2 + 6 * c19 + 2‖ ≤ 20 := by
      have h1t : ‖(3 : ℂ) * c19 ^ 2‖ ≤ 3 * (8 / 5 : ℝ) ^ 2 := by
        rw [norm_mul, norm_pow]
        have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3]
        have := pow_le_pow_left₀ (norm_nonneg c19) norm_c19_le 2
        nlinarith
      have h2t : ‖(6 : ℂ) * c19‖ ≤ 6 * (8 / 5) := by
        rw [norm_mul]
        have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
        rw [h6]
        exact mul_le_mul_of_nonneg_left norm_c19_le (by norm_num)
      have h3t : ‖(2 : ℂ)‖ = 2 := by norm_num
      have htri1 : ‖3 * c19 ^ 2 + 6 * c19‖ ≤ ‖3 * c19 ^ 2‖ + ‖(6 : ℂ) * c19‖ := norm_add_le _ _
      have htri2 : ‖3 * c19 ^ 2 + 6 * c19 + 2‖ ≤ ‖3 * c19 ^ 2 + 6 * c19‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      nlinarith
    have hscalar : ‖((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))‖ ≤ 1 / 5000 := by
      rw [norm_div, norm_pow, norm_mul, norm_pow]
      have h19n : ‖(19 : ℂ)‖ = 19 := by norm_num
      have h720n : ‖(720 : ℂ)‖ = 720 := by norm_num
      have hMn : ‖(((38 + a : ℕ)) : ℂ)‖ = (((38 + a : ℕ)) : ℝ) := by rw [Complex.norm_natCast]
      rw [h19n, h720n, hMn]
      rw [div_le_iff₀ (by positivity)]
      have hcube : (39 : ℝ) ^ 3 ≤ (((38 + a : ℕ)) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hM39 3
      have hcalc : (19 : ℝ) ^ 3 ≤ ((1 : ℝ) / 5000) * (720 * (((38 + a : ℕ)) : ℝ) ^ 3) := by
        nlinarith [hcube]
      norm_num at hcalc ⊢
      exact hcalc
    calc ‖3 * c19 ^ 2 + 6 * c19 + 2‖ *
          ‖((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))‖
        ≤ 20 * (1 / 5000) := mul_le_mul hpoly hscalar (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  unfold RcoefC_deriv
  have htri : ‖-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹ +
      (19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ)) -
      (3 * c19 ^ 2 + 6 * c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ ≤
      ‖-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹‖ +
      ‖(19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ))‖ +
      ‖(3 * c19 ^ 2 + 6 * c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))‖ := by
    have h1 := norm_add_le
      (-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹ +
        (19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ)))
      (-((3 * c19 ^ 2 + 6 * c19 + 2) *
        (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ))))))
    have h2 := norm_add_le
      (-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹)
      ((19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ)))
    simp only [norm_neg] at h1
    rw [show -((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹ +
        (19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ)) -
        (3 * c19 ^ 2 + 6 * c19 + 2) *
          (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))) =
        (-((((38 + a : ℕ)) : ℂ) / (19 : ℂ)) * ((c19 - 1) ^ 2)⁻¹ +
          (19 : ℂ) / (12 * (((38 + a : ℕ)) : ℂ))) +
        (-((3 * c19 ^ 2 + 6 * c19 + 2) *
          (((19 : ℂ) ^ (3 : ℕ)) / (720 * ((((38 + a : ℕ)) : ℂ) ^ (3 : ℕ)))))) by ring]
    linarith
  linarith [h1, hBc, hExtra, htri]

lemma P1_approx_err (m : ℕ) (hm1 : 1 ≤ m) (hm57 : m ≤ 57) :
    ‖(-(Real.log (m : ℝ) : ℂ)) * ((m : ℂ) ^ (-c19)) -
      (-(LC19 m : ℂ)) * TC (B19 m)‖ ≤ 1 / 8000 := by
  by_cases hm : m = 1
  · subst hm
    have h1 : (1 : ℂ) ^ (-c19) = 1 := Complex.one_cpow _
    norm_num [LC19, B19, TC, h1]
  · have hm2 : 2 ≤ m := by omega
    have hB := B19_approx m hm1 hm57
    have hlog := LC19_approx m hm1 hm57
    have hLCabs := LC19_abs_le_five m hm1 hm57
    have hnorm := nat_cpow_neg_c19_norm_le_one m (by omega)
    set a : ℂ := -(Real.log (m : ℝ) : ℂ)
    set a' : ℂ := -(LC19 m : ℂ)
    set b : ℂ := ((m : ℂ) ^ (-c19))
    set b' : ℂ := TC (B19 m)
    have ha : ‖a - a'‖ ≤ 1 / 10000000 := by
      have h : a - a' = -(((Real.log (m : ℝ) - (LC19 m : ℝ)) : ℝ) : ℂ) := by
        dsimp only [a, a']; push_cast; ring
      rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact hlog
    have ha' : ‖a'‖ ≤ 5 := by
      have h : a' = -((LC19 m : ℝ) : ℂ) := by dsimp only [a']; push_cast; ring
      rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact hLCabs
    have hdecomp : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    rw [hdecomp]
    calc ‖(a - a') * b + a' * (b - b')‖ ≤ ‖(a - a') * b‖ + ‖a' * (b - b')‖ :=
          norm_add_le _ _
      _ = ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 / 10000000) * 1 + 5 * (1 / 50000) := by
          apply add_le_add
          · exact mul_le_mul ha hnorm (norm_nonneg _) (by norm_num)
          · exact mul_le_mul ha' hB (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 8000 := by norm_num

lemma main4_approx_err (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    ‖main4 a c19 - TC (v4Q a)‖ ≤ 6 / 50000 := by
  have hB1 := B19_approx a (by omega) (by omega)
  have hB2 := B19_approx (19 + a) (by omega) (by omega)
  have hBM := B19_approx (38 + a) (by omega) (by omega)
  have hspec := TC_RcoefQ a ha1 ha18
  have hR := norm_RcoefC_c19_le_four a ha1 ha18
  rw [main4_eq_sum_RcoefC]
  have hsum2 : (∑ n ∈ Finset.range 2, (((19 * n + a : ℕ)) : ℂ) ^ (-c19)) =
      ((a : ℂ) ^ (-c19)) + (((19 + a : ℕ)) : ℂ) ^ (-c19) := by
    simp [Finset.sum_range_succ]
  rw [hsum2]
  simp only [v4Q, TC_gadd, TC_gmul, hspec]
  have hsplit : ((a : ℂ) ^ (-c19) + (((19 + a : ℕ)) : ℂ) ^ (-c19) +
      (((38 + a : ℕ)) : ℂ) ^ (-c19) * RcoefC a c19) -
      (TC (B19 a) + TC (B19 (19 + a)) + TC (B19 (38 + a)) * RcoefC a c19) =
      (((a : ℂ) ^ (-c19) - TC (B19 a)) +
        (((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))) +
      ((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC a c19 := by
    ring
  rw [hsplit]
  have htri : ‖(((a : ℂ) ^ (-c19) - TC (B19 a)) +
        (((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))) +
      ((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC a c19‖ ≤
      ‖((a : ℂ) ^ (-c19) - TC (B19 a)) +
        (((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))‖ +
      ‖((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC a c19‖ :=
    norm_add_le _ _
  have htri2 : ‖((a : ℂ) ^ (-c19) - TC (B19 a)) +
        (((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))‖ ≤
      ‖((a : ℂ) ^ (-c19) - TC (B19 a))‖ +
        ‖(((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))‖ := by
    have h := norm_add_le ((a : ℂ) ^ (-c19) - TC (B19 a))
      ((((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a)))
    simpa only [add_sub_assoc] using h
  have hmul : ‖((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC a c19‖ ≤
      (1 / 50000) * 4 := by
    rw [norm_mul]
    exact mul_le_mul hBM hR (norm_nonneg _) (by norm_num)
  have h1 : ‖((a : ℂ) ^ (-c19) - TC (B19 a))‖ ≤ 1 / 50000 := by
    simpa only [Nat.cast_ofNat, Nat.cast_add] using hB1
  have h2 : ‖(((19 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (19 + a))‖ ≤ 1 / 50000 := by
    simpa only [Nat.cast_ofNat, Nat.cast_add] using hB2
  linarith

lemma F4_approx_err : ‖F4 c19 - TC Pbox0Q‖ ≤ 1 / 400 := by
  have hI : Finset.Icc 1 19 = insert 19 (Finset.Icc 1 18) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor <;> intro h <;> omega
  have hF4 : F4 c19 = (Finset.Icc 1 18).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * main4 a c19) := by
    unfold F4
    rw [hI, Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp [chi19_natCast_self]
  rw [hF4]
  unfold Pbox0Q
  rw [TC_finset_sum, ← Finset.sum_sub_distrib]
  have hsum : (Finset.Icc 1 18).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * main4 a c19 - TC (gscale (chi19sign a) (v4Q a))) =
      (Finset.Icc 1 18).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) * (main4 a c19 - TC (v4Q a))) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha18 : a ≤ 18 := (Finset.mem_Icc.mp ha).2
    rw [chi19_val a ha1 ha18]
    rw [TC_gscale]
    have hcast : ((chi19sign a : ℚ) : ℂ) = chi19 ((a : ℕ) : ZMod 19) :=
      (chi19_val a ha1 ha18).symm
    rw [hcast]
    ring
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc (∑ a ∈ Finset.Icc 1 18,
        ‖chi19 ((a : ℕ) : ZMod 19) * (main4 a c19 - TC (v4Q a))‖)
      ≤ ∑ _a ∈ Finset.Icc 1 18, (6 / 50000 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha18 : a ≤ 18 := (Finset.mem_Icc.mp ha).2
        rw [norm_mul]
        calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * ‖main4 a c19 - TC (v4Q a)‖
            ≤ 1 * (6 / 50000) := by
              exact mul_le_mul (chi19.norm_le_one _)
                (main4_approx_err a ha1 ha18) (norm_nonneg _) (by norm_num)
          _ = 6 / 50000 := by ring
    _ = (18 : ℝ) * (6 / 50000) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 400 := by norm_num

lemma main4_deriv_approx_err (a : ℕ) (ha1 : 1 ≤ a) (ha18 : a ≤ 18) :
    ‖main4_deriv a c19 - TC (v4Q' a)‖ ≤ 1 / 1000 := by
  have hB1 := B19_approx a (by omega) (by omega)
  have hB2 := B19_approx (19 + a) (by omega) (by omega)
  have hBM := B19_approx (38 + a) (by omega) (by omega)
  have h1err := P1_approx_err a (by omega) (by omega)
  have h2err := P1_approx_err (19 + a) (by omega) (by omega)
  have hMerr := P1_approx_err (38 + a) (by omega) (by omega)
  have hspec := TC_RcoefQ a ha1 ha18
  have hspec' := TC_RcoefQ' a ha1 ha18
  have hR := norm_RcoefC_c19_le_four a ha1 ha18
  have hRd := norm_RcoefC_deriv_c19_le_four a ha1 ha18
  have hBMnorm := B19_norm_le_two (38 + a) (by omega) (by omega)
  unfold main4_deriv
  have hsum2 : (∑ n ∈ Finset.range 2,
      (-(Real.log ((19 * n + a : ℕ) : ℝ) : ℂ)) * (((19 * n + a : ℕ)) : ℂ) ^ (-c19)) =
      (-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) +
      (-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum2]
  simp only [v4Q', TC_gadd, TC_gmul, TC_gscale, hspec, hspec']
  have hneg : ∀ r : ℚ, ((↑(-r) : ℂ)) = -(r : ℂ) := by
    intro r; push_cast; ring
  simp only [hneg]
  have hsplit : (-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) +
      (-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) +
      (-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ) * (((38 + a : ℕ)) : ℂ) ^ (-c19)) * RcoefC a c19 +
      (((38 + a : ℕ)) : ℂ) ^ (-c19) * RcoefC_deriv a c19 -
      ((-(LC19 a : ℂ)) * TC (B19 a) +
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a)) +
        (-(LC19 (38 + a) : ℂ)) * (TC (B19 (38 + a)) * RcoefC a c19) +
        TC (B19 (38 + a)) * RcoefC_deriv a c19) =
      ((-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)) +
      ((-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))) +
      (((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19) +
      (((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC_deriv a c19) := by
    ring
  rw [hsplit]
  have htri : ‖(((-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)) +
      ((-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))) +
      (((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19) +
      (((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC_deriv a c19))‖ ≤
      ‖(-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)‖ +
      ‖(-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))‖ +
      ‖(((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19)‖ +
      ‖(((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC_deriv a c19)‖ := by
    have h1 := norm_add_le
      (((-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)) +
        ((-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
          (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))) +
        (((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
          (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19))
      (((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC_deriv a c19)
    have h2 := norm_add_le
      (((-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)) +
        ((-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
          (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))))
      (((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19)
    have h3 := norm_add_le
      ((-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a))
      ((-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a)))
    linarith
  have hmul1 : ‖((-(Real.log (((38 + a : ℕ)) : ℝ) : ℂ)) * (((38 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (38 + a) : ℂ)) * TC (B19 (38 + a))) * RcoefC a c19‖ ≤
      (1 / 8000) * 4 := by
    rw [norm_mul]
    exact mul_le_mul hMerr hR (norm_nonneg _) (by norm_num)
  have hmul2 : ‖(((((38 + a : ℕ)) : ℂ) ^ (-c19) - TC (B19 (38 + a))) * RcoefC_deriv a c19)‖ ≤
      (1 / 50000) * 4 := by
    rw [norm_mul]
    exact mul_le_mul hBM hRd (norm_nonneg _) (by norm_num)
  have h1' : ‖(-(Real.log (a : ℝ) : ℂ)) * ((a : ℂ) ^ (-c19)) -
        (-(LC19 a : ℂ)) * TC (B19 a)‖ ≤ 1 / 8000 := h1err
  have h2' : ‖(-(Real.log ((19 + a : ℕ) : ℝ) : ℂ)) * (((19 + a : ℕ)) : ℂ) ^ (-c19) -
        (-(LC19 (19 + a) : ℂ)) * TC (B19 (19 + a))‖ ≤ 1 / 8000 := h2err
  linarith

lemma F4deriv_approx_err : ‖F4deriv c19 - TC Pbox1Q‖ ≤ 1 / 50 := by
  have hI : Finset.Icc 1 19 = insert 19 (Finset.Icc 1 18) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor <;> intro h <;> omega
  have hF4 : F4deriv c19 = (Finset.Icc 1 18).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * main4_deriv a c19) := by
    unfold F4deriv
    rw [hI, Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp [chi19_natCast_self]
  rw [hF4]
  unfold Pbox1Q
  rw [TC_finset_sum, ← Finset.sum_sub_distrib]
  have hsum : (Finset.Icc 1 18).sum (fun a =>
      chi19 ((a : ℕ) : ZMod 19) * main4_deriv a c19 - TC (gscale (chi19sign a) (v4Q' a))) =
      (Finset.Icc 1 18).sum (fun a =>
        chi19 ((a : ℕ) : ZMod 19) * (main4_deriv a c19 - TC (v4Q' a))) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha18 : a ≤ 18 := (Finset.mem_Icc.mp ha).2
    rw [chi19_val a ha1 ha18, TC_gscale]
    have hcast : ((chi19sign a : ℚ) : ℂ) = chi19 ((a : ℕ) : ZMod 19) :=
      (chi19_val a ha1 ha18).symm
    rw [hcast]
    ring
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc (∑ a ∈ Finset.Icc 1 18,
        ‖chi19 ((a : ℕ) : ZMod 19) * (main4_deriv a c19 - TC (v4Q' a))‖)
      ≤ ∑ _a ∈ Finset.Icc 1 18, (1 / 1000 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha18 : a ≤ 18 := (Finset.mem_Icc.mp ha).2
        rw [norm_mul]
        calc ‖chi19 ((a : ℕ) : ZMod 19)‖ * ‖main4_deriv a c19 - TC (v4Q' a)‖
            ≤ 1 * (1 / 1000) := by
              exact mul_le_mul (chi19.norm_le_one _)
                (main4_deriv_approx_err a ha1 ha18) (norm_nonneg _) (by norm_num)
          _ = 1 / 1000 := by ring
    _ = (18 : ℝ) * (1 / 1000) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 50 := by norm_num



/-! ### Part 7: rational certification bounds and the counterexample theorems -/

lemma Pbox0Q_sq_lower : ((1 / 50 : ℚ) ^ 2) ≤ Pbox0Q.1 ^ 2 + Pbox0Q.2 ^ 2 := by
  decide +kernel

lemma Pbox0Q_sq_upper : Pbox0Q.1 ^ 2 + Pbox0Q.2 ^ 2 ≤ ((1 / 40 : ℚ) ^ 2) := by
  decide +kernel

lemma Pbox1Q_sq_lower : ((5 / 4 : ℚ) ^ 2) ≤ Pbox1Q.1 ^ 2 + Pbox1Q.2 ^ 2 := by
  decide +kernel

lemma Pbox0Q_norm_lower : (1 / 50 : ℝ) ≤ ‖TC Pbox0Q‖ := by
  simpa using norm_ge_of_rat_sq_counter Pbox0Q (L := (1 / 50 : ℚ)) (by norm_num) Pbox0Q_sq_lower

lemma Pbox0Q_norm_upper : ‖TC Pbox0Q‖ ≤ 1 / 40 := by
  simpa using norm_le_of_rat_sq_counter Pbox0Q (U := (1 / 40 : ℚ)) (by norm_num) Pbox0Q_sq_upper

lemma Pbox1Q_norm_lower : (5 / 4 : ℝ) ≤ ‖TC Pbox1Q‖ := by
  simpa using norm_ge_of_rat_sq_counter Pbox1Q (L := (5 / 4 : ℚ)) (by norm_num) Pbox1Q_sq_lower

lemma c19_ne_one : c19 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [c19] at him

lemma c19_re_pos : (0 : ℝ) < c19.re := by simp [c19]

lemma neg_three_lt_c19_re : (-3 : ℝ) < c19.re := by simp [c19]; norm_num

lemma deriv_LFunction_chi19 :
    deriv (DirichletCharacter.LFunction chi19) c19 = F4deriv c19 + E4deriv c19 := by
  have heq : (fun s : ℂ => DirichletCharacter.LFunction chi19 s) =ᶠ[𝓝 c19]
      fun z => F4 z + E4 z := by
    filter_upwards [Metric.ball_mem_nhds c19 (by norm_num : (0 : ℝ) < 1 / 5)] with z hz
    have hzball := Metric.mem_ball.mp hz
    have hdist : ‖z - c19‖ < 1 / 5 := by
      simpa [dist_eq_norm, norm_sub_rev] using hzball
    have hre : (3 / 10 : ℝ) < z.re := by
      have habs := Complex.abs_re_le_norm (z - c19)
      have hre_eq : (z - c19).re = z.re - 1 / 2 := by simp [c19]
      rw [hre_eq] at habs
      have hlow := (abs_le.mp habs).1
      linarith
    have hzre : 0 < z.re := by linarith
    have hzne : z ≠ 1 := by
      intro hz1
      subst hz1
      have hd : ‖(1 : ℂ) - c19‖ < 1 / 5 := hdist
      have hrev : ‖(1 : ℂ) - c19‖ = ‖c19 - 1‖ := norm_sub_rev _ _
      have hge := norm_c19_sub_one_ge_one
      linarith
    exact LFunction_eq_F4_plus_E4 hzre hzne
  have hsum : HasDerivAt (fun z => F4 z + E4 z) (F4deriv c19 + E4deriv c19) c19 :=
    (hasDerivAt_F4 c19_ne_one).add (hasDerivAt_E4 neg_three_lt_c19_re)
  rw [heq.deriv_eq, hsum.deriv]

lemma LFunction_chi19_deriv_lower :
    (1 : ℝ) ≤ ‖deriv (DirichletCharacter.LFunction chi19) c19‖ := by
  rw [deriv_LFunction_chi19]
  have hF4low : (5 / 4 : ℝ) - 1 / 50 ≤ ‖F4deriv c19‖ := by
    have htri := abs_norm_sub_norm_le (TC Pbox1Q) (F4deriv c19)
    have hdist : ‖TC Pbox1Q - F4deriv c19‖ = ‖F4deriv c19 - TC Pbox1Q‖ := norm_sub_rev _ _
    have hdiff : ‖TC Pbox1Q‖ - ‖F4deriv c19‖ ≤ ‖F4deriv c19 - TC Pbox1Q‖ := by
      rw [← hdist]
      exact (abs_le.mp htri).2
    linarith [hdiff, F4deriv_approx_err, Pbox1Q_norm_lower]
  have htr : ‖F4deriv c19 + E4deriv c19‖ ≥
      ‖F4deriv c19‖ - ‖E4deriv c19‖ := by
    have h := norm_sub_le (F4deriv c19 + E4deriv c19) (E4deriv c19)
    have heq : (F4deriv c19 + E4deriv c19) - E4deriv c19 = F4deriv c19 := by ring
    rw [heq] at h
    linarith
  linarith [hF4low, E4deriv_norm_le, htr]

lemma LFunction_chi19_norm_bounds :
    (1 / 200 : ℝ) ≤ ‖DirichletCharacter.LFunction chi19 c19‖ ∧
      ‖DirichletCharacter.LFunction chi19 c19‖ ≤ 1 / 25 := by
  have heq : DirichletCharacter.LFunction chi19 c19 = F4 c19 + E4 c19 :=
    LFunction_eq_F4_plus_E4 c19_re_pos c19_ne_one
  have hlow : (1 / 50 : ℝ) - 1 / 400 - 1 / 90 ≤ ‖F4 c19 + E4 c19‖ := by
    have htri := abs_norm_sub_norm_le (TC Pbox0Q) (F4 c19)
    have hdist : ‖TC Pbox0Q - F4 c19‖ = ‖F4 c19 - TC Pbox0Q‖ := norm_sub_rev _ _
    have h2 : ‖F4 c19‖ ≥ ‖TC Pbox0Q‖ - ‖F4 c19 - TC Pbox0Q‖ := by
      have hle := (abs_le.mp htri).2
      rw [hdist] at hle
      linarith
    have h3 : ‖F4 c19 + E4 c19‖ ≥ ‖F4 c19‖ - ‖E4 c19‖ := by
      have hh := norm_sub_le (F4 c19 + E4 c19) (E4 c19)
      have hh2 : (F4 c19 + E4 c19) - E4 c19 = F4 c19 := by ring
      rw [hh2] at hh
      linarith
    linarith [h2, h3, Pbox0Q_norm_lower, F4_approx_err, E4_norm_le]
  have hup : ‖F4 c19 + E4 c19‖ ≤ 1 / 40 + 1 / 400 + 1 / 90 := by
    have h1 := norm_add_le (F4 c19) (E4 c19)
    have h2 : ‖F4 c19‖ ≤ ‖TC Pbox0Q‖ + ‖F4 c19 - TC Pbox0Q‖ := by
      have h := norm_add_le (TC Pbox0Q) (F4 c19 - TC Pbox0Q)
      have hh : TC Pbox0Q + (F4 c19 - TC Pbox0Q) = F4 c19 := by ring
      rw [hh] at h
      exact h
    linarith [h1, h2, Pbox0Q_norm_upper, F4_approx_err, E4_norm_le]
  rw [heq]
  constructor
  · linarith
  · linarith

lemma chi19_logDeriv_gt :
    0.5 * Real.log (19 : ℝ) + 11.7 <
      ‖logDeriv (DirichletCharacter.LFunction chi19) c19‖ := by
  have hb := LFunction_chi19_norm_bounds
  have hLpos : 0 < ‖DirichletCharacter.LFunction chi19 c19‖ := by linarith [hb.1]
  have hratio : (25 : ℝ) ≤ ‖logDeriv (DirichletCharacter.LFunction chi19) c19‖ := by
    rw [logDeriv_apply, norm_div, le_div_iff₀ hLpos]
    nlinarith [LFunction_chi19_deriv_lower, hb.2]
  have hlog19 := log_19_le_three
  have hbound : 0.5 * Real.log (19 : ℝ) + 11.7 < 25 := by linarith
  linarith

lemma c19_mem_border :
    c19 ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ) := by
  have hmid : (⟨(1 / 2 : ℝ), (3 / 2 : ℝ)⟩ : ℂ) ∈
      RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3 / 2 : ℝ)⟩ : ℂ) := by
    norm_num [RectangleBorder, Complex.mem_reProdIm, Set.uIcc_of_le]
  have hc : c19 = (⟨(1 / 2 : ℝ), (3 / 2 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp [c19]
  rwa [hc]

lemma chi19_logDeriv_target_gt :
    0.5 * Real.log (19 : ℝ) + 11.7 <
      ‖logDeriv (fun s : ℂ => if chi19 = 1 then
          DirichletCharacter.LFunctionTrivChar₁ 19 s
        else DirichletCharacter.LFunction chi19 s) c19‖ := by
  have hfun : (fun s : ℂ => if chi19 = 1 then
        DirichletCharacter.LFunctionTrivChar₁ 19 s
      else DirichletCharacter.LFunction chi19 s) = DirichletCharacter.LFunction chi19 := by
    funext s
    rw [if_neg chi19_ne_one]
  rw [hfun]
  exact chi19_logDeriv_gt


theorem border_logDeriv_le_of_half_le_one_false :
    ¬ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
        1/2 ≤ u.re → u.re ≤ 1 →
        ‖logDeriv (fun s => if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
          else DirichletCharacter.LFunction χ s) u‖ ≤ 0.5 * Real.log (q : ℝ) + 11.7) := by
  intro h
  have hre1 : (1 / 2 : ℝ) ≤ c19.re := by simp [c19]
  have hre2 : c19.re ≤ 1 := by simp [c19]; norm_num
  have hb := h 19 chi19 chi19_primitive c19 c19_mem_border hre1 hre2
  have hgt := chi19_logDeriv_target_gt
  linarith

theorem border_logDeriv_le_of_nonneg_le_half_false :
    ¬ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
        0 ≤ u.re → u.re ≤ 1/2 →
        ‖logDeriv (fun s => if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
          else DirichletCharacter.LFunction χ s) u‖ ≤ 0.5 * Real.log (q : ℝ) + 11.7) := by
  intro h
  have hre1 : (0 : ℝ) ≤ c19.re := by simp [c19]
  have hre2 : c19.re ≤ 1 / 2 := by simp [c19]
  have hb := h 19 chi19 chi19_primitive c19 c19_mem_border hre1 hre2
  have hgt := chi19_logDeriv_target_gt
  linarith

end Counter19


/-- The leaf theorem `border_logDeriv_le_of_nonneg_le_half` is false as stated. -/
theorem not_border_logDeriv_le_of_nonneg_le_half :
    ¬ (type_of% @LeanLab.HelfgottMajor.SplitStripCount.border_logDeriv_le_of_nonneg_le_half) :=
  Counter19.border_logDeriv_le_of_nonneg_le_half_false
