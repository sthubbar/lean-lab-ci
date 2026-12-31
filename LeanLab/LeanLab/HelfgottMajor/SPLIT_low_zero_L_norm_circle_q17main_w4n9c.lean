import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle_q17_w4n9c

/-!
# Auxiliary grid bound at conductor 17 (chat tag w4n9c)
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real Set
open MeasureTheory Filter Topology HurwitzZeta
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux

set_option maxHeartbeats 16000000 in
theorem grid_bound_17_w4n9c (χ : DirichletCharacter ℂ 17) (hχ : χ.IsPrimitive)
    (ρ₀ : ℂ) (hLρ : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hdρ : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (kk : ℤ) (hkk : |kk| ≤ 16) :
    ‖DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * kk / 16))‖ ≤ 7 / 2 := by
  -- basic constants and rational pair operations
  let tQ : ℚ := 39131 / 100000
  let cQ : ℚ × ℚ := (1 / 2, tQ)
  let cC : ℂ := ⟨(1 / 2 : ℝ), (39131 / 100000 : ℝ)⟩
  let Rrad : ℝ := 101 / 100
  let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
  let gadd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2)
  let gsub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2)
  let gscale : ℚ → ℚ × ℚ → ℚ × ℚ := fun r z => (r * z.1, r * z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z m => Nat.rec (1, 0) (fun _ acc => gmul z acc) m
  let ginv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
  let DQ : ℚ := 16777216
  let roundD : ℚ × ℚ → ℚ × ℚ := fun z => ((⌊DQ * z.1⌋ : ℚ) / DQ, (⌊DQ * z.2⌋ : ℚ) / DQ)
  let ltab : ℕ → ℚ := fun n => match n with
      | 1 => ((0 : ℚ) / 131072)
      | 2 => ((90852 : ℚ) / 131072)
      | 3 => ((143997 : ℚ) / 131072)
      | 4 => ((181704 : ℚ) / 131072)
      | 5 => ((210952 : ℚ) / 131072)
      | 6 => ((234849 : ℚ) / 131072)
      | 7 => ((255054 : ℚ) / 131072)
      | 8 => ((272557 : ℚ) / 131072)
      | 9 => ((287995 : ℚ) / 131072)
      | 10 => ((301804 : ℚ) / 131072)
      | 11 => ((314297 : ℚ) / 131072)
      | 12 => ((325702 : ℚ) / 131072)
      | 13 => ((336193 : ℚ) / 131072)
      | 14 => ((345907 : ℚ) / 131072)
      | 15 => ((354950 : ℚ) / 131072)
      | 16 => ((363409 : ℚ) / 131072)
      | 17 => ((371355 : ℚ) / 131072)
      | 18 => ((378847 : ℚ) / 131072)
      | 19 => ((385934 : ℚ) / 131072)
      | 20 => ((392657 : ℚ) / 131072)
      | 21 => ((399052 : ℚ) / 131072)
      | 22 => ((405149 : ℚ) / 131072)
      | 23 => ((410975 : ℚ) / 131072)
      | 24 => ((416554 : ℚ) / 131072)
      | 25 => ((421904 : ℚ) / 131072)
      | 26 => ((427045 : ℚ) / 131072)
      | 27 => ((431992 : ℚ) / 131072)
      | 28 => ((436759 : ℚ) / 131072)
      | 29 => ((441358 : ℚ) / 131072)
      | 30 => ((445802 : ℚ) / 131072)
      | 31 => ((450100 : ℚ) / 131072)
      | 32 => ((454261 : ℚ) / 131072)
      | 33 => ((458294 : ℚ) / 131072)
      | 34 => ((462207 : ℚ) / 131072)
      | 35 => ((466007 : ℚ) / 131072)
      | 36 => ((469699 : ℚ) / 131072)
      | 37 => ((473290 : ℚ) / 131072)
      | 38 => ((476786 : ℚ) / 131072)
      | 39 => ((480190 : ℚ) / 131072)
      | 40 => ((483509 : ℚ) / 131072)
      | 41 => ((486745 : ℚ) / 131072)
      | 42 => ((489904 : ℚ) / 131072)
      | 43 => ((492988 : ℚ) / 131072)
      | 44 => ((496001 : ℚ) / 131072)
      | 45 => ((498947 : ℚ) / 131072)
      | 46 => ((501828 : ℚ) / 131072)
      | 47 => ((504647 : ℚ) / 131072)
      | 48 => ((507406 : ℚ) / 131072)
      | 49 => ((510109 : ℚ) / 131072)
      | 50 => ((512757 : ℚ) / 131072)
      | 51 => ((515352 : ℚ) / 131072)
      | _ => 0
  let TC : ℚ × ℚ → ℂ := fun z => ((z.1 : ℚ) : ℂ) + ((z.2 : ℚ) : ℂ) * Complex.I
  let cbox : ℚ × ℚ → ℕ → ℚ × ℚ := fun S n =>
    let wQ := gscale (-(1 / 16)) (gmul S (ltab n, 0))
    let P := (Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow wQ j))
    let r1 := roundD (gmul P P)
    let r2 := roundD (gmul r1 r1)
    let r3 := roundD (gmul r2 r2)
    roundD (gmul r3 r3)
  -- log bounds for ltab
  have hlogtab_gen : ∀ n : ℕ, 2 ≤ n → n ≤ 51 →
      |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n hn2 hn51
    have hg := logC_bound_tight_z4q7 n hn2 (by omega)
    let glog : ℚ := ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0)) n
    have hg' : |Real.log n - (glog : ℝ)| ≤ 1 / 10000000 := by simpa only [glog] using hg
    have hclose_q : |glog - ltab n| ≤ (9 / 1000000 : ℚ) := by
      dsimp only [glog, ltab]
      interval_cases n <;> decide +kernel
    have hclose : |(glog : ℝ) - (ltab n : ℝ)| ≤ 9 / 1000000 := by
      have hR : ((|glog - ltab n| : ℚ) : ℝ) ≤ (((9 / 1000000 : ℚ)) : ℝ) := by exact_mod_cast hclose_q
      rw [Rat.cast_abs] at hR
      norm_num at hR
      exact hR
    have hsum := abs_sub_le (Real.log n) (glog : ℝ) (ltab n : ℝ)
    have hstep : |Real.log n - (glog : ℝ)| + |(glog : ℝ) - (ltab n : ℝ)| ≤ 1 / 100000 :=
      (add_le_add hg' hclose).trans (by norm_num)
    exact hsum.trans hstep
  have hlogtab1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hlabs_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |ltab n| ≤ (4 : ℚ) := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlabs : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |(ltab n : ℝ)| ≤ 4 := by
    intro n h1 h51
    have hq := hlabs_q n h1 h51
    have hR : ((|ltab n| : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by exact_mod_cast hq
    rw [Rat.cast_abs] at hR
    simpa using hR
  have hlpos_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → (0 : ℚ) ≤ ltab n := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlpos : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → 0 ≤ (ltab n : ℝ) := by
    intro n h1 h51
    have hq := hlpos_q n h1 h51
    have hR : ((0 : ℚ) : ℝ) ≤ (ltab n : ℝ) := by exact_mod_cast hq
    simpa using hR
  have hlogtab : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n h1 h51
    rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Real.log_one]; norm_num [ltab]
    · exact hlogtab_gen n (by omega) h51
  -- cbox approximation
  have hcbox_err : ∀ (S : ℚ × ℚ) (n : ℕ), 1 ≤ n → n ≤ 51 →
      0 ≤ S.1 → S.1 ≤ 1 → -2 ≤ S.2 → S.2 ≤ 2 → S.1 ^ 2 + S.2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-(((S.1 : ℚ) : ℂ) + ((S.2 : ℚ) : ℂ) * Complex.I)) - TC (cbox S n)‖ ≤ 1 / 10000 := by
    intro S n hn1 hn51 hσ0 hσ1 ht0 ht1 hSnorm
    have hl0 : (0 : ℚ) ≤ ltab n := hlpos_q n hn1 hn51
    have hl4 : ltab n ≤ (4 : ℚ) := (abs_le.mp (hlabs_q n hn1 hn51)).2
    have h := cpow_box_error_k7q2 n hn1 S (ltab n) hσ0 hσ1 ht0 ht1
      (hlogtab n hn1 hn51) hl0 hl4 hSnorm
    simpa only [cbox, TC, gmul, gscale, gpow, DQ, roundD] using h
  -- root of unity boxes for order 16
  let rootBox16 : ℚ × ℚ := (184775906 / 200000000, 76536685 / 200000000)
  let rootBox32 : ℚ × ℚ := (4113712 / 4194304, 818268 / 4194304)
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 16)
  let nu17 : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 14 | 3 => 1 | 4 => 12 | 5 => 5 | 6 => 15
      | 7 => 11 | 8 => 10 | 9 => 2 | 10 => 3 | 11 => 7 | 12 => 13
      | 13 => 4 | 14 => 9 | 15 => 6 | 16 => 8 | _ => 0
  let chiBox17 : ℕ → ℕ → ℚ × ℚ := fun m a => gpow rootBox16 ((m * nu17 a) % 16)
  have hroot16_norm : ‖TC rootBox16‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := rootBox16) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox16])
    have h' : ‖TC rootBox16‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hroot16_err : ‖zroot - TC rootBox16‖ ≤ 1 / 10000000 := by
    have hroot := root16_error_w4n9c
    have hr_eq : TC rootBox16 =
        ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
          (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [TC, rootBox16] <;> norm_num
    rw [hr_eq]
    simpa only [zroot] using hroot
  have hchi_err : ∀ m a, 1 ≤ m → m ≤ 15 → 1 ≤ a → a ≤ 16 →
      ‖zroot ^ ((m * nu17 a) % 16) - TC (chiBox17 m a)‖ ≤ 1 / 500000 := by
    intro m a hm1 hm15 ha1 ha16
    have hz : ‖zroot‖ = 1 := by
      dsimp only [zroot]
      rw [show 2 * Real.pi * Complex.I / 16 =
        (((2 * Real.pi / 16 : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpow := chi_pow_box_error_k7q2 (z := zroot) (w := TC rootBox16)
      (n := (m * nu17 a) % 16) (by omega) hz hroot16_norm hroot16_err
    have hbox : TC (chiBox17 m a) = (TC rootBox16) ^ ((m * nu17 a) % 16) := by
      dsimp only [chiBox17]
      have h := pair_pow_toC_z4q7 rootBox16 ((m * nu17 a) % 16)
      simpa only [TC, gmul, gpow] using h
    simpa only [hbox] using hpow
  let ζ32 : ℂ := Complex.exp ((((Real.pi / 16 : ℝ) : ℂ)) * Complex.I)
  have hrootBox32_norm : ‖TC rootBox32‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := rootBox32) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox32])
    have h' : ‖TC rootBox32‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hrootBox32 : ‖ζ32 - TC rootBox32‖ ≤ 1 / 5000000 := by
    simpa only [ζ32, TC, rootBox32] using rootBox32_error_k7q2
  let Spos : ℕ → ℚ × ℚ := fun m => match m with
      | 0 => ((197919 / 131072 : ℚ), (25645 / 65536 : ℚ))
      | 1 => ((195375 / 131072 : ℚ), (19279 / 32768 : ℚ))
      | 2 => ((93921 / 65536 : ℚ), (50975 / 65536 : ℚ))
      | 3 => ((21951 / 16384 : ℚ), (62419 / 65536 : ℚ))
      | 4 => ((159145 / 131072 : ℚ), (144899 / 131072 : ℚ))
      | 5 => ((34771 / 32768 : ℚ), (80681 / 65536 : ℚ))
      | 6 => ((116197 / 131072 : ℚ), (43399 / 32768 : ℚ))
      | 7 => ((91363 / 131072 : ℚ), (181129 / 131072 : ℚ))
      | 8 => ((1 / 2 : ℚ), (183673 / 131072 : ℚ))
      | 9 => ((39709 / 131072 : ℚ), (181129 / 131072 : ℚ))
      | 10 => ((14875 / 131072 : ℚ), (43399 / 32768 : ℚ))
      | 11 => ((-2003 / 32768 : ℚ), (80681 / 65536 : ℚ))
      | 12 => ((-28073 / 131072 : ℚ), (144899 / 131072 : ℚ))
      | 13 => ((-5567 / 16384 : ℚ), (62419 / 65536 : ℚ))
      | 14 => ((-28385 / 65536 : ℚ), (101951 / 131072 : ℚ))
      | 15 => ((-64303 / 131072 : ℚ), (19279 / 32768 : ℚ))
      | 16 => ((-66847 / 131072 : ℚ), (25645 / 65536 : ℚ))
      | _ => (0, 0)
  have hSpos_close : ∀ m : ℕ, m ≤ 16 →
      ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖ ≤ 1 / 50000 := by
    intro m hm
    have hcirc : circleMap cC Rrad (π * (m : ℝ) / 16) =
        cC + ((Rrad : ℝ) : ℂ) * (ζ32 ^ m) := by
      simp only [circleMap, ζ32]
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hz_norm : ‖ζ32‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hpow : ‖ζ32 ^ m - TC (gpow rootBox32 m)‖ ≤ 1 / 200000 := by
      have hbox : TC (gpow rootBox32 m) = (TC rootBox32) ^ m := by
        simpa only [TC, gmul, gpow] using pair_pow_toC_z4q7 rootBox32 m
      rw [hbox]
      have h := norm_pow_sub_pow_le_bound_k7q2 ζ32 (TC rootBox32) m
        (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        (by rw [hz_norm]; norm_num)
        hrootBox32_norm
      have hmR : (m : ℝ) ≤ 16 := by exact_mod_cast hm
      have hpowle : (1 + 1 / 100000 : ℝ) ^ m ≤ (1 + 1 / 100000) ^ 16 :=
        pow_le_pow_right₀ (by norm_num) hm
      have h1 : (m : ℝ) * (1 + 1 / 100000) ^ m ≤
          (16 : ℝ) * (1 + 1 / 100000) ^ 16 :=
        mul_le_mul hmR hpowle (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hrootBox32 (norm_nonneg _) (by positivity)
      refine h.trans ?_
      refine h2.trans ?_
      norm_num
    let dbox : ℚ × ℚ := (1 / 2 + (101 / 100) * (gpow rootBox32 m).1 - (Spos m).1,
      39131 / 100000 + (101 / 100) * (gpow rootBox32 m).2 - (Spos m).2)
    have hdiff_pair : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := by
      dsimp only [TC, dbox, cC, Rrad]
      apply Complex.ext <;> (simp; try push_cast; try ring)
    have hdiff_norm : ‖TC dbox‖ ≤ 1 / 100000 := by
      have h := TC_norm_le_gabs1_z4q7 (z := dbox)
      refine h.trans ?_
      have hrat : |dbox.1| + |dbox.2| ≤ (1 / 100000 : ℚ) := by
        dsimp only [dbox, Spos, gpow, gmul]
        interval_cases m <;> decide +kernel
      have hcast : (((|dbox.1| + |dbox.2| : ℚ) : ℝ)) ≤ 1 / 100000 := by
        have hq : ((|dbox.1| + |dbox.2| : ℚ) : ℝ) ≤ ((1 / 100000 : ℚ) : ℝ) := by
          exact_mod_cast hrat
        simpa using hq
      exact hcast
    have hnorm_pow : ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ ≤
        (101 / 100) * (1 / 200000) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hR : |Rrad| = 101 / 100 := by dsimp [Rrad]; norm_num
      rw [hR]
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hstep : circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m) =
        (((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))) + TC dbox := by
      rw [hcirc]
      have h' : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := hdiff_pair
      rw [h']
      ring
    calc ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖
        ≤ ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ + ‖TC dbox‖ := by
          rw [hstep]; exact norm_add_le _ _
      _ ≤ (101 / 100) * (1 / 200000) + 1 / 100000 := add_le_add hnorm_pow hdiff_norm
      _ ≤ 1 / 50000 := by norm_num
  let Sbox : ℤ → ℚ × ℚ := fun kk =>
    if 0 ≤ kk then Spos kk.toNat
    else let m := (-kk).toNat; ((Spos m).1, 2 * tQ - (Spos m).2)
  have hSbox_close : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := by
    intro kk hkk
    have hkL : -16 ≤ kk := (abs_le.mp hkk).1
    have hkU : kk ≤ 16 := (abs_le.mp hkk).2
    rcases lt_or_ge kk 0 with hneg | hnonneg
    · let m : ℕ := (-kk).toNat
      have hm_eq : (m : ℤ) = -kk := Int.toNat_of_nonneg (by omega)
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_eq : kk = -(m : ℤ) := by omega
      have hkm_real : (kk : ℝ) = -(m : ℝ) := by exact_mod_cast hk_eq
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (-(π * (m : ℝ) / 16)) := by
        congr 1; rw [hkm_real]; ring
      have hrel := circleMap_neg_conj_k7q2 cC Rrad (π * (m : ℝ) / 16)
      have hSboxk : TC (Sbox kk) = (starRingEnd ℂ) (TC (Spos m)) +
          ((2 * cC.im : ℝ) : ℂ) * Complex.I := by
        have hle0 : ¬ (0 ≤ kk) := by omega
        dsimp only [TC, Sbox]
        rw [if_neg hle0]
        have hm' : (-kk).toNat = m := rfl
        rw [hm']
        apply Complex.ext <;> (simp [cC, tQ, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]; try push_cast; try ring)
      have hsubeq :
          ((starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16)) +
              ((2 * cC.im : ℝ) : ℂ) * Complex.I) -
            ((starRingEnd ℂ) (TC (Spos m)) + ((2 * cC.im : ℝ) : ℂ) * Complex.I) =
          (starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)) := by
        simp only [map_sub]; ring
      rw [hcirc, hrel, hSboxk, hsubeq, Complex.norm_conj]
      exact hpos
    · let m : ℕ := kk.toNat
      have hm_eq : (m : ℤ) = kk := Int.toNat_of_nonneg hnonneg
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_real : (kk : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (π * (m : ℝ) / 16) := by
        congr 1; rw [hk_real]
      have hSboxk : Sbox kk = Spos m := by
        dsimp only [Sbox]
        rw [if_pos hnonneg]
      rw [hcirc, hSboxk]
      exact hpos
  let shiftI : ℤ → ℤ := fun kk => if kk ≤ 5 ∧ -5 ≤ kk then 1 else if kk ≤ 10 ∧ -10 ≤ kk then 0 else -1
  have hshift_val : ∀ kk : ℤ, shiftI kk = -1 ∨ shiftI kk = 0 ∨ shiftI kk = 1 := by
    intro kk
    dsimp only [shiftI]
    split_ifs <;> simp
  have hceq : cC = (⟨1 / 2, 39131 / 100000⟩ : ℂ) := by
    apply Complex.ext <;> (simp [cC, tQ]; try norm_num)
  have hTCcQ : TC cQ = cC := by
    apply Complex.ext <;> (simp [TC, cQ, cC, tQ]; try norm_num)
  let dQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => (31 / 20 : ℚ)
      | -15 => (3 / 2 : ℚ)
      | -14 => (143 / 100 : ℚ)
      | -13 => (27 / 20 : ℚ)
      | -12 => (5 / 4 : ℚ)
      | -11 => (23 / 20 : ℚ)
      | -10 => (103 / 100 : ℚ)
      | -9 => (91 / 100 : ℚ)
      | -8 => (79 / 100 : ℚ)
      | -7 => (67 / 100 : ℚ)
      | -6 => (11 / 20 : ℚ)
      | -5 => (9 / 20 : ℚ)
      | -4 => (19 / 50 : ℚ)
      | -3 => (37 / 100 : ℚ)
      | -2 => (43 / 100 : ℚ)
      | -1 => (13 / 25 : ℚ)
      | 0 => (16 / 25 : ℚ)
      | 1 => (19 / 25 : ℚ)
      | 2 => (89 / 100 : ℚ)
      | 3 => (101 / 100 : ℚ)
      | 4 => (28 / 25 : ℚ)
      | 5 => (123 / 100 : ℚ)
      | 6 => (33 / 25 : ℚ)
      | 7 => (141 / 100 : ℚ)
      | 8 => (37 / 25 : ℚ)
      | 9 => (77 / 50 : ℚ)
      | 10 => (159 / 100 : ℚ)
      | 11 => (81 / 50 : ℚ)
      | 12 => (41 / 25 : ℚ)
      | 13 => (41 / 25 : ℚ)
      | 14 => (163 / 100 : ℚ)
      | 15 => (8 / 5 : ℚ)
      | 16 => (31 / 20 : ℚ)
      | _ => (0 : ℚ)
  let ZQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => (13 / 20 : ℚ)
      | -15 => (53 / 100 : ℚ)
      | -14 => (11 / 25 : ℚ)
      | -13 => (19 / 50 : ℚ)
      | -12 => (39 / 100 : ℚ)
      | -11 => (23 / 50 : ℚ)
      | -10 => (14 / 25 : ℚ)
      | -9 => (17 / 25 : ℚ)
      | -8 => (4 / 5 : ℚ)
      | -7 => (23 / 25 : ℚ)
      | -6 => (26 / 25 : ℚ)
      | -5 => (29 / 25 : ℚ)
      | -4 => (63 / 50 : ℚ)
      | -3 => (34 / 25 : ℚ)
      | -2 => (36 / 25 : ℚ)
      | -1 => (151 / 100 : ℚ)
      | 0 => (39 / 25 : ℚ)
      | 1 => (161 / 100 : ℚ)
      | 2 => (41 / 25 : ℚ)
      | 3 => (33 / 20 : ℚ)
      | 4 => (33 / 20 : ℚ)
      | 5 => (163 / 100 : ℚ)
      | 6 => (8 / 5 : ℚ)
      | 7 => (31 / 20 : ℚ)
      | 8 => (149 / 100 : ℚ)
      | 9 => (71 / 50 : ℚ)
      | 10 => (133 / 100 : ℚ)
      | 11 => (31 / 25 : ℚ)
      | 12 => (113 / 100 : ℚ)
      | 13 => (51 / 50 : ℚ)
      | 14 => (9 / 10 : ℚ)
      | 15 => (77 / 100 : ℚ)
      | 16 => (13 / 20 : ℚ)
      | _ => (0 : ℚ)
  let sigTab : ℤ → ℚ := fun kk => match kk with
      | -16 => (-13 / 25 : ℚ)
      | -15 => (-1 / 2 : ℚ)
      | -14 => (-11 / 25 : ℚ)
      | -13 => (-17 / 50 : ℚ)
      | -12 => (-11 / 50 : ℚ)
      | -11 => (-7 / 100 : ℚ)
      | -10 => (11 / 100 : ℚ)
      | -9 => (3 / 10 : ℚ)
      | -8 => (49 / 100 : ℚ)
      | -7 => (69 / 100 : ℚ)
      | -6 => (22 / 25 : ℚ)
      | -5 => (53 / 50 : ℚ)
      | -4 => (121 / 100 : ℚ)
      | -3 => (133 / 100 : ℚ)
      | -2 => (143 / 100 : ℚ)
      | -1 => (149 / 100 : ℚ)
      | 0 => (3 / 2 : ℚ)
      | 1 => (149 / 100 : ℚ)
      | 2 => (143 / 100 : ℚ)
      | 3 => (133 / 100 : ℚ)
      | 4 => (121 / 100 : ℚ)
      | 5 => (53 / 50 : ℚ)
      | 6 => (22 / 25 : ℚ)
      | 7 => (69 / 100 : ℚ)
      | 8 => (49 / 100 : ℚ)
      | 9 => (3 / 10 : ℚ)
      | 10 => (11 / 100 : ℚ)
      | 11 => (-7 / 100 : ℚ)
      | 12 => (-11 / 50 : ℚ)
      | 13 => (-17 / 50 : ℚ)
      | 14 => (-11 / 25 : ℚ)
      | 15 => (-1 / 2 : ℚ)
      | 16 => (-13 / 25 : ℚ)
      | _ => (0 : ℚ)
  let Ut : ℤ → ℚ × ℚ × ℚ × ℚ := fun kk => match kk with
      | -16 => ((643 / 1000 : ℚ), (157 / 250 : ℚ), (1541 / 1000 : ℚ), (2521 / 1000 : ℚ))
      | -15 => ((66 / 125 : ℚ), (273 / 500 : ℚ), (761 / 500 : ℚ), (2517 / 1000 : ℚ))
      | -14 => ((217 / 500 : ℚ), (567 / 1000 : ℚ), (1567 / 1000 : ℚ), (2567 / 1000 : ℚ))
      | -13 => ((19 / 50 : ℚ), (341 / 500 : ℚ), (1669 / 1000 : ℚ), (1333 / 500 : ℚ))
      | -12 => ((97 / 250 : ℚ), (17 / 20 : ℚ), (363 / 200 : ℚ), (561 / 200 : ℚ))
      | -11 => ((453 / 1000 : ℚ), (1041 / 1000 : ℚ), (1991 / 1000 : ℚ), (2973 / 1000 : ℚ))
      | -10 => ((277 / 500 : ℚ), (1239 / 1000 : ℚ), (1091 / 500 : ℚ), (3161 / 1000 : ℚ))
      | -9 => ((84 / 125 : ℚ), (287 / 200 : ℚ), (119 / 50 : ℚ), (3357 / 1000 : ℚ))
      | -8 => ((199 / 250 : ℚ), (1623 / 1000 : ℚ), (322 / 125 : ℚ), (711 / 200 : ℚ))
      | -7 => ((23 / 25 : ℚ), (9 / 5 : ℚ), (2763 / 1000 : ℚ), (1873 / 500 : ℚ))
      | -6 => ((1039 / 1000 : ℚ), (1963 / 1000 : ℚ), (2937 / 1000 : ℚ), (157 / 40 : ℚ))
      | -5 => ((1153 / 1000 : ℚ), (211 / 100 : ℚ), (1547 / 500 : ℚ), (2043 / 500 : ℚ))
      | -4 => ((1257 / 1000 : ℚ), (1119 / 500 : ℚ), (3231 / 1000 : ℚ), (4227 / 1000 : ℚ))
      | -3 => ((1351 / 1000 : ℚ), (1173 / 500 : ℚ), (669 / 200 : ℚ), (543 / 125 : ℚ))
      | -2 => ((717 / 500 : ℚ), (1217 / 500 : ℚ), (1717 / 500 : ℚ), (2217 / 500 : ℚ))
      | -1 => ((188 / 125 : ℚ), (2499 / 1000 : ℚ), (3497 / 1000 : ℚ), (899 / 200 : ℚ))
      | 0 => ((39 / 25 : ℚ), (2541 / 1000 : ℚ), (883 / 250 : ℚ), (4527 / 1000 : ℚ))
      | 1 => ((1603 / 1000 : ℚ), (64 / 25 : ℚ), (177 / 50 : ℚ), (4529 / 1000 : ℚ))
      | 2 => ((1631 / 1000 : ℚ), (511 / 200 : ℚ), (3521 / 1000 : ℚ), (4501 / 1000 : ℚ))
      | 3 => ((411 / 250 : ℚ), (2527 / 1000 : ℚ), (3473 / 1000 : ℚ), (1111 / 250 : ℚ))
      | 4 => ((1643 / 1000 : ℚ), (99 / 40 : ℚ), (3399 / 1000 : ℚ), (4357 / 1000 : ℚ))
      | 5 => ((813 / 500 : ℚ), (2401 / 1000 : ℚ), (33 / 10 : ℚ), (1061 / 250 : ℚ))
      | 6 => ((797 / 500 : ℚ), (1153 / 500 : ℚ), (397 / 125 : ℚ), (4107 / 1000 : ℚ))
      | 7 => ((387 / 250 : ℚ), (2189 / 1000 : ℚ), (3031 / 1000 : ℚ), (3947 / 1000 : ℚ))
      | 8 => ((186 / 125 : ℚ), (2053 / 1000 : ℚ), (1433 / 500 : ℚ), (3771 / 1000 : ℚ))
      | 9 => ((283 / 200 : ℚ), (19 / 10 : ℚ), (1343 / 500 : ℚ), (3581 / 1000 : ℚ))
      | 10 => ((133 / 100 : ℚ), (1731 / 1000 : ℚ), (499 / 200 : ℚ), (423 / 125 : ℚ))
      | 11 => ((1233 / 1000 : ℚ), (1549 / 1000 : ℚ), (2297 / 1000 : ℚ), (3187 / 1000 : ℚ))
      | 12 => ((1127 / 1000 : ℚ), (1357 / 1000 : ℚ), (2101 / 1000 : ℚ), (1499 / 500 : ℚ))
      | 13 => ((253 / 250 : ℚ), (1159 / 1000 : ℚ), (383 / 200 : ℚ), (1413 / 500 : ℚ))
      | 14 => ((891 / 1000 : ℚ), (963 / 1000 : ℚ), (7 / 4 : ℚ), (2683 / 1000 : ℚ))
      | 15 => ((767 / 1000 : ℚ), (779 / 1000 : ℚ), (1621 / 1000 : ℚ), (1289 / 500 : ℚ))
      | 16 => ((643 / 1000 : ℚ), (157 / 250 : ℚ), (1541 / 1000 : ℚ), (2521 / 1000 : ℚ))
      | _ => ((0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ))
  let UpTab : ℤ → ℚ := fun kk => match kk with
      | -16 => (124 / 125 : ℚ)
      | -15 => (429 / 500 : ℚ)
      | -14 => (851 / 1000 : ℚ)
      | -13 => (937 / 1000 : ℚ)
      | -12 => (103 / 100 : ℚ)
      | -11 => (539 / 500 : ℚ)
      | -10 => (1071 / 1000 : ℚ)
      | -9 => (511 / 500 : ℚ)
      | -8 => (19 / 20 : ℚ)
      | -7 => (109 / 125 : ℚ)
      | -6 => (399 / 500 : ℚ)
      | -5 => (147 / 200 : ℚ)
      | -4 => (683 / 1000 : ℚ)
      | -3 => (321 / 500 : ℚ)
      | -2 => (153 / 250 : ℚ)
      | -1 => (59 / 100 : ℚ)
      | 0 => (72 / 125 : ℚ)
      | 1 => (57 / 100 : ℚ)
      | 2 => (143 / 250 : ℚ)
      | 3 => (581 / 1000 : ℚ)
      | 4 => (3 / 5 : ℚ)
      | 5 => (631 / 1000 : ℚ)
      | 6 => (677 / 1000 : ℚ)
      | 7 => (373 / 500 : ℚ)
      | 8 => (843 / 1000 : ℚ)
      | 9 => (971 / 1000 : ℚ)
      | 10 => (1121 / 1000 : ℚ)
      | 11 => (127 / 100 : ℚ)
      | 12 => (1379 / 1000 : ℚ)
      | 13 => (1411 / 1000 : ℚ)
      | 14 => (671 / 500 : ℚ)
      | 15 => (148 / 125 : ℚ)
      | 16 => (124 / 125 : ℚ)
      | _ => (0 : ℚ)
  let ErrTab : ℤ → ℚ := fun kk => match kk with
      | -16 => (429 / 10000 : ℚ)
      | -15 => (41 / 1000 : ℚ)
      | -14 => (77 / 2000 : ℚ)
      | -13 => (459 / 10000 : ℚ)
      | -12 => (273 / 5000 : ℚ)
      | -11 => (643 / 10000 : ℚ)
      | -10 => (1 / 250 : ℚ)
      | -9 => (9 / 2000 : ℚ)
      | -8 => (1 / 200 : ℚ)
      | -7 => (11 / 2000 : ℚ)
      | -6 => (3 / 500 : ℚ)
      | -5 => (7 / 10000 : ℚ)
      | -4 => (1 / 1250 : ℚ)
      | -3 => (1 / 1250 : ℚ)
      | -2 => (7 / 10000 : ℚ)
      | -1 => (7 / 10000 : ℚ)
      | 0 => (3 / 5000 : ℚ)
      | 1 => (3 / 5000 : ℚ)
      | 2 => (3 / 5000 : ℚ)
      | 3 => (1 / 2000 : ℚ)
      | 4 => (1 / 2000 : ℚ)
      | 5 => (1 / 2000 : ℚ)
      | 6 => (41 / 10000 : ℚ)
      | 7 => (37 / 10000 : ℚ)
      | 8 => (17 / 5000 : ℚ)
      | 9 => (31 / 10000 : ℚ)
      | 10 => (29 / 10000 : ℚ)
      | 11 => (23 / 500 : ℚ)
      | 12 => (57 / 1250 : ℚ)
      | 13 => (227 / 5000 : ℚ)
      | 14 => (9 / 200 : ℚ)
      | 15 => (221 / 5000 : ℚ)
      | 16 => (429 / 10000 : ℚ)
      | _ => (0 : ℚ)
  let sFac : ℤ → ℕ → ℚ := fun sh n => if sh = 1 then 1 / (n : ℚ) else if sh = -1 then (n : ℚ) else 1
  let boxAny : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh n =>
    gscale (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
  let RboxS : ℚ × ℚ → ℕ → ℚ × ℚ := fun S a =>
    let A : ℚ := ((17 + a : ℕ) : ℚ) / 17
    let Bc : ℚ := 17 / (12 * ((17 + a : ℕ) : ℚ))
    let inv := ginv (gsub S (1, 0))
    let poly := gmul (gmul S (gadd S (1, 0))) (gadd S (2, 0))
    gsub (gadd (gadd (gscale A inv) ((1 / 2, 0))) (gscale Bc S))
      (gscale (4913 / (720 * (((17 + a : ℕ) : ℚ) ^ 3))) poly)
  let TboxS : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh a =>
    gadd (boxAny S sh a) (gmul (boxAny S sh (17 + a)) (RboxS S a))
  let Pbox : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh m =>
    (Finset.Icc 1 16).sum (fun a => gmul (chiBox17 m a) (TboxS S sh a))
  let ErrBoxFun : ℚ × ℚ → ℤ → ℕ → ℚ := fun S sh m =>
    (Finset.Icc 1 16).sum (fun a =>
      (sFac sh a) * (1 / 10000) +
        (sFac sh (17 + a)) * (1 / 10000) *
          (|(RboxS S a).1| + |(RboxS S a).2|) +
        (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|))
  let Tfun : ℕ → ℂ → ℂ := fun a s =>
    (a : ℂ) ^ (-s) + (((17 + a : ℕ) : ℂ)) ^ (-s) *
      (((((17 + a : ℕ) : ℂ)) / 17) * (s - 1)⁻¹ + 1 / 2 +
        (17 : ℂ) * s / (12 * (((17 + a : ℕ) : ℂ))) -
        (4913 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3))
  let Gfun : ℂ → ℂ := fun s =>
    (Finset.Icc 1 16).sum (fun a => χ ((a : ℕ) : ZMod 17) * Tfun a s)
  let RemFun : ℂ → ℂ := fun s =>
    s * (s + 1) * (s + 2) * (s + 3) / 24 *
      ((17 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
        ∫ u in Ioi (1 + (a : ℝ) / 17),
          ((((Int.fract (u - (a : ℝ) / 17)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 17)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 17)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))
  let RmaxQ : ℚ → ℚ → ℚ := fun d Z =>
    ((33 : ℚ) / 17) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800
  let RdiffQ : ℚ → ℚ → ℚ := fun d Z =>
    ((33 : ℚ) / 17) / (d ^ 2) + 1 / 12 +
      (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
        3 * ((Z + 1 / 100) + Z) + 2) / 800)
  let GdiffQ : ℤ → ℚ := fun kk =>
    16 * (5 * ((1 / 50000 : ℚ) * 3 * (1 + (1 / 50000 : ℚ) * 3)) +
      7 * ((1 / 50000 : ℚ) * 4 * (1 + (1 / 50000 : ℚ) * 4)) *
        (RmaxQ (dQtab kk) (ZQtab kk) + (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk)) +
      7 * (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk))
  let remFac : ℤ → ℚ := fun kk =>
    if (49 / 100 : ℚ) ≤ sigTab kk then 1 / 4
    else if (3 / 10 : ℚ) ≤ sigTab kk then 1 / 2
    else if (0 : ℚ) ≤ sigTab kk then 1
    else if (-1 / 10 : ℚ) ≤ sigTab kk then 3 / 2
    else if (-1 / 4 : ℚ) ≤ sigTab kk then 21 / 10
    else 9 / 2
  let RemQ : ℤ → ℚ := fun kk =>
    ((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24) * remFac kk *
      (16 * ((1 / 30 : ℚ) / (sigTab kk + 3)))
  have hTCsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; simpa only [TC, gsub] using pair_sub_toC_z4q7 z w
  have hTCadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; simpa only [TC, gadd] using pair_add_toC_z4q7 z w
  have hTCmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; simpa only [TC, gmul] using pair_mul_toC_z4q7 z w
  have hTCscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by
    intro r z; simpa only [TC, gscale] using pair_scale_toC_z4q7 r z
  have hTCinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; simpa only [TC, ginv] using pair_inv_toC_z4q7 z hz
  have hTC1 : TC ((1 : ℚ), (0 : ℚ)) = 1 := by dsimp only [TC]; push_cast; ring
  have hTC2 : TC ((2 : ℚ), (0 : ℚ)) = 2 := by dsimp only [TC]; push_cast; ring
  have hTChalf : TC ((1 / 2 : ℚ), (0 : ℚ)) = 1 / 2 := by dsimp only [TC]; push_cast; ring
  have hRspec : ∀ (S : ℚ × ℚ) (a : ℕ), 1 ≤ a → a ≤ 16 →
      TC S - 1 ≠ 0 →
      TC (RboxS S a) =
        ((((17 + a : ℕ) : ℂ)) / 17) * (TC S - 1)⁻¹ + 1 / 2 +
          (17 : ℂ) * TC S / (12 * (((17 + a : ℕ) : ℂ))) -
          (4913 : ℂ) * TC S * (TC S + 1) * (TC S + 2) / (720 * (((17 + a : ℕ) : ℂ)) ^ 3) := by
    intro S a ha1 ha12 hS1
    have hSne : TC (gsub S (1, 0)) ≠ 0 := by rw [hTCsub, hTC1]; exact hS1
    have hstep1 : TC (gsub S (1, 0)) = TC S - 1 := by rw [hTCsub, hTC1]
    have hstep2 : TC (gadd S (1, 0)) = TC S + 1 := by rw [hTCadd, hTC1]
    have hstep3 : TC (gadd S (2, 0)) = TC S + 2 := by rw [hTCadd, hTC2]
    have hInvTerm : TC (ginv (gsub S (1, 0))) = (TC S - 1)⁻¹ := by
      rw [hTCinv _ hSne, hstep1]
    dsimp only [RboxS]
    simp only [hTCsub, hTCadd, hTCmul, hTCscale, hTC1, hTC2, hTChalf, hInvTerm,
      hstep1, hstep2, hstep3]
    have hM : (((17 + a : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show 17 + a ≠ 0 by omega)
    have h13 : (17 : ℂ) ≠ 0 := by norm_num
    push_cast
    field_simp [hS1, hM, h13] <;> ring
  have hboxAny_err : ∀ (S : ℚ × ℚ) (sh : ℤ) (n : ℕ),
      1 ≤ n → n ≤ 33 → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-TC S) - TC (boxAny S sh n)‖ ≤ (sFac sh n : ℝ) * (1 / 10000) := by
    intro S sh n hn1 hn25 hsh hσ0 hσ1 ht0 ht1 hSn
    have hn0 : n ≠ 0 := by omega
    have hres : ‖(n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
        TC (cbox (gsub S ((sh : ℚ), 0)) n)‖ ≤ 1 / 10000 := by
      simpa only [TC] using hcbox_err (gsub S ((sh : ℚ), 0)) n hn1 (by omega) hσ0 hσ1 ht0 ht1 hSn
    have hfac_eq : (if sh = 1 then (n : ℂ)⁻¹ else if sh = -1 then (n : ℂ) else 1) =
        ((sFac sh n : ℚ) : ℂ) := by
      rcases hsh with h | h | h
      · subst h
        have hif : (if (-1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (-1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, if_false, show (-1 : ℤ) = -1 by norm_num, if_true]
        push_cast; rfl
      · subst h
        have hif : (if (0 : ℤ) = 1 then (n : ℂ)⁻¹ else if (0 : ℤ) = -1 then (n : ℂ) else 1) = (1 : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        push_cast; norm_num
      · subst h
        have hif : (if (1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ)⁻¹ := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (1 : ℤ) = 1 by norm_num, if_true]
        push_cast
        rw [one_div]
    have hshift := cpow_shift_k7q2 n hn1 (TC S) sh hsh
    have hsubTC : TC (gsub S ((sh : ℚ), 0)) = TC S - ((sh : ℤ) : ℂ) := by
      rw [hTCsub]; dsimp only [TC]; push_cast; ring
    rw [hfac_eq, ← hsubTC] at hshift
    have hboxTC : TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) * TC (cbox (gsub S ((sh : ℚ), 0)) n) := by
      dsimp only [boxAny]
      exact pair_scale_toC_z4q7 (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
    have hdiff_eq : (n : ℂ) ^ (-TC S) - TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) *
          ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
            TC (cbox (gsub S ((sh : ℚ), 0)) n)) := by
      rw [hshift, hboxTC]; ring
    rw [hdiff_eq]
    have hsc : ((sFac sh n : ℚ) : ℂ) = ((sFac sh n : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsfac_nonneg : 0 ≤ (sFac sh n : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp
    rw [abs_of_nonneg hsfac_nonneg]
    exact mul_le_mul_of_nonneg_left hres hsfac_nonneg
  have hTbox_approx : ∀ (S : ℚ × ℚ) (sh : ℤ) (a : ℕ),
      1 ≤ a → a ≤ 16 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖Tfun a (TC S) - TC (TboxS S sh a)‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (17 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
    intro S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hR := hRspec S a ha1 ha12 hSne
    have hRnorm : ‖TC (RboxS S a)‖ ≤ (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := RboxS S a)
    have hbox1 := hboxAny_err S sh a ha1 (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hbox2 := hboxAny_err S sh (17 + a) (by omega) (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hTbox_eq : TC (TboxS S sh a) =
        TC (boxAny S sh a) + TC (boxAny S sh (17 + a)) * TC (RboxS S a) := by
      dsimp only [TboxS]
      rw [hTCadd, hTCmul]
    have hTdiff : Tfun a (TC S) - TC (TboxS S sh a) =
        ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a)) +
          ((((17 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (17 + a))) *
            TC (RboxS S a) := by
      rw [hTbox_eq]
      dsimp only [Tfun]
      rw [← hR]
      ring
    rw [hTdiff]
    have htri := norm_add_le
      ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a))
      (((((17 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (17 + a))) * TC (RboxS S a))
    have hsfac13n : 0 ≤ (sFac sh (17 + a) : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp; positivity
    have hmulnorm : ‖((((17 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (17 + a))) *
          TC (RboxS S a)‖ ≤
        ((sFac sh (17 + a) : ℝ) * (1 / 10000)) *
          (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul hbox2 hRnorm (norm_nonneg _) (by positivity)
    linarith [htri, hbox1, hmulnorm]
  have hG_box : ∀ (S : ℚ × ℚ) (sh : ℤ) (m : ℕ),
      1 ≤ m → m ≤ 15 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      (∀ a ∈ Finset.Icc 1 16,
        χ ((a : ℕ) : ZMod 17) = Complex.exp (2 * Real.pi * Complex.I / 16) ^ ((m * nu17 a) % 16)) →
      ‖(∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) * Tfun a (TC S)) - TC (Pbox S sh m)‖ ≤
        (ErrBoxFun S sh m : ℝ) := by
    intro S sh m hm1 hm11 hsh hSne hσ0 hσ1 ht0 ht1 hSn hval
    have hPboxTC : TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 16, TC (chiBox17 m a) * TC (TboxS S sh a) := by
      dsimp only [Pbox, TC]
      rw [pair_sum_toC_z4q7]
      refine Finset.sum_congr rfl ?_
      intro a ha
      dsimp only [gmul]
      exact pair_mul_toC_z4q7 (chiBox17 m a) (TboxS S sh a)
    have hsplit : (∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) * Tfun a (TC S)) -
        TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 16,
          (χ ((a : ℕ) : ZMod 17) * (Tfun a (TC S) - TC (TboxS S sh a)) +
           (χ ((a : ℕ) : ZMod 17) - TC (chiBox17 m a)) * TC (TboxS S sh a)) := by
      rw [hPboxTC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha; ring
    rw [hsplit]
    have hErr_cast : (ErrBoxFun S sh m : ℝ) =
        ∑ a ∈ Finset.Icc 1 16,
          (((sFac sh a) * (1 / 10000) +
            (sFac sh (17 + a)) * (1 / 10000) * (|(RboxS S a).1| + |(RboxS S a).2|) +
            (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|)) : ℝ) := by
      dsimp only [ErrBoxFun]
      push_cast
      rfl
    rw [hErr_cast]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 16 := (Finset.mem_Icc.mp ha).2
    have h1 := hTbox_approx S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hchi := hchi_err m a hm1 hm11 ha1 ha12
    have hχeq := hval a ha
    have hχnorm : ‖χ ((a : ℕ) : ZMod 17)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have htri := norm_add_le
      (χ ((a : ℕ) : ZMod 17) * (Tfun a (TC S) - TC (TboxS S sh a)))
      ((χ ((a : ℕ) : ZMod 17) - TC (chiBox17 m a)) * TC (TboxS S sh a))
    have hnorm1 : ‖χ ((a : ℕ) : ZMod 17) * (Tfun a (TC S) - TC (TboxS S sh a))‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (17 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      have h := mul_le_mul hχnorm h1 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    have hTnorm : ‖TC (TboxS S sh a)‖ ≤ (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := TboxS S sh a)
    have hnorm2 : ‖(χ ((a : ℕ) : ZMod 17) - TC (chiBox17 m a)) * TC (TboxS S sh a)‖ ≤
        (1 / 500000 : ℝ) * (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      refine mul_le_mul ?_ hTnorm (norm_nonneg _) (by norm_num)
      rw [hχeq]
      exact hchi
    have hb := htri.trans (add_le_add hnorm1 hnorm2)
    simp only [Rat.cast_add] at hb
    exact hb
  have hshift_props : ∀ kk : ℤ, |kk| ≤ 16 →
      0 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ≤ 2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ^ 2 +
        (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [gsub, Sbox, Spos, shiftI, tQ]
    interval_cases kk <;> decide +kernel
  have hUrat : ∀ kk : ℤ, |kk| ≤ 16 →
      let U := Ut kk
      0 ≤ U.1 - 1 / 50000 ∧ 0 ≤ U.2.1 - 1 / 50000 ∧
      0 ≤ U.2.2.1 - 1 / 50000 ∧ 0 ≤ U.2.2.2 - 1 / 50000 ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 1) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 2) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 3) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.2 - 1 / 50000) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [Ut, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSigRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (-53 / 100 : ℚ) ≤ sigTab kk ∧ sigTab kk + 1 / 50000 ≤ (Sbox kk).1 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [sigTab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hDRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) < dQtab kk ∧
      (dQtab kk + 1 / 10000) ^ 2 ≤ ((Sbox kk).1 - 1) ^ 2 + (Sbox kk).2 ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [dQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hZRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ ZQtab kk ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (ZQtab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [ZQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hUpRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ UpTab kk ∧
      (Pbox (Sbox kk) (shiftI kk) 11).1 ^ 2 + (Pbox (Sbox kk) (shiftI kk) 11).2 ^ 2 ≤
        (UpTab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [UpTab, Pbox, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSbox_ne_one : ∀ kk : ℤ, |kk| ≤ 16 → TC (Sbox kk) - 1 ≠ 0 := by
    intro kk hkk hzero
    have hd := hDRat kk hkk
    have hpos : (0 : ℝ) < ((dQtab kk : ℚ) : ℝ) := by exact_mod_cast hd.1
    have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by
          have := hd.1; have := hd.2; nlinarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by
        dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hz : ‖TC (Sbox kk) - 1‖ = 0 := by rw [hzero]; simp
    have hpos' : (0 : ℝ) < ((dQtab kk + 1 / 10000 : ℚ) : ℝ) := by
      have := hd.1; exact_mod_cast (show (0:ℚ) < dQtab kk + 1/10000 by linarith)
    linarith
  have hU_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by
    intro kk hkk
    have hcl := hSbox_close kk hkk
    have hrat := hUrat kk hkk
    have h0 : ‖TC (Sbox kk)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := (Ut kk).1 - 1 / 50000) hrat.1 hrat.2.2.2.2.1
      push_cast at h
      simpa only [TC] using h
    have h1 : ‖TC (Sbox kk) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 1, (Sbox kk).2))
        (U := (Ut kk).2.1 - 1 / 50000) hrat.2.1 hrat.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 1 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h2 : ‖TC (Sbox kk) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 2, (Sbox kk).2))
        (U := (Ut kk).2.2.1 - 1 / 50000) hrat.2.2.1 hrat.2.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 2 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 2 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h3 : ‖TC (Sbox kk) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 3, (Sbox kk).2))
        (U := (Ut kk).2.2.2 - 1 / 50000) hrat.2.2.2.1 hrat.2.2.2.2.2.2.2
      have heq : (((Sbox kk).1 + 3 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 3 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have hcl_le : ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := hcl
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          TC (Sbox kk) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h0, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 1 =
          (TC (Sbox kk) + 1) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h1, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 2 =
          (TC (Sbox kk) + 2) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h2, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 3 =
          (TC (Sbox kk) + 3) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h3, hcl_le])
  have hRe_sig : ∀ kk : ℤ, |kk| ≤ 16 →
      (sigTab kk : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by
    intro kk hkk
    have hsig := hSigRat kk hkk
    have hcl := hSbox_close kk hkk
    have hw : (sigTab kk : ℝ) + 1 / 50000 ≤ (TC (Sbox kk)).re := by
      have hcast : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by
        exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      have hcast' : (sigTab kk : ℝ) + 1 / 50000 = ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by push_cast; ring
      linarith
    have hre_abs : |(circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re| ≤ 1 / 50000 :=
      (Complex.abs_re_le_norm _).trans hcl
    have hre_low : -(1 / 50000 : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re :=
      (abs_le.mp hre_abs).1
    have hre_eq : (circleMap cC Rrad (π * (kk : ℝ) / 16)).re =
        (TC (Sbox kk)).re + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re := by
      simp
    linarith
  have hUp_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖TC (Pbox (Sbox kk) (shiftI kk) 11)‖ ≤ (UpTab kk : ℝ) := by
    intro kk hkk
    have hr := hUpRat kk hkk
    have h := norm_le_of_rat_sq_k7q2 (z := Pbox (Sbox kk) (shiftI kk) 11)
      (U := UpTab kk) hr.1 hr.2
    simpa only [TC] using h
  have hchiq : χ ((17 : ℕ) : ZMod 17) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hL_decomp : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      DirichletCharacter.LFunction χ s = Gfun s - RemFun s := by
    intro s hs h1
    have h := LFunction_EM4_decomp17_w4n9c χ hchiq hs h1
    simpa only [Gfun, Tfun, RemFun] using h
  have hRem_bound : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      ‖RemFun s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (17 : ℝ) ^ (-s.re) *
        (16 * ((1 / 30) / (s.re + 3))) := by
    intro s hs h1
    have h := EM4_remainder_norm_le17_w4n9c χ hchiq hs h1
    simpa only [RemFun] using h
  let EbdC : ℚ := (635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) / 24 * (1 / 4) *
    (16 * ((1 / 30 : ℚ) / (1 / 2 + 3)))
  let EbdR : ℚ := (645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) / 24 * (1 / 4) *
    (16 * ((1 / 30 : ℚ) / (49 / 100 + 3)))
  have RmaxQ_eq : ∀ d Z : ℚ,
      ((33 : ℝ) / 17) / (d : ℝ) + 1 / 2 + (1 / 12) * (Z : ℝ) +
        (Z : ℝ) * ((Z : ℝ) + 1) * ((Z : ℝ) + 2) / 800 = (RmaxQ d Z : ℝ) := by
    intro d Z
    dsimp only [RmaxQ]
    push_cast
    try rfl
    try ring_nf
  have RdiffQ_eq : ∀ d Z : ℚ,
      ((33 : ℝ) / 17) / ((d : ℝ) ^ 2) + 1 / 12 +
        (((Z : ℝ) + 1 / 100) ^ 2 + ((Z : ℝ) + 1 / 100) * (Z : ℝ) + (Z : ℝ) ^ 2 +
          3 * (((Z : ℝ) + 1 / 100) + (Z : ℝ)) + 2) / 800 = (RdiffQ d Z : ℝ) := by
    intro d Z
    dsimp only [RdiffQ]
    push_cast
    try rfl
    try ring_nf
  have hcnorm0 : ‖cC‖ ≤ 635 / 1000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := cQ) (U := 635 / 1000)
      (by norm_num) (by norm_num [cQ, tQ])
    push_cast at h
    have h' : ‖TC cQ‖ ≤ (635 / 1000 : ℝ) := by simpa only [TC] using h
    simpa only [hTCcQ] using h'
  have hcnorm1 : ‖cC + 1‖ ≤ 156 / 100 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 1, cQ.2)) (U := 156 / 100)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 1 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 1 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm2 : ‖cC + 2‖ ≤ 51 / 20 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 2, cQ.2)) (U := 51 / 20)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 2 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 2 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm3 : ‖cC + 3‖ ≤ 71 / 20 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 3, cQ.2)) (U := 71 / 20)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 3 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 3 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hc1_low : (634 / 1000 : ℝ) ≤ ‖cC - 1‖ := by
    have h := norm_ge_of_rat_sq_k7q2 (z := ((-1 / 2 : ℚ), tQ)) (L := 634 / 1000)
      (by norm_num) (by norm_num [tQ])
    have heq : ((((-1 / 2 : ℚ) : ℂ) + ((tQ : ℚ) : ℂ) * Complex.I)) = cC - 1 := by
      apply Complex.ext <;> simp [cC, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcprops0 : 0 ≤ (gsub cQ ((0 : ℚ), 0)).1 ∧ (gsub cQ ((0 : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub cQ ((0 : ℚ), 0)).2 ∧ (gsub cQ ((0 : ℚ), 0)).2 ≤ 2 ∧
      (gsub cQ ((0 : ℚ), 0)).1 ^ 2 + (gsub cQ ((0 : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    norm_num [gsub, cQ, tQ]
  have hc_ne1 : ∀ s : ℂ, s = cC → s ≠ 1 := by
    intro s hs h1
    subst hs
    have hre := congrArg Complex.re h1
    simp [cC] at hre
  have hcTC_ne1 : TC cQ - 1 ≠ 0 := by
    intro hz
    have hre : (TC cQ - 1).re = -(1 / 2 : ℝ) := by
      norm_num [TC, cQ, tQ, Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hz] at hre
    simp at hre
  have hRemC : ‖RemFun cC‖ ≤ (EbdC : ℝ) := by
    have hc_re : cC.re = 1 / 2 := by simp [cC]
    have h1 : cC ≠ 1 := hc_ne1 cC rfl
    have hraw := hRem_bound cC (by rw [hc_re]; norm_num) h1
    rw [hc_re] at hraw
    have hprodC : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 ≤
        (635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) / 24 := by
      have h12 : ‖cC‖ * ‖cC + 1‖ ≤ (635 / 1000) * (156 / 100) :=
        mul_le_mul hcnorm0 hcnorm1 (norm_nonneg _) (by norm_num)
      have h123 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ ≤
          (635 / 1000) * (156 / 100) * (51 / 20) :=
        mul_le_mul h12 hcnorm2 (norm_nonneg _) (by norm_num)
      have h1234 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ ≤
          (635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) :=
        mul_le_mul h123 hcnorm3 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right h1234 (by norm_num)
    have hpow : (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 :=
      rpow_neg_le_quarter_17_w4n9c (by norm_num)
    have hF0 : 0 ≤ 16 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3)) := by positivity
    have hstep1 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) / 24) * (1 / 4) :=
      mul_le_mul hprodC hpow (by positivity) (by norm_num)
    have hstep2 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (17 : ℝ) ^ (-(1 / 2 : ℝ)) * (16 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) ≤
        ((635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) / 24) * (1 / 4) *
          (16 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) :=
      mul_le_mul_of_nonneg_right hstep1 hF0
    refine hraw.trans ?_
    refine hstep2.trans ?_
    have hE : (EbdC : ℝ) = ((635 / 1000) * (156 / 100) * (51 / 20) * (71 / 20) / 24) * (1 / 4) *
        (16 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) := by
      dsimp only [EbdC]; norm_num
    exact le_of_eq hE.symm
  rcases seventeen_primitive_gen_exp_k7q2 χ hχ with ⟨k, hk1, hk15, hχgen⟩
  have hzord : zroot ^ 16 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (16 : ℂ)) 16]
    have harg : ((16 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (16 : ℂ)) = 2 * Real.pi * Complex.I := by
      have h16 : ((16 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hχgen' : χ (3 : ZMod 17) = zroot ^ k := by simpa only [zroot] using hχgen
  have hχval16 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      χ ((a : ℕ) : ZMod 17) = zroot ^ ((k * nu17 a) % 16) := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have h := seventeen_chi_value_k7q2 χ zroot k hχgen' hzord a ha1 ha16
    interval_cases a <;> (dsimp only [nu17] at h ⊢; exact h)
  have hPboxCenterLow : ∀ m : ℕ, 1 ≤ m → m ≤ 15 → m ≠ 11 →
      (19 / 40 : ℚ) ^ 2 ≤ (Pbox cQ 0 m).1 ^ 2 + (Pbox cQ 0 m).2 ^ 2 := by
    intro m hm1 hm15 hne11
    interval_cases m <;> first | (exfalso; exact hne11 rfl) | decide +kernel
  have hErrCenter : ∀ m : ℕ, ErrBoxFun cQ 0 m ≤ (1 / 100 : ℚ) := by
    intro m; decide +kernel
  have hGcenter_approx : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (ErrBoxFun cQ 0 k : ℝ) := by
    have h := hG_box cQ 0 k hk1 hk15 (by simp) hcTC_ne1 hcprops0.1 hcprops0.2.1 hcprops0.2.2.1
      hcprops0.2.2.2.1 hcprops0.2.2.2.2
      (by intro a ha; simpa only [zroot] using hχval16 a ha)
    simpa only [Gfun] using h
  have hGdiff_rho : ∀ ρ : ℂ, ‖ρ - cC‖ < 1 / 100 → ‖Gfun ρ - Gfun cC‖ ≤ 36 * ‖ρ - cC‖ := by
    intro ρ hρ
    have hρle : ‖ρ - cC‖ ≤ 1 / 100 := le_of_lt hρ
    have hdiffAt : ∀ z ∈ Metric.closedBall cC (1 / 100), DifferentiableAt ℂ Gfun z := by
      intro z hz
      have hzn : ‖z - cC‖ ≤ 1 / 100 := by
        have := Metric.mem_closedBall.mp hz
        simpa [dist_eq_norm] using this
      have hz_ne1 : z ≠ 1 := by
        intro h1
        rw [h1] at hzn
        have hrev : ‖(1 : ℂ) - cC‖ = ‖cC - 1‖ := norm_sub_rev _ _
        rw [hrev] at hzn
        linarith [hc1_low, hzn]
      have hterm : ∀ a ∈ Finset.Icc 1 16,
          HasDerivAt (fun t : ℂ => χ ((a : ℕ) : ZMod 17) * Tfun a t)
            (χ ((a : ℕ) : ZMod 17) * deriv (fun t : ℂ => Tfun a t) z) z := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hd := hasDerivAt_Tfun17_w4n9c a ha1 hz_ne1
        have h := hd.const_mul (χ ((a : ℕ) : ZMod 17))
        rw [hd.deriv]
        simpa only [Tfun] using h
      have hsum := HasDerivAt.fun_sum hterm
      have hsum' : HasDerivAt Gfun
          (∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) * deriv (fun t : ℂ => Tfun a t) z) z := by
        simpa only [Gfun] using hsum
      exact hsum'.differentiableAt
    have hderiv_bound_at : ∀ z ∈ Metric.closedBall cC (1 / 100), ‖deriv Gfun z‖ ≤ 36 := by
      intro z hz
      have hzn : ‖z - cC‖ ≤ 1 / 100 := by
        have := Metric.mem_closedBall.mp hz
        simpa [dist_eq_norm] using this
      have hzn' : ‖z - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 1 / 100 := by
        rwa [hceq] at hzn
      have hw : ∀ a : ℕ, ‖χ ((a : ℕ) : ZMod 17)‖ ≤ 1 := fun a => DirichletCharacter.norm_le_one χ _
      have h := norm_deriv_Gsum_le_w4n9c (fun a => χ ((a : ℕ) : ZMod 17)) hw hzn'
      simpa only [Gfun, Tfun] using h
    have hmem_c : cC ∈ Metric.closedBall cC (1 / 100) := Metric.mem_closedBall_self (by norm_num)
    have hmem_ρ : ρ ∈ Metric.closedBall cC (1 / 100) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hρle
    exact (convex_closedBall cC (1 / 100)).norm_image_sub_le_of_norm_deriv_le
      hdiffAt hderiv_bound_at hmem_c hmem_ρ
  have hk_eq11 : k = 11 := by
    by_contra hkne11
    have hPnorm_low : (19 / 40 : ℝ) ≤ ‖TC (Pbox cQ 0 k)‖ := by
      have h := norm_ge_of_rat_sq_k7q2 (z := Pbox cQ 0 k) (L := 19 / 40) (by norm_num)
        (hPboxCenterLow k hk1 hk15 hkne11)
      push_cast at h
      simpa only [TC] using h
    have hGnorm_low : (19 / 40 : ℝ) - 1 / 100 ≤ ‖Gfun (TC cQ)‖ := by
      have hErrCk : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (1 / 100 : ℝ) := by
        refine hGcenter_approx.trans ?_
        have hq : ((ErrBoxFun cQ 0 k : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by
          exact_mod_cast hErrCenter k
        push_cast at hq
        exact hq
      have htri : ‖TC (Pbox cQ 0 k)‖ ≤
          ‖Gfun (TC cQ)‖ + ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ := by
        have hs : TC (Pbox cQ 0 k) =
            Gfun (TC cQ) - (Gfun (TC cQ) - TC (Pbox cQ 0 k)) := by ring
        rw [congrArg norm hs]
        exact norm_sub_le _ _
      linarith
    have hEbdC_le : (EbdC : ℝ) ≤ 2 / 100 := by
      have hq : ((EbdC : ℚ) : ℝ) ≤ ((2 / 100 : ℚ) : ℝ) := by
        have hq0 : EbdC ≤ (2 / 100 : ℚ) := by dsimp only [EbdC]; norm_num
        exact_mod_cast hq0
      push_cast at hq
      exact hq
    have hLc_low : (19 / 40 : ℝ) - 1 / 100 - 2 / 100 ≤
        ‖DirichletCharacter.LFunction χ cC‖ := by
      have hc_re : cC.re = 1 / 2 := by simp [cC]
      have hc1_ne : cC ≠ 1 := hc_ne1 cC rfl
      have hde := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hGnorm_c : (19 / 40 : ℝ) - 1 / 100 ≤ ‖Gfun cC‖ := by
        have h' : TC cQ = cC := hTCcQ
        rw [h'] at hGnorm_low
        exact hGnorm_low
      have htri : ‖Gfun cC‖ ≤ ‖DirichletCharacter.LFunction χ cC‖ + ‖RemFun cC‖ := by
        have hs : Gfun cC = DirichletCharacter.LFunction χ cC + RemFun cC := by
          rw [hde]; ring
        rw [hs]
        exact norm_add_le _ _
      linarith [hGnorm_c, htri, hRemC.trans hEbdC_le]
    have hdρ' : ‖ρ₀ - cC‖ < 1 / 100 := by rw [hceq]; exact hdρ
    have hρc_le : ‖ρ₀ - cC‖ ≤ 1 / 100 := le_of_lt hdρ'
    have hρnorm0 : ‖ρ₀‖ ≤ 645 / 1000 := by
      have hs : ρ₀ = cC + (ρ₀ - cC) := by ring
      calc ‖ρ₀‖ = ‖cC + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 635 / 1000 + 1 / 100 := add_le_add hcnorm0 hρc_le
        _ = 645 / 1000 := by norm_num
    have hρnorm1 : ‖ρ₀ + 1‖ ≤ 157 / 100 := by
      have hs : ρ₀ + 1 = (cC + 1) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 1‖ = ‖(cC + 1) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 1‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 156 / 100 + 1 / 100 := add_le_add hcnorm1 hρc_le
        _ = 157 / 100 := by norm_num
    have hρnorm2 : ‖ρ₀ + 2‖ ≤ 64 / 25 := by
      have hs : ρ₀ + 2 = (cC + 2) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 2‖ = ‖(cC + 2) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 2‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 51 / 20 + 1 / 100 := add_le_add hcnorm2 hρc_le
        _ = 64 / 25 := by norm_num
    have hρnorm3 : ‖ρ₀ + 3‖ ≤ 89 / 25 := by
      have hs : ρ₀ + 3 = (cC + 3) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 3‖ = ‖(cC + 3) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 3‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 71 / 20 + 1 / 100 := add_le_add hcnorm3 hρc_le
        _ = 89 / 25 := by norm_num
    have hρ_re : (49 / 100 : ℝ) ≤ ρ₀.re := by
      have h := Complex.abs_re_le_norm (ρ₀ - cC)
      have h' : |(ρ₀ - cC).re| ≤ 1 / 100 := h.trans hρc_le
      have hlow := (abs_le.mp h').1
      have hcRe : cC.re = 1 / 2 := by simp [cC]
      have hred : (ρ₀ - cC).re = ρ₀.re - cC.re := by simp
      have hlow' : -(1 / 100 : ℝ) ≤ ρ₀.re - cC.re := by rw [← hred]; exact hlow
      rw [hcRe] at hlow'
      linarith
    have hρ_ne1 : ρ₀ ≠ 1 := by
      intro h1
      subst h1
      have hlt : ‖(1 : ℂ) - cC‖ < 1 / 100 := hdρ'
      have hrev : ‖(1 : ℂ) - cC‖ = ‖cC - 1‖ := norm_sub_rev _ _
      linarith [hc1_low, hlt, hrev]
    have hRemR : ‖RemFun ρ₀‖ ≤ (EbdR : ℝ) := by
      have hs : -3 < ρ₀.re := by linarith
      have hraw := hRem_bound ρ₀ hs hρ_ne1
      have hprodR : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 ≤
          (645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) / 24 := by
        have h12 : ‖ρ₀‖ * ‖ρ₀ + 1‖ ≤ (645 / 1000) * (157 / 100) :=
          mul_le_mul hρnorm0 hρnorm1 (norm_nonneg _) (by norm_num)
        have h123 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ ≤
            (645 / 1000) * (157 / 100) * (64 / 25) :=
          mul_le_mul h12 hρnorm2 (norm_nonneg _) (by norm_num)
        have h1234 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ ≤
            (645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) :=
          mul_le_mul h123 hρnorm3 (norm_nonneg _) (by norm_num)
        exact div_le_div_of_nonneg_right h1234 (by norm_num)
      have hpow : (17 : ℝ) ^ (-ρ₀.re) ≤ 1 / 4 :=
        rpow_neg_le_quarter_17_w4n9c (by linarith)
      have hdenpos : (0 : ℝ) < 49 / 100 + 3 := by norm_num
      have hfrac : (1 / 30 : ℝ) / (ρ₀.re + 3) ≤ (1 / 30 : ℝ) / (49 / 100 + 3) := by
        refine div_le_div_of_nonneg_left (by norm_num) hdenpos ?_
        linarith
      have hFrac16 : 16 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) ≤
          16 * ((1 / 30 : ℝ) / (49 / 100 + 3)) :=
        mul_le_mul_of_nonneg_left hfrac (by norm_num)
      have hF0 : 0 ≤ 16 * ((1 / 30 : ℝ) / (49 / 100 + 3)) := by positivity
      have hprodP0 : 0 ≤ ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 := by positivity
      have hstep1 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (17 : ℝ) ^ (-ρ₀.re) ≤
          ((645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) / 24) * (1 / 4) :=
        mul_le_mul hprodR hpow (by positivity) (by norm_num)
      have hstep2 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (17 : ℝ) ^ (-ρ₀.re) *
            (16 * ((1 / 30 : ℝ) / (ρ₀.re + 3))) ≤
          ((645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) / 24) * (1 / 4) *
            (16 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        have hC0 : (0 : ℝ) ≤ 16 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) := by
          have h3 : 0 < ρ₀.re + 3 := by linarith [hρ_re]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        exact mul_le_mul hstep1 hFrac16 hC0 (by norm_num)
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hE : (EbdR : ℝ) = ((645 / 1000) * (157 / 100) * (64 / 25) * (89 / 25) / 24) * (1 / 4) *
          (16 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        dsimp only [EbdR]; norm_num
      exact le_of_eq hE.symm
    have hEbdR_le : (EbdR : ℝ) ≤ 2 / 100 := by
      have hq : ((EbdR : ℚ) : ℝ) ≤ ((2 / 100 : ℚ) : ℝ) := by
        have hq0 : EbdR ≤ (2 / 100 : ℚ) := by dsimp only [EbdR]; norm_num
        exact_mod_cast hq0
      push_cast at hq
      exact hq
    have hdiff_bound : ‖DirichletCharacter.LFunction χ cC‖ ≤
        36 / 100 + 2 / 100 + 2 / 100 := by
      have hc_re : cC.re = 1 / 2 := by simp [cC]
      have hc1_ne : cC ≠ 1 := hc_ne1 cC rfl
      have hde_c := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hde_r := hL_decomp ρ₀ (by linarith) hρ_ne1
      have h0 : Gfun ρ₀ = RemFun ρ₀ := by
        have h := hde_r
        rw [hLρ] at h
        exact sub_eq_zero.mp h.symm
      have hdiff_eq : DirichletCharacter.LFunction χ cC =
          (Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC) := by
        rw [hde_c, h0]; ring
      have hGdiff_le := hGdiff_rho ρ₀ hdρ'
      have hGdiff_le' : ‖Gfun ρ₀ - Gfun cC‖ ≤ 36 / 100 := by
        have hlt : 36 * ‖ρ₀ - cC‖ < 36 * (1 / 100) := by nlinarith
        have h1 : ‖Gfun ρ₀ - Gfun cC‖ ≤ 36 * ‖ρ₀ - cC‖ := by
          simpa only [norm_sub_rev] using hGdiff_le
        linarith
      have hLdiff_le : ‖DirichletCharacter.LFunction χ cC‖ ≤
          ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) := by
        calc ‖DirichletCharacter.LFunction χ cC‖ =
              ‖(Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC)‖ := by rw [hdiff_eq]
          _ ≤ ‖Gfun cC - Gfun ρ₀‖ + ‖RemFun ρ₀ - RemFun cC‖ := norm_add_le _ _
          _ = ‖Gfun ρ₀ - Gfun cC‖ + ‖RemFun ρ₀ - RemFun cC‖ := by rw [norm_sub_rev]
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + (‖RemFun ρ₀‖ + ‖RemFun cC‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) :=
              add_le_add le_rfl (add_le_add hRemR hRemC)
      have hsum : ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) ≤
          36 / 100 + 2 / 100 + 2 / 100 := by
        have h2 := add_le_add hGdiff_le' (add_le_add hEbdR_le hEbdC_le)
        linarith
      exact hLdiff_le.trans hsum
    have hEbdC_le' : (EbdC : ℝ) ≤ 2 / 100 := hEbdC_le
    linarith [hLc_low, hdiff_bound]
  have hχval11 : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      χ ((a : ℕ) : ZMod 17) = Complex.exp (2 * Real.pi * Complex.I / 16) ^ ((11 * nu17 a) % 16) := by
    intro a ha
    have h := hχval16 a ha
    rw [hk_eq11] at h
    simpa only [zroot] using h

  -- uniform weight bounds on grid points
  have hwt_gridA : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      ‖(a : ℂ) ^ (-TC (Sbox kk))‖ ≤ (5 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha16 := (Finset.mem_Icc.mp ha).2
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hbaseC : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hq : (-53 / 100 : ℚ) ≤ sigTab kk + 1 / 50000 := by linarith [hsig.1]
      have h3 : (-53 / 100 : ℝ) ≤ ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hq
      have h4 : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      linarith
    rw [hbaseC, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
    have hbase : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hexp : (-(TC (Sbox kk))).re ≤ 53 / 100 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : (a : ℝ) ^ (-(TC (Sbox kk))).re ≤ (a : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have ha16R : (a : ℝ) ≤ 16 := by exact_mod_cast ha16
    have h2 : (a : ℝ) ^ (53 / 100 : ℝ) ≤ (16 : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ha16R (by norm_num)
    exact h1.trans (h2.trans rpow_16_53_100_le_five_w4n9c)
  have hwt_gridM : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      ‖(((17 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ ≤ (7 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha16 := (Finset.mem_Icc.mp ha).2
    have hbpos : (0 : ℝ) < ((17 + a : ℕ) : ℝ) := by
      have : (0 : ℝ) < (17 + a : ℕ) := by exact_mod_cast (show 0 < 17 + a by omega)
      exact this
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      have hq : (-53 / 100 : ℚ) ≤ (Sbox kk).1 := by linarith [hsig.1, hsig.2]
      have hqR : (-53 / 100 : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hq
      rw [hre]; exact hqR
    have hnormc : ‖(((17 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ =
        ((17 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re := by
      have hbase : ((17 + a : ℕ) : ℂ) = (((17 + a : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    rw [hnormc]
    have hbase : (1 : ℝ) ≤ ((17 + a : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 17 + a by omega)
    have hexp : (-(TC (Sbox kk))).re ≤ 53 / 100 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : ((17 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re ≤
        ((17 + a : ℕ) : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have hb33 : ((17 + a : ℕ) : ℝ) ≤ 33 := by
      have : (17 + a : ℕ) ≤ 33 := by omega
      exact_mod_cast this
    have h2 : ((17 + a : ℕ) : ℝ) ^ (53 / 100 : ℝ) ≤ (33 : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hb33 (by norm_num)
    exact h1.trans (h2.trans rpow_33_53_100_le_seven_w4n9c)
  have hlogA_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 16 → Real.log (a : ℝ) ≤ (3 : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    rcases eq_or_lt_of_le ha1 with h1 | h2
    · subst h1; norm_num
    · have h := hlogtab a ha1 (by omega)
      have hh := abs_le.mp h
      have h2 : (ltab a : ℝ) ≤ (3 : ℝ) - 1 / 100000 := by
        interval_cases a <;> norm_num [ltab]
      linarith [hh.2]
  have hlogM_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      Real.log ((17 + a : ℕ) : ℝ) ≤ (4 : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have h := hlogtab (17 + a) (by omega) (by omega)
    have hh := abs_le.mp h
    have h2 : (ltab (17 + a) : ℝ) ≤ (4 : ℝ) - 1 / 100000 := by
      interval_cases a <;> norm_num [ltab]
    linarith [hh.2]
  have hgrid_main : ‖DirichletCharacter.LFunction χ (circleMap cC Rrad (π * (kk : ℝ) / 16))‖ ≤ 7 / 2 := by
    set s : ℂ := circleMap cC Rrad (π * (kk : ℝ) / 16) with hsdef
    have hcl := hSbox_close kk hkk
    have hcl_s : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
    have hsig := hSigRat kk hkk
    have hdpos : 0 < (dQtab kk : ℝ) := by exact_mod_cast (hDRat kk hkk).1
    have hdQposQ : (0 : ℚ) < dQtab kk := (hDRat kk hkk).1
    have hUp_le := hUp_norm kk hkk
    have hB1 : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have hd := hDRat kk hkk
      have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by linarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hdw : (dQtab kk : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have := hB1
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith
    have hdz : (dQtab kk : ℝ) ≤ ‖s - 1‖ := by
      have htri : ‖TC (Sbox kk) - 1‖ ≤ ‖s - 1‖ + ‖s - TC (Sbox kk)‖ := by
        have hs : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [hs]
        exact norm_sub_le _ _
      have hcl' : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith [hB1, htri, hcl']
    have hZ_le : ‖TC (Sbox kk)‖ ≤ (ZQtab kk : ℝ) := by
      have hZ := hZRat kk hkk
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := ZQtab kk) hZ.1 hZ.2
      simpa only [TC] using h
    have hRmax0 : (0 : ℝ) ≤ (RmaxQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RmaxQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 := by linarith
        have hZ2 : (0 : ℚ) ≤ ZQtab kk + 2 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RmaxQ]
        positivity
      exact_mod_cast hq
    have hRdiff0 : (0 : ℝ) ≤ (RdiffQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RdiffQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 / 100 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RdiffQ]
        positivity
      exact_mod_cast hq
    have hdiff_raw := G_diff_sum_bound17_w4n9c χ s (TC (Sbox kk)) (1 / 50000)
      ((dQtab kk : ℚ) : ℝ) ((ZQtab kk : ℚ) : ℝ) ((RmaxQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ) ((RdiffQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ)
      (fun _ => (5 : ℝ)) (fun _ => (7 : ℝ)) (fun _ => (3 : ℝ)) (fun _ => (4 : ℝ))
      (by norm_num) (by norm_num) hdpos hcl_s hdz hdw hZ_le
      (fun a ha => hwt_gridA kk hkk a ha)
      (fun a ha => hlogA_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => hwt_gridM kk hkk a ha)
      (fun a ha => hlogM_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds17_w4n9c a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).1
        rw [RmaxQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds17_w4n9c a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).2
        rw [RdiffQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      hRmax0 hRdiff0
    have hGdiff_le : ‖Gfun s - Gfun (TC (Sbox kk))‖ ≤ (GdiffQ kk : ℝ) := by
      have hGdiff_eq : Gfun s - Gfun (TC (Sbox kk)) =
          ∑ a ∈ Finset.Icc 1 16, χ ((a : ℕ) : ZMod 17) *
            (Tfun a s - Tfun a (TC (Sbox kk))) := by
        dsimp only [Gfun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a ha; ring
      rw [hGdiff_eq]
      refine hdiff_raw.trans ?_
      have hcast : ((GdiffQ kk : ℚ) : ℝ) =
          ∑ _a ∈ Finset.Icc 1 16,
            ((5 : ℝ) * ((1 / 50000 : ℝ) * 3 * (1 + (1 / 50000 : ℝ) * 3)) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * 4 * (1 + (1 / 50000 : ℝ) * 4)) *
                ((RmaxQ (dQtab kk) (ZQtab kk) : ℝ) + (1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ)) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ))) := by
        dsimp only [GdiffQ]
        rw [Finset.sum_const, Nat.card_Icc]
        push_cast
        norm_num
        ring
      rw [hcast]
    have hGbox_k := hG_box (Sbox kk) (shiftI kk) 11 (by norm_num) (by norm_num)
      (hshift_val kk) (hSbox_ne_one kk hkk)
      (hshift_props kk hkk).1 (hshift_props kk hkk).2.1
      (hshift_props kk hkk).2.2.1 (hshift_props kk hkk).2.2.2.1
      (hshift_props kk hkk).2.2.2.2
      (by intro a ha; exact hχval11 a ha)
    have hGbox_k' : ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 11)‖ ≤
        (ErrBoxFun (Sbox kk) (shiftI kk) 11 : ℝ) := by
      simpa only [Gfun] using hGbox_k
    have hG_le : ‖Gfun s‖ ≤ (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 11 : ℝ) +
        (GdiffQ kk : ℝ) := by
      have htri1 : ‖Gfun s‖ ≤ ‖Gfun (TC (Sbox kk))‖ + ‖Gfun s - Gfun (TC (Sbox kk))‖ := by
        have hs : Gfun s = Gfun (TC (Sbox kk)) + (Gfun s - Gfun (TC (Sbox kk))) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      have htri2 : ‖Gfun (TC (Sbox kk))‖ ≤
          ‖TC (Pbox (Sbox kk) (shiftI kk) 11)‖ +
            ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 11)‖ := by
        have hs : Gfun (TC (Sbox kk)) = TC (Pbox (Sbox kk) (shiftI kk) 11) +
            (Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 11)) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      linarith
    -- remainder bound at grid point
    have hs_re_gt : (-3 : ℝ) < s.re := by
      have hre := hRe_sig kk hkk
      have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
      have : s.re = (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by simp [hsdef]
      linarith
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have hcl1 : ‖1 - TC (Sbox kk)‖ ≤ 1 / 50000 := by
        simpa only [← hsdef, h1] using hcl
      have hd : ‖TC (Sbox kk) - 1‖ ≤ 1 / 50000 := by
        have htri : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [htri, h1]
        have hsub0 : (1 : ℂ) - 1 = 0 := by ring
        rw [hsub0, zero_sub, norm_neg]
        exact hcl1
      have hdQ := hDRat kk hkk
      have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
          (L := dQtab kk + 1 / 10000) (by linarith [hdQ.1]) hdQ.2
        have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
            TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
        rw [heq] at h
        exact h
      have hmin : (1 / 1000 : ℚ) ≤ dQtab kk := by
        have hklo : -16 ≤ kk := (abs_le.mp hkk).1
        have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
        interval_cases kk <;> (dsimp only [dQtab]; decide +kernel)
      have hminR : ((1 / 1000 : ℚ) : ℝ) ≤ (dQtab kk : ℝ) := by exact_mod_cast hmin
      push_cast at hminR
      have hplus : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by
        push_cast; ring
      linarith
    have hRem_le : ‖RemFun s‖ ≤ (RemQ kk : ℝ) := by
      have hraw := hRem_bound s hs_re_gt hs_ne1
      have hU := hU_norm kk hkk
      have hprodG : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 ≤
          (((Ut kk).1 : ℚ) * ((Ut kk).2.1 : ℚ) * ((Ut kk).2.2.1 : ℚ) *
            ((Ut kk).2.2.2 : ℚ) / 24 : ℚ) := by
        have h1 : ‖s‖ ≤ (((Ut kk).1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.1
        have h2 : ‖s + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.1
        have h3 : ‖s + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.1
        have h4 : ‖s + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.2
        have hrat := hUrat kk hkk
        have hU1n : (0 : ℝ) ≤ ((Ut kk).1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.1
          have heq : (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU2n : (0 : ℝ) ≤ ((Ut kk).2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.1
          have heq : (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU3n : (0 : ℝ) ≤ ((Ut kk).2.2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.1
          have heq : (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU4n : (0 : ℝ) ≤ ((Ut kk).2.2.2 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.2.1
          have heq : (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.2 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have h12 : ‖s‖ * ‖s + 1‖ ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
          have := mul_le_mul h1 h2 (norm_nonneg _) hU1n
          push_cast at this ⊢
          exact this
        have h123 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
          have hn3 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
            have : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 := by
              have := hrat.1; have := hrat.2.1; nlinarith
            exact_mod_cast this
          have := mul_le_mul h12 h3 (norm_nonneg _) hn3
          push_cast at this ⊢
          exact this
        have h1234 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) := by
          have hn4 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
            have hq1 : (0 : ℚ) ≤ (Ut kk).1 := by have := hrat.1; linarith
            have hq2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := hrat.2.1; linarith
            have hq3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := hrat.2.2.1; linarith
            have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 :=
              mul_nonneg (mul_nonneg hq1 hq2) hq3
            exact_mod_cast hq
          have := mul_le_mul h123 h4 (norm_nonneg _) hn4
          push_cast at this ⊢
          exact this
        have hEq : ((((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24) =
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
          push_cast; ring
        calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24
            ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24 :=
              div_le_div_of_nonneg_right h1234 (by norm_num)
          _ = (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := hEq
      have hfac_le : (17 : ℝ) ^ (-s.re) ≤ (remFac kk : ℝ) := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        dsimp only [remFac]
        by_cases h1 : (49 / 100 : ℚ) ≤ sigTab kk
        · rw [if_pos h1]
          have h1R : ((49 / 100 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h1
          push_cast at h1R
          have := rpow_neg_le_quarter_17_w4n9c (by linarith : (49 / 100 : ℝ) ≤ s.re)
          simpa using this
        · by_cases h2 : (3 / 10 : ℚ) ≤ sigTab kk
          · rw [if_neg h1, if_pos h2]
            have h2R : ((3 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h2
            push_cast at h2R
            have := rpow_neg_le_half_17_w4n9c (by linarith : (3 / 10 : ℝ) ≤ s.re)
            simpa using this
          · by_cases h3 : (0 : ℚ) ≤ sigTab kk
            · rw [if_neg h1, if_neg h2, if_pos h3]
              have h3R : (0 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h3
              have := rpow_neg_le_one_17_w4n9c (by linarith : (0 : ℝ) ≤ s.re)
              simpa using this
            · by_cases h4 : (-1 / 10 : ℚ) ≤ sigTab kk
              · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
                have h4R : ((-1 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h4
                push_cast at h4R
                have := rpow_neg_le_three_halves_17_w4n9c (by linarith : (-1 / 10 : ℝ) ≤ s.re)
                simpa using this
              · by_cases h5 : (-1 / 4 : ℚ) ≤ sigTab kk
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                  have h5R : ((-1 / 4 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h5
                  push_cast at h5R
                  have := rpow_neg_le_21_10_17_w4n9c (by linarith : (-1 / 4 : ℝ) ≤ s.re)
                  simpa using this
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                  have := rpow_neg_le_nine_halves_17_w4n9c (by linarith : (-53 / 100 : ℝ) ≤ s.re)
                  simpa using this
      have hdenpos : (0 : ℝ) < (sigTab kk : ℝ) + 3 := by
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        linarith
      have hden_le : (sigTab kk : ℝ) + 3 ≤ s.re + 3 := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        linarith
      have hfrac_le : (1 / 30 : ℝ) / (s.re + 3) ≤ (1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by norm_num) hdenpos hden_le
      have hfac12_le : 16 * ((1 / 30 : ℝ) / (s.re + 3)) ≤
          16 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
      have hfac0 : 0 ≤ (remFac kk : ℝ) := by
        have : (0 : ℚ) ≤ remFac kk := by
          dsimp only [remFac]
          split_ifs <;> norm_num
        exact_mod_cast this
      have hprod0 : 0 ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
        have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 := by
          have h1 : (0 : ℚ) ≤ (Ut kk).1 := by have := (hUrat kk hkk).1; linarith
          have h2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := (hUrat kk hkk).2.1; linarith
          have h3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := (hUrat kk hkk).2.2.1; linarith
          have h4 : (0 : ℚ) ≤ (Ut kk).2.2.2 := by have := (hUrat kk hkk).2.2.2.1; linarith
          have h12 := mul_nonneg h1 h2
          have h123 := mul_nonneg h12 h3
          have h1234 := mul_nonneg h123 h4
          exact div_nonneg h1234 (by norm_num)
        exact_mod_cast hq
      have hstep1 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (17 : ℝ) ^ (-s.re) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) :=
        mul_le_mul hprodG hfac_le (by positivity) hprod0
      have hstep2 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (17 : ℝ) ^ (-s.re) *
            (16 * ((1 / 30 : ℝ) / (s.re + 3))) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (16 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        have hC0 : (0 : ℝ) ≤ 16 * ((1 / 30 : ℝ) / (s.re + 3)) := by
          have h3 : 0 < s.re + 3 := by linarith [hs_re_gt]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        have hB0 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) := mul_nonneg hprod0 hfac0
        exact mul_le_mul hstep1 hfac12_le hC0 hB0
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hEq : (RemQ kk : ℝ) =
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (16 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        dsimp only [RemQ]
        push_cast
        try rfl
        try ring_nf
      exact le_of_eq hEq.symm
    have hL_le : ‖DirichletCharacter.LFunction χ s‖ ≤
        (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 11 : ℝ) +
          (GdiffQ kk : ℝ) + (RemQ kk : ℝ) := by
      have hde := hL_decomp s hs_re_gt hs_ne1
      have htri : ‖DirichletCharacter.LFunction χ s‖ ≤ ‖Gfun s‖ + ‖RemFun s‖ := by
        rw [hde]
        exact norm_sub_le _ _
      linarith [hG_le, hRem_le]
    have hErr_le : ErrBoxFun (Sbox kk) (shiftI kk) 11 ≤ (ErrTab kk : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      dsimp only [ErrTab, ErrBoxFun, Sbox, Spos, shiftI, tQ]
      interval_cases kk <;> decide +kernel
    have htotalQ : UpTab kk + ErrTab kk + GdiffQ kk + RemQ kk ≤ (7 / 2 : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      interval_cases kk <;>
        (dsimp only [UpTab, ErrTab, GdiffQ, RemQ, remFac, Ut, dQtab, ZQtab, sigTab,
          RmaxQ, RdiffQ];
         norm_num)
    have htotalR : (UpTab kk : ℝ) + (ErrTab kk : ℝ) + (GdiffQ kk : ℝ) +
        (RemQ kk : ℝ) ≤ 7 / 2 := by
      have hcast : ((UpTab kk + ErrTab kk + GdiffQ kk + RemQ kk : ℚ) : ℝ) ≤
          ((7 / 2 : ℚ) : ℝ) := by exact_mod_cast htotalQ
      push_cast at hcast
      norm_num at hcast
      exact hcast
    have hErr_leR : (ErrBoxFun (Sbox kk) (shiftI kk) 11 : ℝ) ≤ (ErrTab kk : ℝ) := by
      have h : ((ErrBoxFun (Sbox kk) (shiftI kk) 11 : ℚ) : ℝ) ≤ ((ErrTab kk : ℚ) : ℝ) := by
        exact_mod_cast hErr_le
      push_cast at h
      exact h
    have hL_le' : ‖DirichletCharacter.LFunction χ s‖ ≤
        (UpTab kk : ℝ) + (ErrTab kk : ℝ) + (GdiffQ kk : ℝ) + (RemQ kk : ℝ) := by
      linarith [hL_le, hErr_leR]
    exact hL_le'.trans htotalR
  have htarget_eq : circleMap cC Rrad (π * (kk : ℝ) / 16) =
      circleMap (⟨1 / 2, 39131 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16) := by
    simp only [circleMap, Rrad, hceq]
  have hmain' : ‖DirichletCharacter.LFunction χ
      (circleMap (⟨1 / 2, 39131 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16))‖ ≤ 7 / 2 := by
    rw [← htarget_eq]
    exact hgrid_main
  exact hmain'

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
