/-
The lab bound for the g window at outer y zero.
The relative window and integration interval use P0069 page 3 display 1.9.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_integral_bound
import LeanLab.BHP1997.GWindowArithmeticBounds
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace LeanLab.BHP1997.GWindowTask973

open DecompC165d

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem smallPrimes_data : ∀ p ∈ smallPrimes, p.Prime ∧ p ≤ 31 := by
  decide +kernel

private theorem smallPrimes_complete {p : ℕ} (hp : p.Prime) (hlt : p < 37) :
    p ∈ smallPrimes := by
  interval_cases p <;> norm_num [smallPrimes] at *

private theorem upperG_eq_smallPrimeSift {ε Y : ℝ}
    (hlo : 31 < Y ^ upperC1 ε) (hhi : Y ^ upperC1 ε ≤ 37) {n : ℕ} (hn : n ≠ 0) :
    upperG ε Y n = if ∀ p ∈ smallPrimes, ¬p ∣ n then 1 else 0 := by
  classical
  unfold upperG upperRough
  congr 1
  apply propext
  constructor
  · intro h p hp hdiv
    obtain ⟨hprime, h31⟩ := smallPrimes_data p hp
    have hc : (p : ℝ) ≤ 31 := by exact_mod_cast h31
    exact (not_le_of_gt (hc.trans_lt hlo)) (h p (hprime.mem_primeFactors hdiv hn))
  · intro h p hp
    by_contra hLower
    have hp37 : (p : ℝ) < 37 := (lt_of_not_ge hLower).trans_le hhi
    have hp37Nat : p < 37 := by exact_mod_cast hp37
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    exact h p (smallPrimes_complete hpPrime hp37Nat) (Nat.mem_primeFactors.mp hp).2.1

noncomputable def windowChar : DirichletCharacter ℂ 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

private theorem windowChar_zero : windowChar (0 : ZMod 3) = 0 := by
  simp [windowChar, MulChar.ringHomComp_apply]

private theorem windowChar_one : windowChar (1 : ZMod 3) = 1 := map_one _

private theorem windowChar_two : windowChar (2 : ZMod 3) = -1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rintro ⟨t, ht⟩
    fin_cases t <;> revert ht <;> decide +kernel
  simp [windowChar, MulChar.ringHomComp_apply, h]

private theorem windowChar_ne_one : windowChar ≠ 1 := by
  intro h
  have heq := congrArg (fun χ : DirichletCharacter ℂ 3 => χ (2 : ZMod 3)) h
  rw [windowChar_two, MulChar.one_apply (show IsUnit (2 : ZMod 3) by decide)] at heq
  norm_num at heq

private theorem windowChar_nat (n : ℕ) :
    windowChar (n : ZMod 3) = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  have hx : ((n % 3 : ℕ) : ZMod 3) = (n : ZMod 3) := by simp
  rw [← hx]
  have hr := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = k at hr ⊢
  interval_cases k <;> norm_num [windowChar_zero, windowChar_one, windowChar_two]

end LeanLab.BHP1997.GWindowTask973

open scoped BigOperators
namespace LeanLab.BHP1997.GWindowTask973
open DecompC165d

noncomputable def signedSiftCoeff (ε Y : ℝ) (n : ℕ) : ℂ :=
  ((upperG ε Y n : ℝ) : ℂ) * windowChar (n : ZMod 3)

def pairSign (n d : ℕ) : ℤ :=
  if d % 2 = 1 then 0 else
    if d % 3 = 0 then
      if n % 6 = 1 ∨ n % 6 = 5 then 1 else 0
    else if d % 3 = 1 then
      if n % 6 = 1 then -1 else 0
    else if n % 6 = 5 then -1 else 0

private theorem signedSiftCoeff_pair {ε Y : ℝ}
    (hlo : 31 < Y ^ upperC1 ε) (hhi : Y ^ upperC1 ε ≤ 37)
    {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (signedSiftCoeff ε Y n * (starRingEnd ℂ) (signedSiftCoeff ε Y (n + d))).re =
      if ∀ p ∈ roughPrimes, n % p ≠ 0 ∧ (n + d) % p ≠ 0 then (pairSign n d : ℝ) else 0 := by
  classical
  have hpr : smallPrimes = 2 :: 3 :: roughPrimes := rfl
  have hfit : (∀ p ∈ roughPrimes, n % p ≠ 0 ∧ (n + d) % p ≠ 0) ↔
      (∀ p ∈ roughPrimes, n % p ≠ 0) ∧ (∀ p ∈ roughPrimes, (n + d) % p ≠ 0) := by
    constructor
    · exact fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩
    · exact fun h p hp => ⟨h.1 p hp, h.2 p hp⟩
  have hn2 : n % 2 = (n % 6) % 2 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)).symm
  have hd2 : d % 2 = (d % 6) % 2 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)).symm
  have hn3 : n % 3 = (n % 6) % 3 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)).symm
  have hd3 : d % 3 = (d % 6) % 3 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)).symm
  have hnd2 : (n + d) % 2 = (n % 6 + d % 6) % 2 := by
    rw [Nat.add_mod n d, hn2, hd2]
    exact (Nat.add_mod _ _ _).symm
  have hnd3 : (n + d) % 3 = (n % 6 + d % 6) % 3 := by
    rw [Nat.add_mod n d, hn3, hd3]
    exact (Nat.add_mod _ _ _).symm
  simp only [signedSiftCoeff, upperG_eq_smallPrimeSift hlo hhi hn,
    upperG_eq_smallPrimeSift hlo hhi (show n + d ≠ 0 by omega),
    hpr, List.forall_mem_cons, Nat.dvd_iff_mod_eq_zero, hfit]
  by_cases hnR : ∀ p ∈ roughPrimes, n % p ≠ 0
  · by_cases hdR : ∀ p ∈ roughPrimes, (n + d) % p ≠ 0
    · simp only [windowChar_nat, pairSign,
        hn2, hd2, hn3, hd3, hnd2, hnd3]
      have hn6 := Nat.mod_lt n (by decide : 0 < 6)
      have hd6 := Nat.mod_lt d (by decide : 0 < 6)
      generalize n % 6 = i at hn6 ⊢
      generalize d % 6 = j at hd6 ⊢
      interval_cases i <;> interval_cases j <;> norm_num
      all_goals rw [ite_eq_left hdR, ite_eq_left hnR, ite_eq_left (And.intro hnR hdR)]
    · simp [hdR]
  · simp [hnR]

end LeanLab.BHP1997.GWindowTask973


namespace LeanLab.BHP1997.GWindowTask973
open DecompC165d
open scoped BigOperators

private theorem contribution_upper_endpoint {d : ℕ} (hd : d < 108) :
    lowerEndpoint d ≤ upperEndpoint d := by
  simp only [lowerEndpoint, upperEndpoint, windowScale]
  omega

private theorem contribution_spec {ε : ℝ}
    (hlo : 31 < (windowScale : ℝ) ^ upperC1 ε) (hhi : (windowScale : ℝ) ^ upperC1 ε ≤ 37)
    {d : ℕ} (hd : d < 108) (heven : d % 2 = 0) :
    (contribution d : ℝ) = ∑ n ∈ Finset.Ioc (lowerEndpoint d) (upperEndpoint d),
      (signedSiftCoeff ε windowScale n *
          (starRingEnd ℂ) (signedSiftCoeff ε windowScale (n + d))).re *
        (54 * (n : ℝ) - (d : ℝ) * windowScale) := by
  classical
  let S := Finset.Ioc (lowerEndpoint d) (upperEndpoint d)
  let H : ℕ → Prop := fun n => ∀ p ∈ roughPrimes, n % p ≠ 0 ∧ (n + d) % p ≠ 0
  let T : ℕ → ℝ := fun n => 54 * (n : ℝ) - (d : ℝ) * windowScale
  let R := siftedProgressionWeight windowScale d
    (lowerEndpoint d) (upperEndpoint d) roughPrimes 6
  have hres (r : ℕ) (hr : r < 6) :
      (R r : ℝ) = ∑ n ∈ S, if n % 6 = r ∧ H n then T n else 0 := by
    have hl : 6 * roughPrimes.prod ≤ lowerEndpoint d :=
      (show 6 * roughPrimes.prod ≤ windowScale by decide).trans (le_max_left _ _)
    have hm (n : ℕ) : n ≡ r [MOD 6] ↔ n % 6 = r := by
      simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
    simpa only [hm, S, H, T, R] using
      siftedProgressionWeight_spec (Y := windowScale) (d := d)
        (contribution_upper_endpoint hd) roughPrimes (by decide) (by decide)
        (by decide : 0 < 6) hr hl (by decide)
  have hpair (n : ℕ) (hn : n ∈ S) :
      (signedSiftCoeff ε windowScale n * (starRingEnd ℂ)
          (signedSiftCoeff ε windowScale (n + d))).re =
        if H n then (pairSign n d : ℝ) else 0 := by
    have hny := (Finset.mem_Ioc.mp hn).1
    exact signedSiftCoeff_pair hlo hhi (ne_of_gt (Nat.zero_le _ |>.trans_lt hny)) _
  change ((if d % 3 = 0 then R 1 + R 5 else
      if d % 3 = 1 then -R 1 else -R 5 : ℤ) : ℝ) = _
  have hodd : ¬ d % 2 = 1 := by omega
  by_cases hd0 : d % 3 = 0
  · rw [ite_eq_left hd0, Int.cast_add, hres 1 (by decide), hres 5 (by decide),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hpair n hn]
    by_cases hr1 : n % 6 = 1
    · by_cases hh : H n <;> simp [hh, hr1, pairSign, hodd, hd0, T]
    · by_cases hr5 : n % 6 = 5 <;> by_cases hh : H n <;>
        simp [hh, hr1, hr5, pairSign, hodd, hd0, T]
  · by_cases hd1 : d % 3 = 1
    · rw [ite_eq_right hd0, ite_eq_left hd1, Int.cast_neg, hres 1 (by decide),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpair n hn]
      by_cases hh : H n <;> by_cases hr1 : n % 6 = 1 <;>
        simp [hh, hr1, pairSign, hodd, hd1, T]
    · rw [ite_eq_right hd0, ite_eq_right hd1, Int.cast_neg, hres 5 (by decide),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hpair n hn]
      by_cases hh : H n <;> by_cases hr5 : n % 6 = 5 <;>
        simp [hh, hr5, pairSign, hodd, hd0, hd1, T]

end LeanLab.BHP1997.GWindowTask973


namespace LeanLab.BHP1997.GWindowTask973
open DecompC165d MeasureTheory
open scoped BigOperators

set_option maxRecDepth 10000 in
theorem signedSift_window_integral_exact {ε : ℝ}
    (hlo : 31 < (windowScale : ℝ) ^ upperC1 ε) (hhi : (windowScale : ℝ) ^ upperC1 ε ≤ 37) :
    ((windowScale : ℝ) + 54) * (∫ u in (windowScale : ℝ) / 2..3 * windowScale,
        ‖∑ m ∈ (Finset.Ioc windowScale (2 * windowScale)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * (54 / (windowScale : ℝ))),
          signedSiftCoeff ε windowScale m‖ ^ 2) = (exactNumerator : ℝ) := by
  let Y := windowScale
  let c := signedSiftCoeff ε Y
  let F (d : ℕ) : ℝ := ∑ n ∈ Finset.Ioc (lowerEndpoint d) (upperEndpoint d),
    (c n * (starRingEnd ℂ) (c (n + d))).re * (54 * (n : ℝ) - (d : ℝ) * Y)
  have hshift := g_window_integral_shift_sum (Y := Y) (W := 54) (by decide) (by decide) c
  have hdiag : (∑ m ∈ Finset.Ioc Y (2 * Y), ‖c m‖ ^ 2 * (54 * (m : ℝ))) =
      (contribution 0 : ℝ) := by
    rw [contribution_spec hlo hhi (d := 0) (by decide) (by decide)]
    have hself (m : ℕ) : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
        congrArg Complex.re (Complex.mul_conj (c m))
    simp only [lowerEndpoint, upperEndpoint, zero_mul, Nat.zero_div, max_eq_left (Nat.zero_le windowScale),
      Nat.sub_zero, Nat.add_zero, Nat.cast_zero, sub_zero, ← hself, c, Y]
  have hOff : (∑ d ∈ Finset.Ioo 0 108, F d) =
      ∑ k ∈ Finset.Ico 1 54, (contribution (2 * k) : ℝ) := by
    calc
      _ = ∑ d ∈ Finset.Ioo 0 108, if d % 2 = 0 then (contribution d : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        by_cases he : d % 2 = 0
        · rw [ite_eq_left he]
          exact (contribution_spec hlo hhi (Finset.mem_Ioo.mp hd).2 he).symm
        · rw [ite_eq_right he]
          apply Finset.sum_eq_zero
          intro n hn
          have hn' : n ≠ 0 := ne_of_gt ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
          have hodd : d % 2 = 1 := by omega
          rw [signedSiftCoeff_pair hlo hhi hn' d]
          simp [pairSign, hodd]
      _ = _ := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico] at *
          omega
        · intro k hk j hj he
          omega
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hd
          exact ⟨d / 2, Finset.mem_Ico.mpr (by omega), by omega⟩
  have hnum : (exactNumerator : ℝ) = (contribution 0 : ℝ) +
      2 * (∑ k ∈ Finset.Ico 1 54, (contribution (2 * k) : ℝ)) := by
    let f : ℕ → ℤ := fun k => (if k = 0 then 1 else 2) * contribution (2 * k)
    have hList : exactNumerator = ∑ k ∈ Finset.range 54, f k := by
      unfold exactNumerator
      simpa only [List.toFinset_range] using
        (List.sum_toFinset f (List.nodup_range (n := 54))).symm
    rw [hList, ← Finset.sum_range_add_sum_Ico _ (by decide : 1 ≤ 54), Int.cast_add,
      Finset.sum_range_one]
    have hf0 : f 0 = contribution 0 := by simp [f]
    rw [hf0]
    apply congrArg ((contribution 0 : ℝ) + ·)
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := Finset.mem_Ico.mp hk; omega
    simp [f, hk0]
  change _ = (exactNumerator : ℝ)
  rw [hnum]
  calc
    _ = (∑ m ∈ Finset.Ioc Y (2 * Y), ‖c m‖ ^ 2 * (54 * (m : ℝ))) +
      2 * (∑ d ∈ Finset.Ioo 0 108, F d) := hshift
    _ = _ := by rw [hdiag, hOff]

end LeanLab.BHP1997.GWindowTask973


namespace LeanLab.BHP1997.GWindowTask973

open LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.DecompC165d

private theorem natPow_rpow_div {y : ℝ} (hy : 0 ≤ y) (m n : ℕ) (hn : n ≠ 0) :
    (y ^ ((m : ℝ) / n)) ^ n = y ^ m := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    _ = (y ^ ((m : ℝ) / n)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = y ^ (((m : ℝ) / n) * n) := (Real.rpow_mul hy _ _).symm
    _ = y ^ m := by rw [div_mul_cancel₀ _ hn', Real.rpow_natCast]

private theorem lowerSievePower :
    (6 : ℝ) ^ (625 : ℕ) ≤ (3000000000000 : ℝ) ^ (39 : ℕ) := by
  have hFactor (u : ℝ) : u ^ (625 : ℕ) = u * (u ^ (16 : ℕ)) ^ (39 : ℕ) := by
    rw [← pow_mul, ← pow_succ']
  have h19 : (6 : ℝ) ≤ (19 / 18) ^ (39 : ℕ) := by
    calc
      _ ≤ (11 / 8 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ ((19 / 18 : ℝ) ^ (6 : ℕ)) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ (19 / 18 : ℝ) ^ (39 : ℕ) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc
    (6 : ℝ) ^ 625 = 6 * ((6 : ℝ) ^ 16) ^ (39 : ℕ) := hFactor _
    _ ≤ (19 / 18 : ℝ) ^ (39 : ℕ) * ((6 : ℝ) ^ 16) ^ (39 : ℕ) :=
      mul_le_mul_of_nonneg_right h19 (by positivity)
    _ = ((19 / 18 : ℝ) * 6 ^ (16 : ℕ)) ^ (39 : ℕ) := (mul_pow _ _ _).symm
    _ ≤ (3000000000000 : ℝ) ^ (39 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem lowerRoughPower :
    (31 : ℝ) ^ (250 : ℕ) < (3000000000000 : ℝ) ^ (31 : ℕ) := by
  have hFactor (u : ℝ) : u ^ (250 : ℕ) = (u ^ (8 : ℕ)) ^ (31 : ℕ) * u ^ (2 : ℕ) := by
    rw [← pow_mul, ← pow_add]
  calc
    (31 : ℝ) ^ 250 = ((31 : ℝ) ^ 8) ^ (31 : ℕ) * 31 ^ (2 : ℕ) := hFactor _
    _ < ((31 : ℝ) ^ 8) ^ (31 : ℕ) * 2 ^ (31 : ℕ) :=
      mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ = (31 ^ (8 : ℕ) * 2 : ℝ) ^ (31 : ℕ) := (mul_pow _ _ _).symm
    _ ≤ (3000000000000 : ℝ) ^ (31 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem sieveFactorTest :
    let U : ℝ := (3000000000000 : ℝ) ^ (1 / 16 - 1 / 10 ^ 5 : ℝ)
    6 ≤ U ∧ U < 8 := by
  let Y : ℝ := 3000000000000
  have hY : 0 ≤ Y := by norm_num [Y]
  have hY1 : 1 ≤ Y := by norm_num [Y]
  have hl : (6 : ℝ) ≤ Y ^ ((39 : ℝ) / 625) := by
    apply le_of_pow_le_pow_left₀ (n := 625) (by decide) (Real.rpow_nonneg hY _)
    exact le_trans lowerSievePower (natPow_rpow_div hY 39 625 (by decide)).ge
  have hu : Y ^ ((1 : ℝ) / 16) < 8 := by
    apply lt_of_pow_lt_pow_left₀ 16 (by norm_num)
    have h := natPow_rpow_div hY 1 16 (by decide)
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans_lt (show (3000000000000 : ℝ) < (8 : ℝ) ^ 16 by norm_num [Y])
  exact ⟨hl.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)),
    (Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 16 - 1 / 10 ^ 5 : ℝ) ≤ 1 / 16 by
      norm_num)).trans_lt hu⟩

private theorem roughFactorTest :
    let U : ℝ := (3000000000000 : ℝ) ^ upperC1 (1 / 10 ^ 9)
    31 < U ∧ U < 37 := by
  let Y : ℝ := 3000000000000
  have hY : 0 ≤ Y := by norm_num [Y]
  have hY1 : 1 ≤ Y := by norm_num [Y]
  have hl : (31 : ℝ) < Y ^ ((31 : ℝ) / 250) := by
    apply lt_of_pow_lt_pow_left₀ 250 (Real.rpow_nonneg hY _)
    exact lowerRoughPower.trans_le (natPow_rpow_div hY 31 250 (by decide)).ge
  have hu : Y ^ ((1 : ℝ) / 8) < 37 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    have h := natPow_rpow_div hY 1 8 (by decide)
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans_lt (show (3000000000000 : ℝ) < (37 : ℝ) ^ 8 by norm_num [Y])
  exact ⟨hl.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [upperC1])),
    (Real.rpow_le_rpow_of_exponent_le hY1
      (show upperC1 (1 / 10 ^ 9) ≤ (1 / 8 : ℝ) by norm_num [upperC1])).trans_lt hu⟩

private theorem sieveQ_of_scale {ε x Y : ℝ} (hY : 0 ≤ Y) (hx : x ^ (11 / 20 + ε) = Y)
    (hl : 6 ≤ Y ^ (1 / 16 - 1 / 10 ^ 5 : ℝ)) (hu : Y ^ (1 / 16 - 1 / 10 ^ 5 : ℝ) < 8) :
    sieveQ ε x = 3 := by
  unfold sieveQ
  rw [hx, ← Real.rpow_mul hY,
    show (2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2) = 1 / 16 - 1 / 10 ^ 5 by ring]
  exact (Nat.floor_eq_iff (div_nonneg (Real.rpow_nonneg hY _) (by norm_num))).mpr
    ⟨by push_cast; linarith only [hl], by push_cast; linarith only [hu]⟩

private theorem has_scale {e Y : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hY4 : 4 ≤ Y) :
    ∃ x : ℝ, 4 ≤ x ∧ x ^ e = Y := by
  have hY1 : 1 ≤ Y := by linarith
  let x : ℝ := Y ^ e⁻¹
  have hxe : x ^ e = Y := by
    change (Y ^ e⁻¹) ^ e = Y
    rw [← Real.rpow_mul (by linarith : 0 ≤ Y), inv_mul_cancel₀ he.ne', Real.rpow_one]
  have hx1 : 1 ≤ x := Real.one_le_rpow hY1 (inv_nonneg.mpr he.le)
  have hYx : Y ≤ x := by
    calc
      Y = x ^ e := hxe.symm
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 he1
      _ = x := Real.rpow_one x
  exact ⟨x, hY4.trans hYx, hxe⟩

private theorem g_window_counterexample_scale :
    ∃ x : ℝ, 4 ≤ x ∧ x ^ (11 / 20 + 1 / 10 ^ 9 : ℝ) = 3000000000000 ∧
      sieveQ (1 / 10 ^ 9) x = 3 ∧
      31 < (3000000000000 : ℝ) ^ upperC1 (1 / 10 ^ 9) ∧
      (3000000000000 : ℝ) ^ upperC1 (1 / 10 ^ 9) < 37 := by
  obtain ⟨x, hx, hxscale⟩ := has_scale (e := (11 / 20 + 1 / 10 ^ 9 : ℝ))
    (Y := 3000000000000) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨x, hx, hxscale, sieveQ_of_scale (by norm_num) hxscale sieveFactorTest.1 sieveFactorTest.2,
    roughFactorTest.1, roughFactorTest.2⟩


end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973
open DecompC165b DecompC165d MeasureTheory
open scoped BigOperators

/-- The lab window inequality fails at outer y zero. -/
theorem g_window_integral_bound_refuted :
    ¬ (type_of% @LEAF_g_piece_window_integral_bound) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 9
  let Y : ℝ := (windowScale : ℝ)
  let z : ℝ := 54 / Y
  obtain ⟨x, hx, hxscale, hq, hlo, hhi⟩ := g_window_counterexample_scale
  have hxY : x ^ (11 / 20 + ε) = Y := hxscale
  have hq1 : 1 ≤ (3 : ℕ) := by decide
  have hqQ : 3 ≤ sieveQ ε x := hq.ge
  have hS : rightInterval ε x = Finset.Ioc windowScale (2 * windowScale) := by
    unfold rightInterval
    rw [hxY]
    change Finset.Ioc ⌊(windowScale : ℝ)⌋₊ ⌊2 * (windowScale : ℝ)⌋₊ = _
    rw [show 2 * (windowScale : ℝ) = ((2 * windowScale : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast, Nat.floor_natCast]
  have hzl : ((3 : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z := by
    rw [hxY, hq]
    norm_num [z, Y, windowScale]
  have hzu : z ≤ 6 * (3 : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) := by
    rw [hxY, hq]
    norm_num [z, Y, windowScale]
  have hb := h ε (by norm_num [ε]) (by norm_num [ε]) hx hq1 hqQ windowChar_ne_one
    (y := 0) (z := z) (by norm_num) (by norm_num [z, Y, windowScale]) hzl hzu
  rw [hxY, hS, zero_mul, zero_add, one_mul] at hb
  have hExact := signedSift_window_integral_exact (ε := ε) hlo hhi.le
  have hh : (Y + 54) * (3 * Y - Y / 2) < (exactNumerator : ℝ) :=
    exactNumerator_exceeds_window
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ Y + 54 by norm_num [Y, windowScale])
  change (Y + 54) * (∫ u in Y / 2..3 * Y,
    ‖∑ m ∈ (Finset.Ioc windowScale (2 * windowScale)).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
      signedSiftCoeff ε Y m‖ ^ 2) ≤ (Y + 54) * (3 * Y - Y / 2) at hb'
  exact (not_le_of_gt hh) (hExact ▸ hb')

/-- The unequal-index form of the lab inequality also fails. -/
theorem g_window_off_diagonal_bound_refuted :
    ¬ (type_of% @DecompC165d.LEAF_g_piece_window_off_diagonal_bound) := by
  intro h
  apply g_window_integral_bound_refuted
  intro ε hε hε8 x hx q hq hqQ χ hχ y z hy hz hz1 hz2
  have hexact := DecompC165d.LEAF_g_piece_window_integral_diagonal_identity
    (DecompC165b.rightInterval ε x)
    (fun m => ((DecompC165d.upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q))
    z (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))
  have hb := h ε hε hε8 hx hq hqQ hχ hy hz hz1 hz2
  rw [hexact]
  linarith

end LeanLab.BHP1997.GWindowTask973
