import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

/-!
The second major arc polynomial in Perelli Pintz 1993 page 46 display 11.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMajor

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open LeanLab.Halupczok2012.Decomp398a (secondPoly phase)
open LeanLab.PNTPort

/-- Perelli Pintz 1993 page 46 display 11. The full interval major arc
approximation gives the squared integral uniformly in the reduced residue. -/
theorem a8_R2_mean_square_proved : A8Stmt := by
  intro ε A C' hε hA hC
  let B := bigB ε A
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  let R := C' + 4 * B + 2
  obtain ⟨c, hc, K, hK, hmajor⟩ :=
    Vinogradov.major_arc_of_SW PsiChi.siegelWalfisz (2 * B) (by positivity)
  obtain ⟨M, hM, hm⟩ := BV.exp_neg_sqrt_log_le (c / 3) (by positivity) (R + B)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (log_rpow_le_eventually R
    (s := 7 / 24) (by norm_num) (c := 1) one_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (log_rpow_le_eventually (R + 2)
    (s := 7 / 12) (by norm_num) (c := 1) one_pos)
  let J := (7 + K * M + B / Real.log 2) * (1 + 2 * Real.pi)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨2 * J ^ 2, max (Real.exp 12) (max N₁ N₂), ?_⟩
  intro N Y q a hN hNY hYN hq ha
  have hNexp : Real.exp 12 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hNexp
  have hN16 : 16 ≤ N := by
    have h := Real.add_one_le_exp (6 : ℝ)
    have he : Real.exp 12 = Real.exp 6 * Real.exp 6 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  let L := Real.log N
  have hL12 : 12 ≤ L := (Real.le_log_iff_exp_le hN0).2 hNexp
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hYp : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
      (show 7 / 12 ≤ 7 / 12 + ε by linarith)).trans hNY
  let n := ⌊Y⌋₊
  have hquarter : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hN16
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    norm_num at h
    exact h
  have h2Y : 2 ≤ Y := hquarter.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
      (by norm_num : (1 / 4 : ℝ) ≤ 7 / 12)).trans hYp)
  have hY : 0 < Y := by linarith
  have hnN : (n : ℝ) ≤ N := (Nat.floor_le hY.le).trans hYN
  have hnPow : N ^ (1 / 3 : ℝ) ≤ n := by
    have he : 2 * N ^ (1 / 3 : ℝ) ≤ Y := by
      calc
        _ ≤ N ^ (1 / 4 : ℝ) * N ^ (1 / 3 : ℝ) := by gcongr
        _ = N ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
        _ ≤ _ := hYp
    have hone : 1 ≤ N ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith [Nat.lt_floor_add_one Y]
  have hn0 : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hN0 _).trans_le hnPow
  have hLn : L / 3 ≤ Real.log n := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 (1 / 3 : ℝ)) hnPow
    rw [Real.log_rpow hN0] at h
    linarith
  have hnExp : Real.exp 4 ≤ n := (Real.le_log_iff_exp_le hn0).1 (by linarith)
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqL : (q : ℝ) ≤ L ^ B := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hq).2
  have hqLn : (q : ℝ) ≤ Real.log n ^ (2 * B) := by
    have hn3 : 3 ≤ Real.log n := by linarith
    have h : L ≤ Real.log n ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.log n by linarith) (sub_nonneg.mpr hn3)]
    calc
      _ ≤ L ^ B := hqL
      _ ≤ (Real.log n ^ 2) ^ B := Real.rpow_le_rpow hL.le h hB.le
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log n)]; norm_num
  have hcop : IsCoprime (a : ℤ) (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa only [Int.gcd_natCast_natCast] using (mem_filter.mp ha).2)
  have hlogq : Real.log q ≤ B * L := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < q) hqL
    rw [Real.log_rpow hL] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hL]) hB.le)
  have hlogn : Real.log n ≤ L := Real.log_le_log hn0 hnN
  have hroot : Real.sqrt L / 3 ≤ Real.sqrt (Real.log n / 2) := by
    rw [Real.le_sqrt (by positivity) (by linarith : 0 ≤ Real.log n / 2)]
    rw [div_pow, Real.sq_sqrt hL.le]
    linarith
  have hsmall : Real.sqrt n ≤ Y * L ^ (-R) := by
    have hYroot : N ^ (7 / 24 : ℝ) ≤ Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow, show (7 / 24 : ℝ) = 7 / 12 * (1 / 2) by norm_num,
        Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow (by positivity) hYp (by norm_num)
    have hLR : L ^ R ≤ Real.sqrt Y := by
      have hh := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      rw [one_mul] at hh
      exact hh.trans hYroot
    refine (Real.sqrt_le_sqrt (Nat.floor_le hY.le)).trans ?_
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    calc
      _ ≤ Real.sqrt Y * Real.sqrt Y := by gcongr
      _ = Y := Real.mul_self_sqrt hY.le
  have hlarge : K * (q : ℝ) * n * Real.exp (-c * Real.sqrt (Real.log n / 2)) ≤
      K * M * (Y * L ^ (-R)) := by
    have he : Real.exp (-c * Real.sqrt (Real.log n / 2)) ≤ Real.exp (-(c / 3) * Real.sqrt L) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hroot hc.le]
    calc
      _ ≤ K * L ^ B * Y * Real.exp (-(c / 3) * Real.sqrt L) := by
        gcongr
        exact Nat.floor_le hY.le
      _ ≤ K * L ^ B * Y * (M / L ^ (R + B)) :=
        mul_le_mul_of_nonneg_left (hm N (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hL, Real.rpow_neg hL.le]
        field_simp
  have hbad : Real.log q / Real.log 2 * Real.log n ≤ B / Real.log 2 * (Y * L ^ (-R)) := by
    have hLR : L ^ (R + 2) ≤ Y := by
      have hh := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      rw [one_mul] at hh
      exact hh.trans hYp
    have hL2 : L ^ 2 ≤ Y * L ^ (-R) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _),
        ← Real.rpow_two L, ← Real.rpow_add hL, add_comm (2 : ℝ)]
      exact hLR
    calc
      _ ≤ B * L / Real.log 2 * L := by
        gcongr
      _ = B / Real.log 2 * L ^ 2 := by ring
      _ ≤ _ := by gcongr
  let w := arcWidth N Y ε A q
  have hw : 0 < w := by dsimp [w, arcWidth, L, B]; positivity
  have hf (η : ℝ) (hη : η ∈ xiArc N Y ε A q) :
      ‖secondR Y q a η‖ ≤ J * Y * L ^ (2 * B - R) := by
    have hphase : 1 + 2 * Real.pi * |η| * (n : ℝ) ≤ (1 + 2 * Real.pi) * L ^ (2 * B) := by
      have hη' : |η| ≤ w := abs_le.mpr ⟨hη.1.le, hη.2.le⟩
      have hwY : w * Y ≤ L ^ (2 * B) := by
        dsimp [w, arcWidth, L, B]
        rw [show (Real.log N ^ (2 * bigB ε A) / ((q : ℝ) * Y)) * Y =
          Real.log N ^ (2 * bigB ε A) / (q : ℝ) by field_simp]
        exact div_le_self (Real.rpow_nonneg hL.le _) hqR
      have h := calc
        |η| * (n : ℝ) ≤ w * Y := mul_le_mul hη' (Nat.floor_le hY.le) (Nat.cast_nonneg _) hw.le
        _ ≤ L ^ (2 * B) := hwY
      have hLpow : 1 ≤ L ^ (2 * B) := Real.one_le_rpow hL1 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)]
    have hb := hmajor n hnExp q hq1 hqLn (a : ℤ) hcop η
    have hpoly : secondR Y q a η = Vinogradov.S n ((a : ℝ) / q + η) -
        (μ q : ℂ) / q.totient * Vinogradov.V n η := by
      unfold secondR secondPoly secondT Vinogradov.S Vinogradov.V
      simp only [Split398aMinor.kRange_zero Y hY.le, n, phase]
    rw [hpoly]
    have hbracket :
        7 * Real.sqrt n + (q : ℝ) * K * n * Real.exp (-c * Real.sqrt (Real.log n / 2)) +
          Real.log q / Real.log 2 * Real.log n ≤
        (7 + K * M + B / Real.log 2) * (Y * L ^ (-R)) := by
      linarith [mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 7)]
    calc
      _ ≤ _ := by simpa only [Int.cast_natCast] using hb
      _ ≤ (7 + K * M + B / Real.log 2) * (Y * L ^ (-R)) *
          ((1 + 2 * Real.pi) * L ^ (2 * B)) :=
        mul_le_mul hbracket hphase (by positivity) (by positivity)
      _ = _ := by
        dsimp only [J]
        rw [show (2 * B - R : ℝ) = -R + 2 * B by ring, Real.rpow_add hL]
        ring
  have hcPoly : Continuous (fun η => ‖secondR Y q a η‖ ^ 2) := by
    unfold secondR secondPoly secondT phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  change (∫ η in Set.Ioo (-w) w, ‖secondR Y q a η‖ ^ 2) ≤ _
  have hvol : 2 * w ≤ 2 * L ^ (2 * B) / Y := by
    dsimp [w, arcWidth, L, B]
    rw [show (2 : ℝ) * (Real.log N ^ (2 * bigB ε A) / ((q : ℝ) * Y)) =
      (2 * Real.log N ^ (2 * bigB ε A) / Y) / q by field_simp]
    exact div_le_self (by positivity) hqR
  calc
    _ ≤ ∫ η in Set.Ioo (-w) w, (J * Y * L ^ (2 * B - R)) ^ 2 := by
      apply setIntegral_mono_on
      · exact hcPoly.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      · exact integrableOn_const measure_Ioo_lt_top.ne
      · exact measurableSet_Ioo
      · exact fun η hη => pow_le_pow_left₀ (norm_nonneg _) (hf η hη) 2
    _ = 2 * w * (J * Y * L ^ (2 * B - R)) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
      ring
    _ ≤ (2 * L ^ (2 * B) / Y) * (J * Y * L ^ (2 * B - R)) ^ 2 :=
      mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
    _ = 2 * J ^ 2 * Y * L ^ (6 * B - 2 * R) := by
      have hp : (L ^ (2 * B - R)) ^ 2 = L ^ ((2 * B - R) * (2 : ℝ)) := by
        rw [Real.rpow_mul hL.le, Real.rpow_two]
      rw [mul_pow, mul_pow, hp,
        show (6 * B - 2 * R : ℝ) = 2 * B + (2 * B - R) * 2 by ring, Real.rpow_add hL]
      field_simp
    _ ≤ _ := by
      change 2 * J ^ 2 * Y * L ^ (6 * B - 2 * R) ≤ 2 * J ^ 2 * Y * L ^ (-C')
      gcongr
      dsimp [R]
      linarith

end LeanLab.Halupczok2012.Split398aMajor
