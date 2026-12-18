/-
Derived estimates for the character sum on P0088 pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open LeanLab.KumchevLiu2007 Task556a
open scoped Classical

/-- The right closed interval ending at N starts at the integer a when its
excluded left endpoint is a minus one. This fixes the endpoint convention
between PP1993 page 45 display 6 and P0088 page 5. -/
theorem kRange_to_common_end (a : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    LeanLab.Halupczok2012.kRange ((a : ℝ) - 1) (N - ((a : ℝ) - 1)) =
      Finset.Ico a (⌊N⌋₊ + 1) := by
  have hend : ((a : ℝ) - 1) + (N - ((a : ℝ) - 1)) = N := by ring
  ext m
  have hleft : (a : ℝ) - 1 < (m : ℝ) ↔ a ≤ m := by
    rw [sub_lt_iff_lt_add, ← Nat.cast_succ, Nat.cast_lt, Nat.lt_succ_iff]
  simp only [LeanLab.Halupczok2012.kRange, hend, Finset.mem_filter, Finset.mem_Icc,
    zero_le, true_and, Finset.mem_Ico, Nat.lt_succ_iff, Nat.le_floor_iff hN, hleft]
  exact ⟨And.right, fun h => ⟨by exact_mod_cast h.2.trans (Nat.le_ceil N), h⟩⟩

/-- PP1993 page 45 display 6 on two intervals ending at X plus Y controls
every integer subinterval of the P0088 window. The input is the existing
Halupczok2012 short Siegel Walfisz statement. -/
theorem psi_subinterval_of_shortSW
    (hSW : LeanLab.Halupczok2012.Split398aMajor.ShortSW) (A B η : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X Y : ℝ, X0 ≤ X → 1 ≤ Y →
      (X + Y) ^ (7 / 12 + η) ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (χ : DirichletCharacter ℂ q) (a b : ℕ), 1 ≤ a → a ≤ b →
        X - Y ≤ (a : ℝ) → (b : ℝ) ≤ X + 1 →
        ‖∑ m ∈ Finset.Ico a b, (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
          (if χ = 1 then (1 : ℂ) else 0))‖ ≤ C * Y * Real.log X ^ (-A) := by
  classical
  obtain ⟨K, N0, hK⟩ := hSW η B A hη hB hA
  refine ⟨6 * (|K| + 1), max N0 2, by positivity, ?_⟩
  intro X Y hX hY hscale q hq hqX χ a b ha hab hal hbr
  let N := X + Y
  let d : ℂ := if χ = 1 then 1 else 0
  let f : ℕ → ℂ := fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXN : X ≤ N := by dsimp [N]; linarith
  have hNp : 0 < N := by linarith
  have hNX : N0 ≤ N := ((le_max_left _ _).trans hX).trans hXN
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < X) hXN
  have hqN := hqX.trans (Real.rpow_le_rpow hLX.le hlog hB.le)
  have hdec := Real.rpow_le_rpow_of_nonpos hLX hlog (neg_nonpos.mpr hA.le)
  have ht (t : ℕ) (hat : a ≤ t) (htb : t ≤ b) :
      ‖(∑ m ∈ Finset.Ico t (⌊N⌋₊ + 1), f m) - d * ((N - ((t : ℝ) - 1) : ℝ) : ℂ)‖ ≤
        (|K| + 1) * (3 * Y) * Real.log X ^ (-A) := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ha.trans hat
    have htl : X - Y ≤ (t : ℝ) := hal.trans (by exact_mod_cast hat)
    have htr : (t : ℝ) ≤ X + 1 := le_trans (by exact_mod_cast htb) hbr
    let H := N - ((t : ℝ) - 1)
    have hlen : Y ≤ H := by dsimp [H, N]; linarith
    have hupper : H ≤ 3 * Y := by dsimp [H, N]; linarith
    have hH0 : 0 ≤ H := by linarith
    have hh := hK N H q χ hNX (hscale.trans hlen) (by dsimp [H]; linarith) hq hqN
    have hstart : N - H = (t : ℝ) - 1 := by dsimp [H]; ring
    rw [hstart, kRange_to_common_end t hNp.le] at hh
    apply hh.trans
    exact mul_le_mul (mul_le_mul ((le_abs_self K).trans (by linarith)) hupper hH0 (by positivity))
      hdec (Real.rpow_nonneg (hLX.le.trans hlog) _) (by positivity)
  have h1 := ht a le_rfl hab
  have h2 := ht b hab le_rfl
  have hbN : b ≤ ⌊N⌋₊ + 1 := by
    exact Nat.le_succ_of_le (Nat.le_floor (hbr.trans (by dsimp [N]; linarith)))
  have hcut := Finset.sum_Ico_consecutive f hab hbN
  have hcard : ((Finset.Ico a b).card : ℂ) = (b : ℂ) - a := by
    rw [Nat.card_Ico, Nat.cast_sub hab]
  change ‖∑ m ∈ Finset.Ico a b, (f m - d)‖ ≤ _
  have he : (∑ m ∈ Finset.Ico a b, (f m - d)) =
      ((∑ m ∈ Finset.Ico a (⌊N⌋₊ + 1), f m) - d * ((N - ((a : ℝ) - 1) : ℝ) : ℂ)) -
      ((∑ m ∈ Finset.Ico b (⌊N⌋₊ + 1), f m) - d * ((N - ((b : ℝ) - 1) : ℝ) : ℂ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hcut]
    push_cast
    ring
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The Huxley exponent retains slack when both tails are extended to X plus Y.
Source P0088 page 15 and PP1993 page 45 display 6. -/
theorem common_end_window_power (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in Filter.atTop, (X + windowY X ε) ^ (7 / 12 + ε / 4) ≤ windowY X ε := by
  let a : ℝ := 7 / 12 + ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hmargin := (tendsto_rpow_atTop (show 0 < ε / 4 by positivity)).eventually_ge_atTop
    ((2 : ℝ) ^ a)
  filter_upwards [hmargin, Filter.eventually_ge_atTop (1 : ℝ)] with X hm hX
  have hx0 : 0 < X := by linarith
  have hy : windowY X ε ≤ X := by
    calc windowY X ε ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
         _ = X := Real.rpow_one X
  calc (X + windowY X ε) ^ a ≤ (2 * X) ^ a :=
        Real.rpow_le_rpow (add_nonneg hx0.le (Real.rpow_nonneg hx0.le _)) (by linarith) ha.le
    _ = (2 : ℝ) ^ a * X ^ a := Real.mul_rpow (by norm_num) hx0.le
    _ ≤ X ^ (ε / 4) * X ^ a := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx0.le _)
    _ = windowY X ε := by
      rw [← Real.rpow_add hx0, windowY]
      congr 1
      dsimp [a]
      ring

/-- P0088 pages 5 and 15. The nonprincipal von Mangoldt estimate follows from
the existing short Siegel Walfisz input, with both tails ending at X plus Y. -/
theorem psc_leaf_siegel_walfisz_short_of_shortSW
    (hSW : LeanLab.Halupczok2012.Split398aMajor.ShortSW) :
    type_of% @Task556a.psc_leaf_siegel_walfisz_short := by
  intro B ε hB hε hε'
  let A := 5 * B
  obtain ⟨C, T, hC, hpsi⟩ := psi_subinterval_of_shortSW hSW A B (ε / 4)
    (by positivity) hB (by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (common_end_window_power ε hε (by linarith))
  obtain ⟨W, hW, hwindow⟩ := psc_window_facts B ε hB hε hε'
  refine ⟨C, max W (max T R), hC, (by norm_num : (2 : ℝ) ≤ 6).trans
    (hW.trans (le_max_left _ _)), ?_⟩
  intro X hX q hq hqB χ hχ u v hu huv hv
  obtain ⟨hXW, hXTR⟩ := max_le_iff.mp hX
  obtain ⟨hXT, hXR⟩ := max_le_iff.mp hXTR
  obtain ⟨hY, hY4, hL, -, -⟩ := hwindow X hXW
  have hu0 : 0 < u := by linarith
  have hv0 : 0 ≤ v := (hu0.trans_le huv).le
  have hset :
      (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
        Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
    rw [Task556d.primeWindow_eq_Ico]
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    exact ⟨And.right, fun hm => ⟨⟨hu.trans hm.1, hm.2.trans_le hv⟩, hm⟩⟩
  have h := hpsi X _ hXT hY (hR X hXR) q hq hqB χ _ _
    (Nat.one_le_ceil_iff.mpr hu0) (Nat.ceil_mono huv) (hu.trans (Nat.le_ceil u))
    ((Nat.ceil_lt_add_one hv0).le.trans (by linarith))
  rw [hset, ← Real.rpow_mul_intCast (by linarith : 0 ≤ Real.log X),
    show B * ((-5 : ℤ) : ℝ) = -A by norm_num [A]; ring]
  simpa only [if_neg hχ, sub_zero] using h

end LeanLab.KumchevLiu2007.Split1122A12Corr
