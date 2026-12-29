import LeanLab.LPZ2007.GrahamCoprimeError

/-!
The sharp Möbius estimates in Graham 1978, page 85.
AI wrote this Lean code. Goldbach is open.
-/

open Finset Filter
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- A finite difference of logarithmic sums recovers a sharp sum.
The short interval contributes at most its length plus one divided by
the lower cutoff. This transfers Graham 1978 display 8 to display 7. -/
theorem graham_sharp_sum_of_log_cutoff_diff {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ (n : ℝ)⁻¹)
    {X Y M A B : ℝ} (hX : 1 ≤ X) (hXY : X < Y)
    (hA : |(∑ n ∈ Icc 1 ⌊X⌋₊, a n * Real.log (X / n)) - M| ≤ A)
    (hB : |(∑ n ∈ Icc 1 ⌊Y⌋₊, a n * Real.log (Y / n)) - M| ≤ B) :
    |∑ n ∈ Icc 1 ⌊X⌋₊, a n| ≤ (A + B) / Real.log (Y / X) + (Y - X + 1) / X := by
  have hXP : 0 < X := by linarith
  have hYP : 0 < Y := hXP.trans hXY
  let L := Real.log (Y / X)
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hXP).mpr (by simpa using hXY))
  let S := Icc 1 ⌊X⌋₊
  let T := Ioc ⌊X⌋₊ ⌊Y⌋₊
  have hfloor : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hXY.le
  have hfloor1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hj (n : ℕ) (hn : n ∈ T) : X < n ∧ (n : ℝ) ≤ Y := by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    exact ⟨(Nat.lt_succ_floor X).trans_le (by exact_mod_cast h1), (Nat.le_floor_iff hYP.le).mp h2⟩
  have hpartition : S ∪ T = Icc 1 ⌊Y⌋₊ := by
    ext n
    simp only [S, T, mem_union, mem_Icc, mem_Ioc]
    omega
  have hdisjoint : Disjoint S T := by
    rw [disjoint_left]
    intro n hn hm
    exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hm).1
  let R := ∑ n ∈ T, a n * Real.log (Y / n)
  have hid :
      (∑ n ∈ Icc 1 ⌊Y⌋₊, a n * Real.log (Y / n)) -
          (∑ n ∈ Icc 1 ⌊X⌋₊, a n * Real.log (X / n)) =
        L * (∑ n ∈ S, a n) + R := by
    rw [← hpartition, sum_union hdisjoint, add_sub_right_comm, ← sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hnP : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    dsimp [L]
    rw [Real.log_div hYP.ne' hnP.ne', Real.log_div hXP.ne' hnP.ne', Real.log_div hYP.ne' hXP.ne']
    ring
  have hR : |R| ≤ L * ((Y - X + 1) / X) := by
    have hcard : (T.card : ℝ) ≤ Y - X + 1 := by
      have hfy := Nat.floor_le hYP.le
      have hfx := Nat.lt_succ_floor X
      rw [Nat.cast_succ] at hfx
      dsimp [T]
      rw [Nat.card_Ioc, Nat.cast_sub hfloor]
      linarith
    calc
      _ ≤ ∑ n ∈ T, |a n * Real.log (Y / n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ T, X⁻¹ * L := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hnX, hnY⟩ := hj n hn
        have hnP : (0 : ℝ) < n := hXP.trans hnX
        have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_ne_zero (by exact_mod_cast hnP.ne')).ne'
        have hl : 0 ≤ Real.log (Y / n) := Real.log_nonneg ((le_div_iff₀ hnP).mpr (by simpa using hnY))
        have hlog : Real.log (Y / n) ≤ L :=
          Real.log_le_log (div_pos hYP hnP) (div_le_div_of_nonneg_left hYP.le hXP hnX.le)
        rw [abs_mul, abs_of_nonneg hl]
        exact mul_le_mul ((ha n hn₁).trans (inv_anti₀ hXP hnX.le)) hlog hl (by positivity)
      _ = (T.card : ℝ) * (X⁻¹ * L) := by simp [nsmul_eq_mul]
      _ ≤ (Y - X + 1) * (X⁻¹ * L) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hab :
      |(∑ n ∈ Icc 1 ⌊Y⌋₊, a n * Real.log (Y / n)) -
          (∑ n ∈ Icc 1 ⌊X⌋₊, a n * Real.log (X / n))| ≤ A + B :=
    (abs_sub_le _ M _).trans (by
      rw [abs_sub_comm M]
      exact add_le_add hB hA |>.trans_eq (add_comm _ _))
  rw [hid] at hab
  have htotal : L * |∑ n ∈ S, a n| ≤ A + B + L * ((Y - X + 1) / X) := by
    rw [← abs_of_pos hL, ← abs_mul]
    have hh := abs_sub_le (L * (∑ n ∈ S, a n)) (L * (∑ n ∈ S, a n) + R) 0
    simp only [sub_zero, sub_add_cancel_left, abs_neg] at hh
    rw [abs_of_pos hL]
    linarith only [hh, hab, hR]
  change |∑ n ∈ S, a n| ≤ (A + B) / L + (Y - X + 1) / X
  have hmul : |∑ n ∈ S, a n| * L ≤ ((A + B) / L + (Y - X + 1) / X) * L := by
    calc
      _ ≤ A + B + L * ((Y - X + 1) / X) := by simpa [mul_comm] using htotal
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right hmul hL

/-- Graham 1978, page 85, display 7 for every natural error exponent.
The proof uses the logarithmic estimate at two nearby cutoffs. -/
theorem graham_moebius_reciprocal_power_bound (k : ℕ) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |∑ n ∈ Icc 1 ⌊X⌋₊, (μ n : ℝ) / n| ≤ C / Real.log (2 * X) ^ k := by
  obtain ⟨C, hC, hbase⟩ := graham_moebius_log_error_all (2 * k)
  have hlittle := (isLittleO_log_rpow_rpow_atTop (s := 1) k (by norm_num)).def
    (show (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ by positivity)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hlittle
  let X₀ := max 2 Z
  refine ⟨4 * C + 2, X₀, by positivity, le_max_left _ _, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_left 2 Z).trans hX
  have hXP : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log (2 * X) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hlogP : 0 < Real.log (2 * X) := zero_lt_one.trans_le hlog1
  let T := Real.log (2 * X) ^ k
  have hT1 : 1 ≤ T := one_le_pow₀ hlog1
  have hT : 0 < T := zero_lt_one.trans_le hT1
  let δ := T⁻¹
  have hδ : 0 < δ := inv_pos.mpr hT
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hT1
  let Y := X * (1 + δ)
  have hXY : X < Y := by dsimp [Y]; nlinarith [mul_pos hXP hδ]
  have hYP : 0 < Y := hXP.trans hXY
  have hL : δ / 2 ≤ Real.log (Y / X) := by
    have heq : Y / X = 1 + δ := by dsimp [Y]; field_simp
    rw [heq]
    refine (show δ / 2 ≤ 1 - (1 + δ)⁻¹ from ?_).trans
      (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  have hLpos : 0 < Real.log (Y / X) := (by positivity : 0 < δ / 2).trans_le hL
  have hlogY : Real.log (2 * X) ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
  have hXerror := hbase X (show 1 ≤ X by linarith)
  have hYerror := (hbase Y (show 1 ≤ Y by linarith)).trans
    (show C / Real.log (2 * Y) ^ (2 * k) ≤ C / Real.log (2 * X) ^ (2 * k) from by
      gcongr)
  rw [mul_comm 2 k, pow_mul] at hXerror hYerror
  have ha (n : ℕ) (_hn : 1 ≤ n) : |(μ n : ℝ) / n| ≤ (n : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg n))]
    apply mul_le_of_le_one_left (by positivity)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hdiff := graham_sharp_sum_of_log_cutoff_diff ha (show 1 ≤ X by linarith) hXY hXerror hYerror
  have hTx : T ≤ X := by
    have hh := hZ X ((le_max_right 2 Z).trans hX)
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hlog2 : Real.log (2 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXP.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2]
    change ‖Real.log X ^ (k : ℝ)‖ ≤ ((2 : ℝ) ^ k)⁻¹ * ‖X ^ (1 : ℝ)‖ at hh
    rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hXP.le,
      Real.norm_of_nonneg (pow_nonneg hlogX.le _)] at hh
    calc
      T ≤ (2 * Real.log X) ^ k := pow_le_pow_left₀ hlogP.le hlog2 _
      _ = (2 : ℝ) ^ k * Real.log X ^ k := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * X) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = X := by field_simp
  have hinv : X⁻¹ ≤ δ := inv_anti₀ hT hTx
  have hfirst : (C / T ^ 2 + C / T ^ 2) / Real.log (Y / X) ≤ (4 * C) / T := by
    calc
      _ ≤ (C / T ^ 2 + C / T ^ 2) / (δ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL
      _ = _ := by dsimp [δ]; field_simp; ring
  have hsecond : (Y - X + 1) / X ≤ 2 / T := by
    calc
      _ = δ + X⁻¹ := by dsimp [Y]; field_simp; ring
      _ ≤ 2 / T := by rw [div_eq_mul_inv]; change δ + X⁻¹ ≤ 2 * δ; linarith
  exact hdiff.trans ((add_le_add hfirst hsecond).trans_eq (by rw [add_div]))

/-- Graham 1978, page 85, display 8 for every natural error exponent.
The main term is minus one for the numerator logarithm. -/
theorem graham_moebius_numerator_log_power_error (k : ℕ) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |(∑ n ∈ Icc 1 ⌊X⌋₊, (μ n : ℝ) * Real.log n / n) + 1| ≤
        C / Real.log (2 * X) ^ k := by
  obtain ⟨A, X₀, hA, hX₀, hsharp⟩ := graham_moebius_reciprocal_power_bound (k + 1)
  obtain ⟨B, hB, hlogsum⟩ := graham_moebius_log_error_all k
  refine ⟨A + B, X₀, add_pos hA hB, hX₀, ?_⟩
  intro X hX
  have hX2 := hX₀.trans hX
  have hXP : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hL : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hmono : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hXP (by linarith)
  let S := Icc 1 ⌊X⌋₊
  let U := ∑ n ∈ S, (μ n : ℝ) / n
  let V := ∑ n ∈ S, (μ n : ℝ) / n * Real.log (X / n)
  have hid : (∑ n ∈ S, (μ n : ℝ) * Real.log n / n) + 1 = Real.log X * U - (V - 1) := by
    dsimp only [U, V]
    rw [show Real.log X * (∑ n ∈ S, (μ n : ℝ) / n) -
        ((∑ n ∈ S, (μ n : ℝ) / n * Real.log (X / n)) - 1) =
      (Real.log X * (∑ n ∈ S, (μ n : ℝ) / n) -
        (∑ n ∈ S, (μ n : ℝ) / n * Real.log (X / n))) + 1 by ring,
      mul_sum, ← sum_sub_distrib]
    refine congrArg (· + (1 : ℝ)) (sum_congr rfl fun n hn => ?_)
    have hnP : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    rw [Real.log_div hXP.ne' hnP.ne']
    ring
  change |(∑ n ∈ S, (μ n : ℝ) * Real.log n / n) + 1| ≤ _
  rw [hid]
  calc
    _ ≤ |Real.log X * U| + |V - 1| := abs_sub _ _
    _ ≤ A / Real.log (2 * X) ^ k + B / Real.log (2 * X) ^ k := by
      apply add_le_add _ (hlogsum X (by linarith))
      rw [abs_mul, abs_of_nonneg hlogX]
      calc
        _ ≤ Real.log (2 * X) * (A / Real.log (2 * X) ^ (k + 1)) :=
          mul_le_mul hmono (hsharp X hX) (abs_nonneg _) hL.le
        _ = _ := by rw [pow_succ]; field_simp
    _ = _ := by rw [add_div]

end LeanLab.LPZ2007.SplitDensity837
