import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
Huxley 1972. The exponent comparisons and the order of the first three breaks.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Real

/-- Huxley 1972 page 169, display 5.8 with the scale of display 6.6.
Below the cutoff in display 6.10, the three terms fit the envelope of display 1.10. -/
theorem huxley_display58_envelope901 {α T : ℝ}
    (hα : 5 / 6 ≤ α) (hα' : α ≤ 1) (hT : exp 1 ≤ T)
    (hgap : 32400 * log (log T) ≤ (1 - α) * log T) :
    (T ^ (3 / (12 * α - 4))) ^ (4 * (1 - α)) * log T ^ 22
      + T ^ (3 * (1 - α) / (3 * α - 1)) * log T ^ 44
      + T ^ (4 * (1 - α) / (5 * α - 2)) * log T ^ 75
      ≤ 3 * (T ^ (2 * (1 - α)) * log T ^ 44) := by
  have hT0 : 0 < T := (exp_pos _).trans_le hT
  have hL : 1 ≤ log T := (le_log_iff_exp_le hT0).2 hT
  have hL0 : 0 < log T := zero_lt_one.trans_le hL
  have hT1 : 1 ≤ T := by
    calc
      1 = exp 0 := exp_zero.symm
      _ ≤ exp 1 := exp_le_exp.mpr zero_le_one
      _ ≤ T := hT
  have hβ : 0 ≤ 1 - α := sub_nonneg.mpr hα'
  have h3 : 0 < 3 * α - 1 := by linarith
  have h5 : 0 < 5 * α - 2 := by linarith
  have he : 3 * (1 - α) / (3 * α - 1) ≤ 2 * (1 - α) := by
    apply (div_le_iff₀ h3).2
    nlinarith [mul_nonneg hβ (show 0 ≤ 6 * α - 5 by linarith)]
  have he' : 3 / (12 * α - 4) * (4 * (1 - α)) =
      3 * (1 - α) / (3 * α - 1) := by
    have h12 : 0 < 12 * α - 4 := by linarith
    field_simp
    ring
  have h22 : log T ^ 22 ≤ log T ^ 44 := pow_le_pow_right₀ hL (by norm_num)
  have ht1 :
      (T ^ (3 / (12 * α - 4))) ^ (4 * (1 - α)) * log T ^ 22
        ≤ T ^ (2 * (1 - α)) * log T ^ 44 := by
    rw [← rpow_mul hT0.le, he']
    exact mul_le_mul (rpow_le_rpow_of_exponent_le hT1 he) h22 (by positivity) (by positivity)
  have ht2 : T ^ (3 * (1 - α) / (3 * α - 1)) * log T ^ 44
      ≤ T ^ (2 * (1 - α)) * log T ^ 44 :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hT1 he) (by positivity)
  have hmargin : 4 * (1 - α) / (5 * α - 2) ≤ (24 / 13) * (1 - α) := by
    apply (div_le_iff₀ h5).2
    nlinarith [mul_nonneg hβ (show 0 ≤ 30 * α - 25 by linarith)]
  have hlL : 0 ≤ log (log T) := log_nonneg hL
  have hmargin' := mul_le_mul_of_nonneg_right hmargin hL0.le
  have ht3 : T ^ (4 * (1 - α) / (5 * α - 2)) * log T ^ 75
      ≤ T ^ (2 * (1 - α)) * log T ^ 44 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hT0, log_rpow hT0, log_pow, log_pow]
    norm_num
    linarith
  linarith

#print axioms huxley_display58_envelope901

/-- Huxley 1972 page 169, display 6.7. An arbitrary positive power
of the height absorbs the logarithm in Haneke's bound. -/
theorem huxley_haneke_log_absorption_of_gap901 (t δ : ℝ) (ht : exp 1 ≤ t) (hδ : 0 < δ) :
    t ^ (6 / 37 : ℝ) * log (t + exp 1) ≤ (2 / δ) * t ^ (6 / 37 + δ) := by
  have ht0 : 0 < t := (exp_pos _).trans_le ht
  have hlog : log (t + exp 1) ≤ 2 * log t := by
    calc
      _ ≤ log (2 * t) := log_le_log (by positivity) (by linarith)
      _ = log 2 + log t := log_mul (by norm_num) ht0.ne'
      _ ≤ _ := by
        have htlog := (le_log_iff_exp_le ht0).2 ht
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfinal : log (t + exp 1) ≤ (2 / δ) * t ^ δ := by
    have h := log_le_rpow_div ht0.le hδ
    have he : (2 / δ) * t ^ δ = 2 * (t ^ δ / δ) := by ring
    rw [he]
    linarith
  calc
    _ ≤ t ^ (6 / 37 : ℝ) * ((2 / δ) * t ^ δ) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by rw [mul_left_comm, ← rpow_add ht0]

#print axioms huxley_haneke_log_absorption_of_gap901

/-- Huxley 1972 page 169, display 6.7. The gap between the two powers of
the height absorbs the logarithm in Haneke's bound. -/
theorem huxley_haneke_log_absorption901 (t : ℝ) (ht : exp 1 ≤ t) :
    t ^ (6 / 37 : ℝ) * log (t + exp 1) ≤ 5920 * t ^ (13 / 80 : ℝ) := by
  simpa only [show (2 : ℝ) / (1 / 2960) = 5920 by norm_num,
    show (6 / 37 + 1 / 2960 : ℝ) = 13 / 80 by norm_num] using
      huxley_haneke_log_absorption_of_gap901 t (1 / 2960) ht (by norm_num)

#print axioms huxley_haneke_log_absorption901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Real

/-- Huxley 1972 pages 168 and 169, displays 5.1, 5.2 and 6.6.
At $\alpha=5/6$, the scale $Y$ is between $Y_2$ and $Y_1$. The printed
interval $Y_2<m\le Y_3$ is empty for the stated large logarithms. -/
theorem huxley_printed_break_order901 (L : ℝ) (hL : 10 ^ 9 ≤ L) :
    let H (a : ℕ) := (3 * (a : ℝ) * L) ^ (4 * a ^ 2) * (6 * L) ^ (2 * a) * L
    ∀ Y : ℕ → ℝ,
      (∀ a : ℕ, 1 ≤ a → a ≤ 3 → 0 < Y a ∧
        (Y a) ^ ((4 * (a : ℝ) - 2) * (5 / 6) - (2 * a - 2)) =
          exp L * H a ^ 3 / (H (a + 1) * L)) →
      Y 3 < Y 2 ∧ Y 2 < (exp L) ^ (1 / 2 : ℝ) ∧ (exp L) ^ (1 / 2 : ℝ) < Y 1 := by
  intro H Y hY
  have hL0 : 0 < L := by norm_num at hL; linarith
  have hsqrt : 0 ≤ sqrt (12 * L) := sqrt_nonneg _
  have hsq : sqrt (12 * L) ^ 2 = 12 * L := sq_sqrt (by positivity)
  have hprod : 0 ≤ L * (L - 48000000) := by
    exact mul_nonneg hL0.le (by norm_num at hL; linarith)
  have hroot : 2 * sqrt (12 * L) ≤ L / 1000 := by
    nlinarith [sq_nonneg (2000 * sqrt (12 * L) - L),
      mul_nonneg (show 0 ≤ 2000 * sqrt (12 * L) + L by positivity)
        (show 0 ≤ 2000 * sqrt (12 * L) by positivity)]
  have hlog12 : log (12 * L) ≤ L / 1000 := by
    have h := log_le_rpow_div (show 0 ≤ 12 * L by positivity) (show 0 < (1 / 2 : ℝ) by norm_num)
    rw [← sqrt_eq_rpow] at h
    linarith
  have hH (a : ℕ) (ha : 1 ≤ a) : 0 < H a := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    dsimp [H]
    positivity
  have hlogH (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) :
      0 ≤ log (H a) ∧ log (H a) ≤ 73 * (L / 1000) := by
    have hal : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hau : (a : ℝ) ≤ 4 := by exact_mod_cast ha'
    have hL1 : 1 ≤ L := by norm_num at hL; linarith
    have hlo1 : 1 ≤ 3 * (a : ℝ) * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hal) hL0.le]
    have hlo2 : 1 ≤ 6 * L := by linarith
    have h1 : 0 < 3 * (a : ℝ) * L := zero_lt_one.trans_le hlo1
    have h2 : 0 < 6 * L := zero_lt_one.trans_le hlo2
    have hlog1 := (log_le_log h1 (by nlinarith [mul_nonneg (sub_nonneg.mpr hau) hL0.le] :
      3 * (a : ℝ) * L ≤ 12 * L)).trans hlog12
    have hlog2 := (log_le_log h2 (by linarith : 6 * L ≤ 12 * L)).trans hlog12
    have hlogL := (log_le_log hL0 (by linarith : L ≤ 12 * L)).trans hlog12
    dsimp [H]
    rw [log_mul (by positivity) hL0.ne', log_mul (by positivity) (by positivity), log_pow, log_pow]
    constructor
    · positivity [log_nonneg hlo1, log_nonneg hlo2, log_nonneg hL1]
    · have ha4 : (4 * a ^ 2 : ℕ) ≤ 64 := by
        calc 4 * a ^ 2 ≤ 4 * 4 ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' _)
          _ = 64 := by decide
      have ha8 : (2 * a : ℕ) ≤ 8 := by omega
      have ha4' : (((4 * a ^ 2 : ℕ) : ℝ)) ≤ 64 := by exact_mod_cast ha4
      have ha8' : (((2 * a : ℕ) : ℝ)) ≤ 8 := by exact_mod_cast ha8
      calc
        _ ≤ 64 * (L / 1000) + 8 * (L / 1000) + L / 1000 := by
          exact add_le_add (add_le_add (mul_le_mul ha4' hlog1 (log_nonneg hlo1) (by norm_num))
            (mul_le_mul ha8' hlog2 (log_nonneg hlo2) (by norm_num))) hlogL
        _ = _ := by ring
  have hylog (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 3) :
      ((4 * (a : ℝ) - 2) * (5 / 6) - (2 * a - 2)) * log (Y a) =
        L + 3 * log (H a) - (log (H (a + 1)) + log L) := by
    obtain ⟨hy, he⟩ := hY a ha ha'
    have h := congrArg log he
    rw [log_rpow hy, log_div (by positivity [hH a ha]) (by positivity [hH (a + 1) (by omega)]),
      log_mul (by positivity) (pow_ne_zero _ (hH a ha).ne'), log_exp, log_pow,
      log_mul (hH (a + 1) (by omega)).ne' hL0.ne'] at h
    simpa using h
  have hLL0 : 0 ≤ log L := log_nonneg (by norm_num at hL; linarith)
  have hLL := (log_le_log hL0 (by linarith : L ≤ 12 * L)).trans hlog12
  have h1 := hylog 1 (by decide) (by decide)
  have h2 := hylog 2 (by decide) (by decide)
  have h3 := hylog 3 (by decide) (by decide)
  norm_num at h1 h2 h3
  have hH1 := hlogH 1 (by decide) (by decide)
  have hH2 := hlogH 2 (by decide) (by decide)
  have hH3 := hlogH 3 (by decide) (by decide)
  have hH4 := hlogH 4 (by decide) (by decide)
  have hmid : log ((exp L) ^ (1 / 2 : ℝ)) = L / 2 := by
    rw [log_rpow (exp_pos _), log_exp]
    ring
  have hY1 := (hY 1 (by decide) (by decide)).1
  have hY2 := (hY 2 (by decide) (by decide)).1
  have hY3 := (hY 3 (by decide) (by decide)).1
  have hm0 : 0 < (exp L) ^ (1 / 2 : ℝ) := by positivity
  refine ⟨(log_lt_log_iff hY3 hY2).mp ?_,
    (log_lt_log_iff hY2 hm0).mp ?_, (log_lt_log_iff hm0 hY1).mp ?_⟩
  · linarith [hH3.2, hH4.1, hH2.1]
  · linarith [hH2.2, hH3.1]
  · linarith [hH2.2, hH1.1]

#print axioms huxley_printed_break_order901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Filter Asymptotics

/-- Huxley 1972 pages 164 and 165. At $\alpha=5/6$, the envelope in display 1.7
cannot supply the envelope of display 1.10 with a height independent constant. -/
theorem huxley_display17_comparison_fails901 (C : ℝ) (hC : 0 ≤ C) :
    ∃ T : ℝ, 2 ≤ T ∧
      C * T ^ (1 / 3 : ℝ) * Real.log T ^ 44 <
        T ^ (7 / 19 : ℝ) * Real.log T ^ 9 := by
  have hC1 : 0 < C + 1 := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (35 : ℝ)
      (show 0 < (2 / 57 : ℝ) by norm_num)).bound
      (c := (C + 1)⁻¹) (inv_pos.mpr hC1)
  obtain ⟨T, hT, hsmall⟩ :=
    ((eventually_ge_atTop (max (2 : ℝ) (Real.exp 1))).and hsmall).exists
  have hT2 := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at hsmall
  have hbound := (le_div_iff₀ hC1).mp hsmall
  have hlt : C * Real.log T ^ 35 < T ^ (2 / 57 : ℝ) := by
    linarith [show 0 < Real.log T ^ 35 by positivity]
  refine ⟨T, hT2, ?_⟩
  calc
    C * T ^ (1 / 3 : ℝ) * Real.log T ^ 44 =
        (C * Real.log T ^ 35) * (T ^ (1 / 3 : ℝ) * Real.log T ^ 9) := by ring
    _ < T ^ (2 / 57 : ℝ) * (T ^ (1 / 3 : ℝ) * Real.log T ^ 9) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    _ = T ^ (7 / 19 : ℝ) * Real.log T ^ 9 := by
      rw [← mul_assoc, ← Real.rpow_add hT0]
      norm_num

#print axioms huxley_display17_comparison_fails901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Real

/-- Huxley 1972 page 169, displays 6.6, 6.8 and 6.9. The prescribed scales
satisfy the type two balance and the strict lower bound for the cutoff. -/
theorem huxley_display69_901 (α T : ℝ) (hα : 5 / 6 ≤ α) (hT : 1 < T) :
    let Y := T ^ (3 / (12 * α - 4))
    let X := T ^ (-(13 / 40 : ℝ)) * Y ^ (2 * α - 1)
    X ^ (-(1 / 2 : ℝ)) * Y ^ (α - 1 / 2) = T ^ (13 / 80 : ℝ) ∧
      X = T ^ ((21 * α - 17) / (120 * α - 40)) ∧ Y ^ (1 / 300 : ℝ) < X := by
  intro Y X
  have hT₀ : 0 < T := by linarith
  have hd : 0 < 12 * α - 4 := by linarith
  have hd₁ : 0 < 120 * α - 40 := by linarith
  have hy : 0 < Y := by dsimp [Y]; positivity
  have hx : 0 < X := by dsimp [X]; positivity
  have hexp : -(13 / 40) + (3 / (12 * α - 4)) * (2 * α - 1) =
      (21 * α - 17) / (120 * α - 40) := by
    rw [show 120 * α - 40 = 10 * (12 * α - 4) by ring]
    field_simp [hd.ne']
    ring
  have he : X = T ^ ((21 * α - 17) / (120 * α - 40)) := by
    dsimp only [X, Y]
    rw [← Real.rpow_mul hT₀.le, ← Real.rpow_add hT₀, hexp]
  refine ⟨?_, he, ?_⟩
  · dsimp only [X]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ T ^ (-(13 / 40 : ℝ)))
      (by positivity : 0 ≤ Y ^ (2 * α - 1)),
      ← Real.rpow_mul hT₀.le, ← Real.rpow_mul hy.le]
    rw [mul_assoc, ← Real.rpow_add hy,
      show (2 * α - 1) * (-(1 / 2 : ℝ)) + (α - 1 / 2) = 0 by ring,
      Real.rpow_zero, mul_one]
    norm_num
  · rw [he]
    dsimp only [Y]
    rw [← Real.rpow_mul hT₀.le]
    apply Real.rpow_lt_rpow_of_exponent_lt hT
    have hn : 0 < 21 * α - 17 := by linarith
    have hden : 120 * α - 40 = 10 * (12 * α - 4) := by ring
    rw [hden, div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hd (by positivity : 0 < 10 * (12 * α - 4))).2
    nlinarith [mul_pos hd (show 0 < 21 * α - 171 / 10 by linarith)]

#print axioms huxley_display69_901

end LeanLab.LPZ2007
