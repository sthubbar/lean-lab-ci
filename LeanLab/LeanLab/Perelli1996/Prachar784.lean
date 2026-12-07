import LeanLab.Perelli1996.Character632
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel

/-!
Perelli 1996, page 484, equation 19.
Prachar Chapter VIII, page 295, Satz 6.2.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.Prachar784

open Real LeanLab.PNTPort.DirichletZF

/-- Page 484 equation 19 from Prachar Chapter VIII page 295, Satz 6.2.
The logarithms in Prachar's denominator are dominated uniformly by
Perelli's powers. The existing Siegel bound handles the real exception.
CONDITIONAL ON Prachar's stronger height region with its exception. -/
theorem zero_free_19_of_prachar
    (hPrachar : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 → χ.LFunction s = 0 →
      s.re ≤ 1 - a / max (Real.log q)
        (Real.log (|s.im| + 3) ^ (3 / 4 : ℝ) *
          Real.log (Real.log (|s.im| + 3)) ^ (3 / 4 : ℝ)) ∨
        (s.im = 0 ∧ χ ≠ 1))
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 →
      1 - c / max ((q : ℝ) ^ ε') (Real.log (|s.im| + 1) ^ (4 / 5 : ℝ)) < s.re →
      χ.LFunction s ≠ 0 := by
  obtain ⟨a, ha, hPrachar⟩ := hPrachar
  obtain ⟨cs, hcs, hsiegel⟩ := zero_free_siegel ε' hε'
  obtain ⟨X₀, hX₀, hheight⟩ := Decomp88.prachar_height_absorption
  have hLX₀ : 1 ≤ Real.log X₀ := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX₀
  let A := Real.log X₀ ^ (3 / 4 : ℝ) * Real.log (Real.log X₀) ^ (3 / 4 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.log_nonneg hLX₀]
  have hZ : 1 ≤ 6 * Z := by linarith [one_le_Z]
  have hG := Real.log_nonneg hZ
  let K := 1 + 1 / ε' + (3 : ℝ) ^ (4 / 5 : ℝ) + A + Real.log (6 * Z)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [one_div_pos.mpr hε', Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (4 / 5 : ℝ)]
  have hK : 0 < K := zero_lt_one.trans_le hK1
  let c := min (a / K) (cs / K)
  have hc : 0 < c := lt_min (div_pos ha hK) (div_pos hcs hK)
  refine ⟨c, hc, ?_⟩
  intro q _ χ s hs hright hz
  let W := max ((q : ℝ) ^ ε') (Real.log (|s.im| + 1) ^ (4 / 5 : ℝ))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hqW : (q : ℝ) ^ ε' ≤ W := le_max_left _ _
  have hW1 : 1 ≤ W := (Real.one_le_rpow hq1 hε'.le).trans hqW
  have hW : 0 < W := zero_lt_one.trans_le hW1
  have hqlog : Real.log q ≤ (1 / ε') * W := by
    calc Real.log q ≤ (q : ℝ) ^ ε' / ε' := Real.log_le_rpow_div hq0.le hε'
      _ = (1 / ε') * (q : ℝ) ^ ε' := by ring
      _ ≤ (1 / ε') * W := mul_le_mul_of_nonneg_left hqW (by positivity)
  have hwidth {d b : ℝ} (hd : 0 < d) (hden : d ≤ K * W) (hb : c ≤ b / K) :
      c / W ≤ b / d := by
    apply (div_le_div_iff₀ hW hd).mpr
    have h₁ := mul_le_mul_of_nonneg_left hden hc.le
    have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp hb) hW.le
    calc c * d ≤ c * (K * W) := h₁
      _ = c * K * W := by ring
      _ ≤ b * W := h₂
  rcases hPrachar q χ s hs hz with hp | ⟨him, hχ⟩
  · let x := |s.im| + 3
    let U := max 1 (Real.log (|s.im| + 1))
    have hx : 3 ≤ x := by dsimp [x]; linarith [abs_nonneg s.im]
    have hx0 : 0 < x := by linarith
    have hLx : 1 ≤ Real.log x := by
      apply (Real.le_log_iff_exp_le hx0).mpr
      linarith [Real.exp_one_lt_d9]
    have hlog0 : 0 ≤ Real.log (|s.im| + 1) := Real.log_nonneg
      (by linarith [abs_nonneg s.im])
    have hUW : U ^ (4 / 5 : ℝ) ≤ W := by
      dsimp [U]
      rw [Real.rpow_max (by norm_num) hlog0 (by norm_num), Real.one_rpow]
      exact max_le hW1 (le_max_right _ _)
    have hsize : Real.log x ≤ 3 * U := by
      have ht : 0 < |s.im| + 1 := by positivity
      have h := Real.log_le_log hx0 (show x ≤ 3 * (|s.im| + 1) by
        dsimp [x]; linarith [abs_nonneg s.im])
      rw [Real.log_mul (by norm_num) ht.ne'] at h
      have h₁ : 1 ≤ U := le_max_left _ _
      have h₂ : Real.log (|s.im| + 1) ≤ U := le_max_right _ _
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hheight' : Real.log x ^ (3 / 4 : ℝ) * Real.log (Real.log x) ^ (3 / 4 : ℝ) ≤
        (A + (3 : ℝ) ^ (4 / 5 : ℝ)) * W := by
      by_cases hxX : x ≤ X₀
      · have hlog := Real.log_le_log hx0 hxX
        have hloglog := Real.log_le_log (by linarith : 0 < Real.log x) hlog
        have hprod : Real.log x ^ (3 / 4 : ℝ) * Real.log (Real.log x) ^ (3 / 4 : ℝ) ≤ A := by
          dsimp [A]
          have hxlog : 0 ≤ Real.log x := by linarith
          have hxloglog := Real.log_nonneg hLx
          gcongr
        refine hprod.trans ((le_mul_of_one_le_right hA hW1).trans ?_)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hW.le
      · refine (hheight x (le_of_not_ge hxX)).trans ?_
        calc Real.log x ^ (4 / 5 : ℝ) ≤ (3 * U) ^ (4 / 5 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hsize (by norm_num)
          _ = (3 : ℝ) ^ (4 / 5 : ℝ) * U ^ (4 / 5 : ℝ) :=
              Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_left _ _))
          _ ≤ (A + (3 : ℝ) ^ (4 / 5 : ℝ)) * W :=
              mul_le_mul (le_add_of_nonneg_left hA) hUW (by positivity) (by positivity)
    let V := max (Real.log q)
      (Real.log x ^ (3 / 4 : ℝ) * Real.log (Real.log x) ^ (3 / 4 : ℝ))
    have hV : 0 < V := by
      have hLx' : 1 < Real.log x := by
        apply (Real.lt_log_iff_exp_lt hx0).mpr
        linarith [Real.exp_one_lt_d9]
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos hLx') _)
    have hVK : V ≤ K * W := by
      apply max_le
      · exact hqlog.trans (mul_le_mul_of_nonneg_right (by
          dsimp [K]; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (4 / 5 : ℝ)]) hW.le)
      · exact hheight'.trans (mul_le_mul_of_nonneg_right (by
          dsimp [K]; linarith [one_div_pos.mpr hε']) hW.le)
    have hh := hwidth hV hVK (show c ≤ a / K from min_le_left _ _)
    change 1 - c / W < s.re at hright
    change s.re ≤ 1 - a / V at hp
    linarith
  · have hs0 := hsiegel q χ hχ s hz
    have hlogBt : Real.log (Bt q s.im) ≤ K * W := by
      rw [him, show Bt q 0 = (6 * Z) * (q : ℝ) by simp [Bt]; ring,
        Real.log_mul (by positivity) hq0.ne']
      calc Real.log (6 * Z) + Real.log q ≤ Real.log (6 * Z) * W + (1 / ε') * W :=
            add_le_add (le_mul_of_one_le_right hG hW1) hqlog
        _ ≤ K * W := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ hW.le
          dsimp [K]
          linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (4 / 5 : ℝ)]
    have hBpos : 0 < Real.log (Bt q s.im) := zero_lt_one.trans_le (one_le_log_Bt _)
    have h₁ := hwidth hBpos hlogBt (show c ≤ cs / K from min_le_right _ _)
    have h₂ : c / W ≤ cs * (q : ℝ) ^ (-ε') := by
      rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv]
      apply hwidth (Real.rpow_pos_of_pos hq0 _)
      · exact hqW.trans (le_mul_of_one_le_left hW.le hK1)
      · exact min_le_right _ _
    change 1 - c / W < s.re at hright
    linarith [le_min h₁ h₂]

example (c : ℝ) (hc : 0 < c) :
    1 - c / max ((1 : ℝ) ^ (1 : ℝ)) (Real.log (|(2 : ℂ).im| + 1) ^ (4 / 5 : ℝ)) <
      (2 : ℂ).re ∧ (1 : DirichletCharacter ℂ 1).LFunction (2 : ℂ) ≠ 0 := by
  constructor
  · have hpow : (0 : ℝ) ^ (4 / 5 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [hpow]
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr (by norm_num)) (by norm_num)


/-- Prachar Chapter VIII page 296 equation 6.11.
The final real inequality contradicts a sufficiently small zero gap
uniformly in the positive scale R. -/
theorem prachar_611_positive (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧ a ≤ 1 / 2 ∧
      ∀ b R : ℝ, 0 ≤ b → b ≤ a / 8 → 0 < R →
        0 < -C * R * Real.log (1 / a) + 4 / ((a + b) / R) - 3 * (1 + 1 / 12) / (a / R) := by
  have hK : 0 < 8 * (C + 1) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (one_div_pos.mpr hK))
  let x := max X (max 2 (1 / δ))
  have hx2 : 2 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx : 0 < x := by linarith
  let a := 1 / x
  have ha : 0 < a := one_div_pos.mpr hx
  have hax : a * x = 1 := by dsimp only [a]; field_simp
  have haδ : a ≤ δ := by
    apply (div_le_iff₀ hx).2
    rw [mul_comm]
    apply (div_le_iff₀ hδ).1
    exact (le_max_right _ _).trans (le_max_right _ _)
  have ha2 : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2
  refine ⟨a, ha, haδ, ha2, ?_⟩
  intro b R hb hab hR
  have hlog : C * Real.log x ≤ x / 8 := by
    have hh := hX x (le_max_left _ _)
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.le,
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ x))] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hC
    have hratio : C / (8 * (C + 1)) ≤ 1 / 8 := by
      apply (div_le_iff₀ hK).2
      linarith
    calc C * Real.log x ≤ (C / (8 * (C + 1))) * x := by
          simpa only [one_div, one_mul, div_eq_mul_inv, mul_assoc] using hh'
      _ ≤ (1 / 8) * x := mul_le_mul_of_nonneg_right hratio hx.le
      _ = _ := by ring
  have hpos : 0 < a + b := by linarith
  have hterm : (32 / 9) * x ≤ 4 / (a + b) := by
    apply (le_div_iff₀ hpos).2
    have h := mul_le_mul_of_nonneg_right hab hx.le
    nlinarith only [h, hax]
  have hinv : 1 / a = x := by dsimp only [a]; field_simp
  have hlast : (3 * (1 + 1 / 12) : ℝ) / a = (13 / 4) * x := by
    rw [div_eq_mul_inv, ← one_div, hinv]
    norm_num
  have heq : -C * R * Real.log (1 / a) + 4 / ((a + b) / R) - 3 * (1 + 1 / 12) / (a / R) =
      R * (4 / (a + b) - (13 / 4) * x - C * Real.log x) := by
    rw [hinv, div_div_eq_mul_div, div_div_eq_mul_div]
    calc _ = R * (4 / (a + b) - (3 * (1 + 1 / 12)) / a - C * Real.log x) := by ring
      _ = _ := by rw [hlast]
  rw [heq]
  apply mul_pos hR
  linarith

example := prachar_611_positive 1 (1 / 4) (by norm_num) (by norm_num)

end LeanLab.Perelli1996.Prachar784
