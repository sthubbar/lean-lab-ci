import LeanLab.Perelli1996.Character632
import LeanLab.Perelli1996.Decomp582a
import LeanLab.Linnik.ExplicitFormula.Page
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


/-- Page 484 equation 19 for characters at heights bounded
by a fixed power of the modulus. The classical region and Siegel's bound
suffice on this restricted range. -/
theorem zero_free_19_at_polynomial_height (a ε : ℝ)
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      s ≠ 1 → |s.im| ≤ (q : ℝ) ^ a →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 1) ^ (4 / 5 : ℝ)) < s.re →
      χ.LFunction s ≠ 0 := by
  obtain ⟨d, hd, hfree⟩ := zero_free_siegel ε hε
  obtain ⟨b, hb, hζ⟩ := LeanLab.Linnik.ExplicitFormula.page_zeta_box
  let D := min d b
  have hD : 0 < D := lt_min hd hb
  let K := max 1 (Real.log (8 * Z) + (1 + a) / ε)
  let c := min (D / K) (1 / 2)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hc : 0 < c := lt_min (div_pos hD hK) (by norm_num)
  have hcK : c * K ≤ D := (le_div_iff₀ hK).1 (min_le_left _ _)
  refine ⟨c, hc, ?_⟩
  intro q _ χ s hs ht hright hz
  let Q := (q : ℝ) ^ ε
  let T := Real.log (Bt q s.im)
  let W := max Q (Real.log (|s.im| + 1) ^ (4 / 5 : ℝ))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq : (0 : ℝ) < q := by linarith
  have hQ : 0 < Q := Real.rpow_pos_of_pos hq _
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hq1 hε.le
  have hW : 0 < W := hQ.trans_le (le_max_left _ _)
  have hT : 0 < T := by dsimp [T]; linarith [one_le_log_Bt (N := q) s.im]
  have hZ : 0 < Z := zero_lt_one.trans_le one_le_Z
  have hqa := Real.one_le_rpow hq1 ha
  have hBt : Bt q s.im ≤ (8 * Z) * (q : ℝ) ^ (1 + a) := by
    calc
      _ ≤ 2 * (q : ℝ) * (4 * (q : ℝ) ^ a) * Z := by
        unfold Bt
        gcongr
        linarith only [ht, hqa]
      _ = _ := by rw [Real.rpow_add hq, Real.rpow_one]; ring
  have hTQ : T ≤ K * Q := by
    have hlog := Real.log_le_log (zero_lt_one.trans (one_lt_Bt (N := q) s.im)) hBt
    rw [Real.log_mul (by positivity : (8 * Z) ≠ 0) (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hq] at hlog
    have hlogZ : 0 ≤ Real.log (8 * Z) :=
      Real.log_nonneg (by linarith [one_le_Z])
    have hlogq : Real.log (q : ℝ) ≤ Q / ε := Real.log_le_rpow_div hq.le hε
    calc
      _ ≤ Real.log (8 * Z) + (1 + a) * Real.log q := hlog
      _ ≤ Real.log (8 * Z) * Q + (1 + a) * (Q / ε) :=
        add_le_add (le_mul_of_one_le_right hlogZ hQ1)
          (mul_le_mul_of_nonneg_left hlogq (by positivity))
      _ = (Real.log (8 * Z) + (1 + a) / ε) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le
  have hWQ : c / W ≤ c / Q := div_le_div_of_nonneg_left hc.le hQ (le_max_left _ _)
  have h₁ : c / Q ≤ D / T := by
    apply (div_le_div_iff₀ hQ hT).2
    calc
      _ ≤ c * (K * Q) := mul_le_mul_of_nonneg_left hTQ hc.le
      _ = (c * K) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcK hQ.le
  by_cases hχ : χ = 1
  · have hW1 : 1 ≤ W := hQ1.trans (le_max_left _ _)
    have hcW : c / W ≤ 1 / 2 := (div_le_self hc.le hW1).trans (min_le_right _ _)
    change 1 - c / W < s.re at hright
    have hspos : 0 < s.re := by linarith
    have hBtLower : 2 * (|s.im| + 3) ≤ Bt q s.im := by
      unfold Bt
      calc
        _ ≤ 2 * (q : ℝ) * (|s.im| + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) one_le_Z
    have hheight : |s.im| ≤ Bt q s.im := by linarith [abs_nonneg s.im]
    have hTtwo : 2 ≤ Bt q s.im := by linarith [abs_nonneg s.im]
    have hwidth := hWQ.trans (h₁.trans (div_le_div_of_nonneg_right (min_le_right d b) hT.le))
    have hbet : 1 - b / Real.log (Bt q s.im) ≤ s.re := by
      change 1 - b / T ≤ s.re
      linarith
    have hzeta := hζ hTtwo s hbet hheight
    rw [hχ] at hz
    exact hzeta ((Decomp582a.principal_zero_transfer q s hspos hs).1.mp hz)
  · have h₁' := h₁.trans (div_le_div_of_nonneg_right (min_le_left d b) hT.le)
    have h₂ : c / Q ≤ d * (q : ℝ) ^ (-ε) := by
      rw [Real.rpow_neg hq.le, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hQ.le
      exact (min_le_left _ _).trans ((div_le_self hD.le hK1).trans (min_le_left _ _))
    have hwidth := hWQ.trans (le_min h₁' h₂)
    have hx := hfree q χ hχ s hz
    exact (not_lt_of_ge (hx.trans (sub_le_sub_left hwidth 1))) hright

/-- Page 484 equation 19. At fixed modulus a reciprocal logarithm is
eventually smaller than the required reciprocal four-fifths power. -/
theorem classical_height_width_insufficient (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in Filter.atTop, a / L < c / L ^ (4 / 5 : ℝ) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop (a / c)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlarge] with L hL hh
  apply (div_lt_div_iff₀ hL (Real.rpow_pos_of_pos hL _)).2
  calc
    _ < (c * L ^ (1 / 5 : ℝ)) * L ^ (4 / 5 : ℝ) := by
      have hh' := (div_lt_iff₀ hc).1 hh
      exact mul_lt_mul_of_pos_right (by linarith only [hh']) (Real.rpow_pos_of_pos hL _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hL]; norm_num


end LeanLab.Perelli1996.Prachar784
