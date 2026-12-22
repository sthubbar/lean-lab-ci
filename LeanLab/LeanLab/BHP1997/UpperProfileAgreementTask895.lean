/-
P0069 pages 51 and 53. Quantitative comparison of local density profiles.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129UpslackDensitySplit

namespace LeanLab.BHP1997.DecompC165d
open Filter DecompC165b

/-- Page 51 display 5.17. Two Lipschitz profiles with logarithmically
small prefix errors for the same coefficient agree to every logarithmic
saving on the right interval. -/
theorem short_profiles_agree_logarithmically {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) {b D D' : ℝ → ℕ → ℝ} {K K' : ℝ}
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (b x m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-B))
    (hPre' : ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (b x m - D' x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-B)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |D x m - D' x m| ≤ C * Real.log x ^ (-A) := by
  intro A hA
  let B := 2 * A + 1
  obtain ⟨C₁, h₁⟩ := hPre B (by dsimp [B]; positivity)
  obtain ⟨C₂, h₂⟩ := hPre' B (by dsimp [B]; positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (by linarith : 0 < 11 / 20 + ε)).bound
      (show (0 : ℝ) < 1 / 8 by norm_num))
  let C := |C₁| + |C₂|
  let H := |K| + |K'|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨16 * C + H / 4, max (max C₁ C₂) (max R (Real.exp 1)), fun x hx m hm => ?_⟩
  have hxC : max C₁ C₂ ≤ x := (le_max_left _ _).trans hx
  have hxR : max R (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le ((le_max_right _ _).trans hxR)
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let W := L ^ A
  have hY : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hL₁ : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hxR)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hW : 0 < W := Real.rpow_pos_of_pos hL _
  have hW₁ : 1 ≤ W := Real.one_le_rpow hL₁ hA.le
  have hWY := hR x ((le_max_left _ _).trans hxR)
  change ‖W‖ ≤ (1 / 8 : ℝ) * ‖Y‖ at hWY
  rw [Real.norm_of_nonneg hW.le, Real.norm_of_nonneg hY.le] at hWY
  have hlogY : Real.log Y = (11 / 20 + ε) * L := Real.log_rpow hxpos _
  have hLy : 0 < Real.log Y := by rw [hlogY]; positivity
  have hLyL : Real.log Y ≤ L := by
    rw [hlogY]
    exact mul_le_of_le_one_left hL.le (by linarith)
  have hpow : L ^ (-B) = 1 / (W ^ 2 * L) := by
    dsimp only [B, W]
    rw [Real.rpow_neg hL.le, Real.rpow_add hL, Real.rpow_one,
      mul_comm (2 : ℝ) A, Real.rpow_mul hL.le, Real.rpow_two, one_div]
  let a := ⌊Y⌋₊
  let c := ⌊2 * Y⌋₊
  let n := ⌊Y / (4 * W)⌋₊
  have hn₁ : Y / (8 * W) ≤ (n : ℝ) := by
    have hlarge : 2 ≤ Y / (4 * W) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hfloor := Nat.lt_floor_add_one (Y / (4 * W))
    have he : Y / (4 * W) = 2 * (Y / (8 * W)) := by ring
    change Y / (4 * W) < (n : ℝ) + 1 at hfloor
    rw [he] at hlarge hfloor
    linarith
  have hn₂ : (n : ℝ) ≤ Y / (4 * W) := Nat.floor_le (by positivity)
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < Y / (8 * W)).trans_le hn₁
  have hn : 0 < n := by exact_mod_cast hnpos
  have hac : a + n ≤ c := by
    have ha : (a : ℝ) ≤ Y := Nat.floor_le hY.le
    have hc : 2 * Y < (c : ℝ) + 1 := Nat.lt_floor_add_one (2 * Y)
    have hw : Y / (4 * W) ≤ Y / 4 :=
      div_le_div_of_nonneg_left hY.le (by norm_num) (by linarith)
    have hY8 : 8 ≤ Y := by linarith
    exact_mod_cast (show (a : ℝ) + n ≤ c by linarith)
  let f : ℕ → ℝ := fun j => D x j - D' x j
  have hfLip : ∀ i ∈ Finset.Ioc a c, ∀ j ∈ Finset.Ioc a c,
      |f i - f j| ≤ (H / Y) * |(i : ℝ) - j| := by
    intro i hi j hj
    rw [show f i - f j = (D x i - D x j) - (D' x i - D' x j) by dsimp [f]; ring]
    calc
      _ ≤ |D x i - D x j| + |D' x i - D' x j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (D x i - D x j) 0 (D' x i - D' x j)
      _ ≤ K * |(i : ℝ) - j| / Y + K' * |(i : ℝ) - j| / Y :=
        add_le_add (hLip x i hi j hj) (hLip' x i hi j hj)
      _ ≤ |K| * |(i : ℝ) - j| / Y + |K'| * |(i : ℝ) - j| / Y := by
        gcongr <;> exact le_abs_self _
      _ = _ := by dsimp only [H]; ring
  have hfPre (t : ℕ) (ht : t ≤ c) : |∑ j ∈ Finset.Ioc a t, f j| ≤ C * Y / W ^ 2 := by
    have ht' : (t : ℝ) ≤ 2 * Y :=
      (by exact_mod_cast ht : (t : ℝ) ≤ c).trans (Nat.floor_le (by positivity))
    have hfilt : (rightInterval ε x).filter (fun j : ℕ => (j : ℝ) ≤ (t : ℝ)) =
        Finset.Ioc a t := by
      rw [Decomp514a.rightInterval_filter_eq ε x t (Nat.cast_nonneg _), Nat.floor_natCast,
        min_eq_right ht]
    have hp₁ := h₁ x ((le_max_left _ _).trans hxC) t ht'
    have hp₂ := h₂ x ((le_max_right _ _).trans hxC) t ht'
    rw [hfilt] at hp₁ hp₂
    let p := fun j => b x j - D x j / Real.log Y
    let p' := fun j => b x j - D' x j / Real.log Y
    have he : ∑ j ∈ Finset.Ioc a t, f j =
        Real.log Y * ((∑ j ∈ Finset.Ioc a t, p' j) - ∑ j ∈ Finset.Ioc a t, p j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f, p, p']
      field_simp
      ring
    have htot : |(∑ j ∈ Finset.Ioc a t, p' j) - ∑ j ∈ Finset.Ioc a t, p j| ≤
        C * Y * L ^ (-B) := by
      calc
        _ ≤ |∑ j ∈ Finset.Ioc a t, p' j| + |∑ j ∈ Finset.Ioc a t, p j| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (∑ j ∈ Finset.Ioc a t, p' j) 0 (∑ j ∈ Finset.Ioc a t, p j)
        _ ≤ C₂ * Y * L ^ (-B) + C₁ * Y * L ^ (-B) := add_le_add hp₂ hp₁
        _ ≤ |C₂| * Y * L ^ (-B) + |C₁| * Y * L ^ (-B) := by
          gcongr <;> exact le_abs_self _
        _ = _ := by dsimp only [C]; ring
    rw [he, abs_mul, abs_of_pos hLy]
    calc
      _ ≤ Real.log Y * (C * Y * L ^ (-B)) := mul_le_mul_of_nonneg_left htot hLy.le
      _ ≤ L * (C * Y * L ^ (-B)) := mul_le_mul_of_nonneg_right hLyL (by positivity)
      _ = _ := by rw [hpow]; field_simp
  have hpoint := upper_prefix_lipschitz_pointwise hn hac (by positivity : 0 ≤ H / Y)
    hfLip hfPre hm
  have herror : 2 * (C * Y / W ^ 2) / (n : ℝ) ≤ 16 * C / W := by
    calc
      _ ≤ 2 * (C * Y / W ^ 2) / (Y / (8 * W)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn₁
      _ = _ := by field_simp; ring
  have hwidth : H / Y * (n : ℝ) ≤ H / (4 * W) := by
    calc
      _ ≤ H / Y * (Y / (4 * W)) := mul_le_mul_of_nonneg_left hn₂ (by positivity)
      _ = _ := by field_simp
  refine hpoint.trans ((add_le_add herror hwidth).trans_eq ?_)
  change 16 * C / W + H / (4 * W) = (16 * C + H / 4) * L ^ (-A)
  rw [Real.rpow_neg hL.le]
  change _ = (16 * C + H / 4) * W⁻¹
  ring

end LeanLab.BHP1997.DecompC165d
