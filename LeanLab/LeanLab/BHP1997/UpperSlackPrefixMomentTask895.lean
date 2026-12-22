/-
P0069 page 3, displays 1.8 and 1.9. Prefix subtraction gives a
cubic scale bound for a single character.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.ShortConditions308
import LeanLab.BHP1997.WindowIntegrability308

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex DecompC165b MeasureTheory

/-- Page 3, display 1.8. For a character in the stated distribution
range, the prefix bounds give a moving-window bound of order Y cubed
for its integrated square. This has the full-interval scale. -/
theorem short_prefix_cubic_window_bound {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (hd : Task308.ShortDistribution ε v b) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ z : ℝ, 0 ≤ z →
        (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
          C * (x ^ (11 / 20 + ε)) ^ 3 * Real.log x ^ (-2 * A) := by
  obtain ⟨C, hC⟩ := hd A hA
  let M := max C 1
  let K := max M (10 * M ^ 2)
  refine ⟨K, fun x hx q hq hqL χ z hz => ?_⟩
  have hxM : M ≤ x := (le_max_left _ _).trans hx
  have hMx : 1 ≤ M := le_max_right _ _
  have hx1 : 1 ≤ x := hMx.trans hxM
  have hM0 : 0 ≤ M := zero_le_one.trans hMx
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let D := M * Y * L ^ (-A)
  let c (m : ℕ) : ℂ := (b x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log Y
  let F (y : ℝ) : ℂ := ∑ m ∈ (rightInterval ε x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _
  have hL : 0 ≤ L := Real.log_nonneg hx1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmY (m : ℕ) (hm : m ∈ rightInterval ε x) : (m : ℝ) ≤ 2 * Y :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
  have hF : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖F y‖ ≤ 2 * D := by
    intro y hy
    have hy0 : 0 < y := (half_pos hY).trans_le hy.1
    by_cases hyY : y ≤ 2 * Y
    · let t := min (2 * Y) (y + y * z)
      have ht : y ≤ t := le_min hyY (le_add_of_nonneg_right (mul_nonneg hy0.le hz))
      have hf : (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) =
          (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ t) := by
        apply Finset.filter_congr
        intro m hm
        simp [t, hmY m hm]
      let l : ℝ := (⌈y⌉₊ : ℝ) - 1
      have hl (m : ℕ) : (m : ℝ) ≤ l ↔ (m : ℝ) < y := by
        dsimp [l]
        constructor
        · intro hm
          have hcast : (m : ℝ) + 1 ≤ (⌈y⌉₊ : ℝ) := by linarith
          have hn : m + 1 ≤ ⌈y⌉₊ := by exact_mod_cast hcast
          exact Nat.lt_ceil.mp (by omega)
        · intro hm
          have hn : m + 1 ≤ ⌈y⌉₊ := Nat.lt_ceil.mpr hm
          have hcast : (m : ℝ) + 1 ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast hn
          linarith
      have hlY : l ≤ 2 * Y := by
        dsimp [l]
        linarith [Nat.ceil_lt_add_one hy0.le]
      have hwindow :
          (∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ t), c m) =
          (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), c m) -
            ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ l), c m := by
        simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : (m : ℝ) < y
        · simp [not_le.mpr hm, hm.le.trans ht, (hl m).mpr hm]
        · have hml : ¬ (m : ℝ) ≤ l := fun h => hm ((hl m).mp h)
          simp [le_of_not_gt hm, hml]
      have hupper : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), c m‖ ≤
          C * Y * L ^ (-A) := hC x ((le_max_left _ _).trans hxM) q hq hqL χ t (min_le_left _ _)
      have hlower : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ l), c m‖ ≤
          C * Y * L ^ (-A) := hC x ((le_max_left _ _).trans hxM) q hq hqL χ l hlY
      change ‖∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m‖ ≤ _
      rw [hf, hwindow]
      calc
        _ ≤ 2 * C * Y * L ^ (-A) := (norm_sub_le _ _).trans
          ((add_le_add hupper hlower).trans_eq (by ring))
        _ ≤ 2 * M * Y * L ^ (-A) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left C 1) (by norm_num))
            hY.le) (Real.rpow_nonneg hL _)
        _ = 2 * D := by dsimp [D]; ring
    · have hf : (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun m hm hmy => hyY (hmy.1.trans (hmY m hm))
      simp only [F, hf, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) hD
  have hi : IntervalIntegrable (fun y => ‖F y‖ ^ 2) MeasureTheory.volume (Y / 2) (3 * Y) :=
    Task308.window_sum_sq_intervalIntegrable (rightInterval ε x) c z _ _
  have hmoment : (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤ 10 * D ^ 2 * Y := by
    calc
      _ ≤ ∫ _y in (Y / 2)..(3 * Y), (2 * D) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith : Y / 2 ≤ 3 * Y)
          hi (intervalIntegrable_const (c := (2 * D) ^ 2))
          (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hF y hy) 2)
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  change (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤ K * Y ^ 3 * L ^ (-2 * A)
  calc
    _ ≤ 10 * D ^ 2 * Y := hmoment
    _ = (10 * M ^ 2) * Y ^ 3 * (L ^ (-A)) ^ 2 := by dsimp [D]; ring
    _ = (10 * M ^ 2) * Y ^ 3 * L ^ (-2 * A) := by
      rw [← Real.rpow_natCast (L ^ (-A)) 2, ← Real.rpow_mul hL,
        show -A * ((2 : ℕ) : ℝ) = -2 * A by push_cast; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.rpow_nonneg hL _)

end LeanLab.BHP1997.DecompC165d
