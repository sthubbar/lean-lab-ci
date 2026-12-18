import LeanLab.KumchevLiu2007.Decomp556a

/-!
Square window bounds used in the argument of Kumchev and Liu on page 15.
The declarations retain their original namespace and statements.
AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.Split1122KLLemma34M1

open Real Task556a
attribute [local instance] Classical.propDecidable

/-- PROVED. Counting squares in a short interval: for Y/4 <= t and 0 <= H the
number of m with t < m^2 <= t + H is at most H Y^(-1/2) + 1, since
sqrt (t + H) - sqrt t = H / (sqrt (t + H) + sqrt t) <= H / sqrt Y. -/
theorem card_short_squares_le (S : Finset ℕ) (Y t H : ℝ) (hY : 0 < Y)
    (ht : Y / 4 ≤ t) (hH : 0 ≤ H) :
    (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)).card : ℕ) : ℝ) ≤
      H / Real.sqrt Y + 1 := by
  have ht0 : 0 < t := by linarith
  have hsub : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) ⊆
      Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + H)⌋₊ := by
    intro m hm
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlt : Real.sqrt t < m := by
      have := Real.sqrt_lt_sqrt ht0.le h1
      rwa [Real.sqrt_sq hm0] at this
    have hle : (m : ℝ) ≤ Real.sqrt (t + H) := Real.le_sqrt_of_sq_le h2
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · have := Nat.floor_le (Real.sqrt_nonneg t)
      exact_mod_cast (lt_of_le_of_lt this hlt)
    · exact Nat.le_floor hle
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hmono : ⌊Real.sqrt t⌋₊ ≤ ⌊Real.sqrt (t + H)⌋₊ :=
    Nat.floor_le_floor (Real.sqrt_le_sqrt (by linarith))
  have hcast : (((⌊Real.sqrt (t + H)⌋₊ - ⌊Real.sqrt t⌋₊ : ℕ)) : ℝ) ≤
      Real.sqrt (t + H) - Real.sqrt t + 1 := by
    rw [Nat.cast_sub hmono]
    have a1 := Nat.floor_le (Real.sqrt_nonneg (t + H))
    have a2 := Nat.lt_floor_add_one (Real.sqrt t)
    linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsY : Real.sqrt Y ≤ 2 * Real.sqrt t := by
    have : Real.sqrt Y = 2 * Real.sqrt (Y / 4) := by
      rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [this]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num)
  have hdiff : Real.sqrt (t + H) - Real.sqrt t ≤ H / Real.sqrt Y := by
    have hsY0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hsH : Real.sqrt t ≤ Real.sqrt (t + H) := Real.sqrt_le_sqrt (by linarith)
    have hprod : (Real.sqrt (t + H) - Real.sqrt t) * (Real.sqrt (t + H) + Real.sqrt t) = H := by
      have e1 := Real.sq_sqrt (show (0:ℝ) ≤ t + H by linarith)
      have e2 := Real.sq_sqrt ht0.le
      nlinarith
    rw [le_div_iff₀ hsY0]
    have hd0 : 0 ≤ Real.sqrt (t + H) - Real.sqrt t := by linarith
    calc (Real.sqrt (t + H) - Real.sqrt t) * Real.sqrt Y
        ≤ (Real.sqrt (t + H) - Real.sqrt t) * (Real.sqrt (t + H) + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (by linarith) hd0
      _ = H := hprod
  have : ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)).card : ℝ) ≤
      (((⌊Real.sqrt (t + H)⌋₊ - ⌊Real.sqrt t⌋₊ : ℕ)) : ℝ) := by exact_mod_cast hcard
  linarith

/-- PROVED. P0088 page 15, the square window is no restriction away from the top:
for Y/4 <= x <= t <= 2x and t + H < Y, the m in the square window
[sqrt Y / 2, sqrt Y) with t < m^2 <= t + H are exactly the m <= sqrt (3x) with
t < m^2 <= t + H, provided H <= x. -/
theorem window_filter_eq (Y x t H : ℝ) (hx : Y / 4 ≤ x)
    (hxt : x ≤ t) (ht2 : t ≤ 2 * x) (hHx : H ≤ x) (htY : t + H < Y) :
    (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) =
      (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) := by
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨-, -, -⟩, h1, h2⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith))), h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmY : (m : ℝ) < Real.sqrt Y := by
      rw [Real.lt_sqrt hm0]; linarith
    have hlo : Real.sqrt Y / 2 ≤ m := by
      have hs4 : Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
        rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [this]
      rw [hs4]
      have : Real.sqrt (Y / 4) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq hm0] at this
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hmY.le), hlo, hmY⟩, h1, h2⟩

/-- PROVED. Page 15 bookkeeping: with log X <= 2 log x, the saving (log x)^(-A)
of Lemma 3.4 is at most 2^A (log X)^(-A). -/
theorem log_saving_conv (C H x L A : ℝ) (hC : 0 ≤ C) (hA : 0 < A) (hL : 0 < L)
    (_hlx0 : 0 < Real.log x) (hlogx : L ≤ 2 * Real.log x) :
    C * H ^ 2 / Real.log x ^ A ≤ C * 2 ^ A * H ^ 2 / L ^ A := by
  have h1 : (L / 2) ^ A ≤ Real.log x ^ A :=
    Real.rpow_le_rpow (by positivity) (by linarith) hA.le
  have h2 : (L / 2) ^ A = L ^ A / 2 ^ A := Real.div_rpow hL.le (by norm_num) A
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  calc C * H ^ 2 / Real.log x ^ A ≤ C * H ^ 2 / (L / 2) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (by rw [h2]; positivity) h1
    _ = C * 2 ^ A * H ^ 2 / L ^ A := by
        rw [h2]; field_simp

end LeanLab.KumchevLiu2007.Split1122KLLemma34M1
