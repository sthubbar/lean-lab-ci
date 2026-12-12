/-
P0088 page 2 display 5, page 10 Lemma 3.2 and page 11 display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoClippedEnergy788
import LeanLab.KumchevLiu2007.TypeOneSquareWindow788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 with the square support from page 2 display 5.
The Type II sum on either clipped half uses the global logarithmic scale X.
Values at zero indices do not enter. -/
theorem type_two_square_window_energy (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ X Y x H α R : ℝ,
      4 ≤ X → 3 ≤ Real.log X → 1 ≤ Y → Y ≤ X → Y / 4 ≤ x → x ≤ Y →
      0 ≤ H → H ≤ X → ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
      Real.log X ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      Real.log X ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log X ^ B →
      ∀ c d : ℕ → ℂ, (∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      (∀ n : ℕ, n ≠ 0 → ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      quadraticEnergy (squareWindow Y) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := cofactor_typeII_clipped_energy p A hA
  refine ⟨B0, C, hB0, hC, ?_⟩
  intro B hB X Y x H α R hX hLX hY hYX hx hxY hH hHX q a hcop hqlo hqhi hα hRlo hRhi c d hc hd
  have hx0 : 0 < x := by linarith
  let N := ⌈Real.sqrt Y⌉₊
  let Q := N - 1
  have hN : 0 < N := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hQN : Q + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have hQ : (Q : ℝ) ≤ Real.sqrt Y := by
    have hceil : (N : ℝ) < Real.sqrt Y + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have he : (Q : ℝ) + 1 = N := by exact_mod_cast hQN
    linarith
  have hsY : Real.sqrt Y ≤ 2 * Real.sqrt x := by
    refine (Real.sqrt_le_sqrt (show Y ≤ 4 * x by linarith)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hscale : 4 * Real.sqrt x ≤ 3 * X := by
    have hsX : Real.sqrt X ≤ X / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ X - 4 by linarith) (show 0 ≤ X by linarith)]
    linarith [Real.sqrt_le_sqrt (hxY.trans hYX)]
  let trim (w : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else w n
  have ht (w : ℕ → ℂ) (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ p) (n : ℕ) :
      ‖trim w n‖ ≤ (n.divisors.card : ℝ) ^ p := by
    by_cases hn : n = 0
    · simp [trim, hn]
    · simpa only [trim, hn, ite_false] using hw n hn
  have hmain := h B hB X x H α R hLX hx0 hH hHX hscale Q q (hQ.trans hsY) a
    hcop hqlo hqhi hα hRlo hRhi (trim c) (trim d) (ht c hc) (ht d hd)
  refine (le_of_eq ?_).trans hmain
  unfold quadraticEnergy
  rw [hQN]
  refine intervalIntegral.integral_congr fun t ht' => ?_
  rw [Set.uIcc_of_le (show x ≤ 2 * x by linarith)] at ht'
  rw [type_one_square_window_filter Y H t (by linarith) (hx.trans ht'.1)]
  refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd := (Finset.mem_filter.mp hm).1
  have hm0 := (Nat.pos_of_mem_divisors hmd).ne'
  have hd0 := (Nat.div_pos (Nat.divisor_le hmd) (Nat.pos_of_mem_divisors hmd)).ne'
  simp [trim, hm0, hd0]

/-- P0088 page 11 display 42 over the two adjacent clipped halves. A dyadic
first-factor range with upper bound H divided by the square root of Y and
the logarithmic margin is valid for each half. -/
theorem type_two_square_window_both (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ X Y H α R : ℝ,
      4 ≤ X → 3 ≤ Real.log X → 1 ≤ Y → Y ≤ X → 0 ≤ H → H ≤ X →
      ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
      Real.log X ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      Real.log X ^ B ≤ R → R ≤ H / Real.sqrt Y / Real.log X ^ B →
      ∀ c d : ℕ → ℂ, (∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      (∀ n : ℕ, n ≠ 0 → ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      quadraticEnergy (squareWindow Y) H α (Y / 4) Y
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_square_window_energy p A hA
  refine ⟨B0, C + C, hB0, by positivity, ?_⟩
  intro B hB X Y H α R hX hLX hY hYX hH hHX q a hcop hqlo hqhi hα hRlo hRhi c d hc hd
  have hLocal (x : ℝ) (hLo : Y / 4 ≤ x) (hHi : x ≤ Y) :
      R ≤ H / Real.sqrt x / Real.log X ^ B := by
    refine hRhi.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_left hH (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt hHi)
  have hLeft := h B hB X Y (Y / 4) H α R hX hLX hY hYX le_rfl (by linarith) hH hHX
    q a hcop hqlo hqhi hα hRlo (hLocal _ le_rfl (by linarith)) c d hc hd
  have hRight := h B hB X Y (Y / 2) H α R hX hLX hY hYX (by linarith) (by linarith) hH hHX
    q a hcop hqlo hqhi hα hRlo (hLocal _ (by linarith) (by linarith)) c d hc hd
  rw [show 2 * (Y / 4) = Y / 2 by ring] at hLeft
  rw [show 2 * (Y / 2) = Y by ring] at hRight
  let w : ℕ → ℂ := fun n => ∑ m ∈ n.divisors.filter
      (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)
  let f : ℕ → ℂ := fun n => w n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hLI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 4) (Y / 2)
  have hRI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 2) Y
  unfold quadraticEnergy at hLeft hRight ⊢
  change (∫ t in Y / 4..Y, ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), f n‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hLI hRI]
  exact (add_le_add hLeft hRight).trans_eq (by ring)

end LeanLab.KumchevLiu2007.BlockSplit628
