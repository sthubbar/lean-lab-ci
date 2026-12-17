import LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

namespace LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: In the block range, choose a threshold after which the square scale is positive,
the floor window length is positive and comparable to R, and R lies between the square-root
scale and Y. This is the parameter-estimate step of the proof. -/
theorem floor_square_block_ranges_for_average (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      let Y := windowY X ε
      let R := (q : ℝ) * (H / Real.log X ^ B)
      let w : ℝ := ⌊R / 2⌋₊
      0 < Y ∧ Real.sqrt Y ≤ R ∧ 0 < w ∧ R / 4 ≤ w ∧ w ≤ R / 2 ∧ R ≤ Y := by
  sorry

/-- LEAF: Average a finite square-indexed prefix over relative lengths and choose one length
whose relative-window energy dominates the fixed real window energy with factor 1728. This
is the relative-window averaging step of the proof. -/
theorem finite_square_window_choose_relative_for_average (S : Finset ℕ) (c : ℕ → ℂ)
    {Y w : ℝ} (hY : 0 < Y) (hw : 0 < w) (hwY : w ≤ Y)
    (hS : ∀ m ∈ S, (m : ℝ) ^ 2 ≤ Y) :
    ∃ δ : ℝ, w / (12 * Y) ≤ δ ∧ δ ≤ 2 * w / Y ∧
      (∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤
        1728 * ∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2 := by
  sorry

/-- LEAF: Rewrite a finite additive window sum over square indices as the corresponding sum
over square roots. This is the finite pushforward identity used before integration. -/
theorem square_pushforward_window_for_average (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hS : ∀ m ∈ S, m ^ 2 < N) (t w : ℝ) :
    (∑ n ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w),
      ∑ m ∈ S, if m ^ 2 = n then c m else 0) =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m := by
  sorry

/-- LEAF: Remove the part of the integration interval above Y, where every square-supported
window sum is empty. This is the upper-endpoint truncation identity of the proof. -/
theorem floor_window_cut_top_for_average (S : Finset ℕ) (c : ℕ → ℂ) {Y T w s : ℝ}
    (hY : Y ≤ T) (hS : ∀ m ∈ S, (m : ℝ) ^ 2 ≤ Y) :
    (∫ t in s..T, ‖∑ m ∈ S.filter
       (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) =
    ∫ t in s..Y, ‖∑ m ∈ S.filter
       (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2 := by
  sorry

theorem saffari_vaughan_average_split : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C c X0 : ℝ, 0 < C ∧ 0 < c ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, ∀ (Y R : ℝ) (L : ℕ) (a : ℕ → ℂ), Y = windowY X ε → R = (q : ℝ) * (H / Real.log X ^ B) → L = ⌊R / 2⌋₊ → a = (fun n => ∑ m ∈ squareWindow Y, if m ^ 2 = n then (roughWeight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m - (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)) else 0) → ∃ δ : ℝ, c * R / Y ≤ δ ∧ δ ≤ R / Y ∧ (∫ x in (Y / 4)..((⌊Y⌋₊ + 1 : ℕ) : ℝ), ‖∑ n ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2) ≤ C * ((∫ t in Y / 4..Y, ‖roughDefect χ Y (Real.log X ^ B) δ t‖ ^ 2) + R ^ 2 * δ) := by
  intro B hB ε hε _
  obtain ⟨X1, hGeom⟩ := floor_square_block_ranges_for_average B ε hB hε
  refine ⟨1728, 1 / 48, X1, by norm_num, by norm_num, ?_⟩
  intro X H hX hlo hhi q hq hqP χ Y' R' L' a' hYeq hReq hLeq haeq
  subst Y' R' L' a'
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℝ := ⌊R / 2⌋₊
  let N : ℕ := ⌊Y⌋₊ + 1
  let S := squareWindow Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let c : ℕ → ℂ := fun m =>
    roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
  obtain ⟨hY, hRoot, hw, hRw, hwR, hRY⟩ := hGeom X H hX hlo hhi q hq hqP
  change 0 < Y at hY
  change Real.sqrt Y ≤ R at hRoot
  change 0 < w at hw
  change R / 4 ≤ w at hRw
  change w ≤ R / 2 at hwR
  change R ≤ Y at hRY
  have hR : 0 < R := (Real.sqrt_pos.mpr hY).trans_le hRoot
  have hS (m : ℕ) (hm : m ∈ S) : (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2).trans (Real.sq_sqrt hY.le).le
  have hN : Y ≤ (N : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hSN (m : ℕ) (hm : m ∈ S) : m ^ 2 < N := by
    exact Nat.lt_succ_of_le (Nat.le_floor (by simpa only [Nat.cast_pow] using hS m hm))
  obtain ⟨δ, hδ1, hδ2, hI⟩ :=
    finite_square_window_choose_relative_for_average S c hY hw (by linarith) hS
  have hA : (1 / 48 : ℝ) * R / Y ≤ δ := by
    have hh : (1 / 48 : ℝ) * R / Y ≤ w / (12 * Y) := by
      rw [div_le_div_iff₀ hY (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hRw) hY.le]
    exact hh.trans hδ1
  have hB' : δ ≤ R / Y := hδ2.trans (div_le_div_of_nonneg_right (by linarith) hY.le)
  refine ⟨δ, hA, hB', ?_⟩
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ w / (12 * Y)).trans hδ1
  change (∫ t in Y / 4..(N : ℝ), ‖∑ n ∈ (Finset.range N).filter
    (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w), ∑ m ∈ S, if m ^ 2 = n then c m else 0‖ ^ 2) ≤ _
  simp_rw [square_pushforward_window_for_average S c N hSN]
  rw [floor_window_cut_top_for_average S c hN hS]
  exact hI.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

#print axioms saffari_vaughan_average_split

end LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan
