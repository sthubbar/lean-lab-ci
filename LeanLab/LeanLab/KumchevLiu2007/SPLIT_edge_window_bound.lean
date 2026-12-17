import LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

namespace LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF The large-parameter range step makes the window positive, puts its square
root below R, and sandwiches the floor length between fixed multiples of R. -/
theorem edge_square_block_ranges (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      let Y := windowY X ε
      let R := (q : ℝ) * (H / Real.log X ^ B)
      let w : ℝ := ⌊R / 2⌋₊
      0 < Y ∧ Real.sqrt Y ≤ R ∧ 0 < w ∧ R / 4 ≤ w ∧ w ≤ R / 2 ∧ R ≤ Y := by
  sorry

/-- LEAF The coefficient step bounds every corrected square coefficient by three
once X is beyond a threshold depending on the two parameters. -/
theorem edge_square_coefficients_bounded (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) : ∃ X0 : ℝ, ∀ X ≥ X0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε),
        ‖roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
          (if χ = 1 then ((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
            (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
  sorry

/-- LEAF The reindexing step converts a sum over squared indices in a window into
a filtered sum over their square roots. -/
theorem edge_square_pushforward_window (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hS : ∀ m ∈ S, m ^ 2 < N) (t w : ℝ) :
    (∑ n ∈ (Finset.range N).filter (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w),
      ∑ m ∈ S, if m ^ 2 = n then c m else 0) =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m := by
  sorry

/-- LEAF The lower-edge estimate splits off the vanishing initial interval and
bounds the remaining window energy by a cubic power of R divided by Y. -/
theorem edge_lower_window_energy (S : Finset ℕ) (c : ℕ → ℂ) {Y R w : ℝ}
    (hY : 0 < Y) (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ≤ R)
    (hRoot : Real.sqrt Y ≤ R)
    (hS : ∀ m ∈ S, Real.sqrt Y / 2 ≤ (m : ℝ)) (hc : ∀ m ∈ S, ‖c m‖ ≤ 3) :
    (∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤
      81 * R ^ 3 / Y := by
  sorry

/-- LEAF The normalization step uses the positive floor length and its quarter-R
lower bound to replace the squared Gallagher factor by four pi squared over R squared. -/
theorem edge_window_normalization {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hRw : R / 4 ≤ w) : (π / (2 * w)) ^ 2 ≤ 4 * π ^ 2 / R ^ 2 := by
  sorry

theorem edge_window_bound_split : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, ∀ (Y R : ℝ) (L : ℕ) (a : ℕ → ℂ), Y = windowY X ε → R = (q : ℝ) * (H / Real.log X ^ B) → L = ⌊R / 2⌋₊ → a = (fun n => ∑ m ∈ squareWindow Y, if m ^ 2 = n then (roughWeight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m - (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)) else 0) → (π / (2 * (L : ℝ))) ^ 2 * (∫ x in (-(L : ℝ))..(Y / 4), ‖∑ n ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2) ≤ C * (R / Y) := by
  intro B hB ε hε hε'
  obtain ⟨X1, hGeom⟩ := edge_square_block_ranges B ε hB hε
  obtain ⟨X2, hcoeff⟩ := edge_square_coefficients_bounded B ε hB hε hε'
  refine ⟨324 * π ^ 2, max X1 X2, by positivity, ?_⟩
  intro X H hX hlo hhi q hq hqP χ Y' R' L' a' hYeq hReq hLeq haeq
  subst Y' R' L' a'
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w : ℝ := ⌊R / 2⌋₊
  let N : ℕ := ⌊Y⌋₊ + 1
  let S := squareWindow Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m - (if χ = 1 then (f2Weight z m : ℂ) else 0)
  obtain ⟨hY, hRoot, hw, hRw, hwR, _⟩ := hGeom X H ((le_max_left _ _).trans hX) hlo hhi q hq hqP
  change 0 < Y at hY
  change Real.sqrt Y ≤ R at hRoot
  change 0 < w at hw
  change w ≤ R / 2 at hwR
  have hR : 0 < R := (Real.sqrt_pos.mpr hY).trans_le hRoot
  have hS (m : ℕ) (hm : m ∈ S) : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨hm'.1, le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2) (Real.sq_sqrt hY.le).le⟩
  have hSN (m : ℕ) (hm : m ∈ S) : m ^ 2 < N := by
    exact Nat.lt_succ_of_le (Nat.le_floor (by simpa only [Nat.cast_pow] using (hS m hm).2))
  change (π / (2 * w)) ^ 2 * (∫ t in -w..(Y / 4), ‖∑ n ∈ (Finset.range N).filter
    (fun n : ℕ => t < n ∧ (n : ℝ) ≤ t + w), ∑ m ∈ S, if m ^ 2 = n then c m else 0‖ ^ 2) ≤
      324 * π ^ 2 * (R / Y)
  simp_rw [edge_square_pushforward_window S c N hSN]
  let E := ∫ t in -w..(Y / 4), ‖∑ m ∈ S.filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2
  change (π / (2 * w)) ^ 2 * E ≤ _
  have hE := edge_lower_window_energy S c hY hR hw.le (by linarith) hRoot
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X ((le_max_right _ _).trans hX) χ m hm)
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (4 * π ^ 2 / R ^ 2) * E :=
      mul_le_mul_of_nonneg_right (edge_window_normalization hR hw hRw) hE0
    _ ≤ (4 * π ^ 2 / R ^ 2) * (81 * R ^ 3 / Y) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

end LeanLab.KumchevLiu2007.Split1122KLSaffariVaughan
