import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.BhowmikGrimmelt2026

open Filter

/-- The conductor can sit at the entire permitted scale in Proposition 8.1, page 30.
No cutoff at or below that scale then meets the power margin in Pintz display 10.6. -/
theorem pintz_fixed_cutoff_boundary897 (r : ℕ) (hr : 2 ≤ r) (θ : ℝ)
    (hθ : 2 / 5 ≤ θ) (hθ' : θ < 4 / 9) :
    ∃ X : ℝ, 2 ≤ X ∧ (r : ℝ) = X ^ θ ∧
      ∀ P η : ℝ, P ≤ X ^ θ → 0 < η → P * X ^ (-η) < (r : ℝ) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hθ₀ : 0 < θ := by linarith
  let X := (r : ℝ) ^ (1 / θ)
  have hX : 2 ≤ X := hr₂.trans (by
    dsimp [X]
    calc
      (r : ℝ) = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((le_div_iff₀ hθ₀).mpr (by linarith)))
  have heq : X ^ θ = (r : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_mul hr₀.le, one_div_mul_cancel hθ₀.ne', Real.rpow_one]
  refine ⟨X, hX, heq.symm, ?_⟩
  intro P η hP hη
  rw [heq] at hP
  have hm : X ^ (-η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos hη)
  calc
    P * X ^ (-η) ≤ (r : ℝ) * X ^ (-η) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ < (r : ℝ) * 1 := mul_lt_mul_of_pos_left hm hr₀
    _ = (r : ℝ) := mul_one _

/-- A model for the second moment in Lemma 4.2, page 16, with a single logarithm.
For every fixed positive threshold exponent, its even exception count violates
the corresponding estimate with a sufficiently small epsilon in the page 31 sketch.
The modeled coefficients are abstract real numbers. -/
theorem minor_second_moment_does_not_force_fixed_threshold897 :
    ∃ f : ℝ → ℕ → ℝ,
      (∀ X : ℝ, 2 ≤ X →
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, |f X n| ^ 2 ≤
          X ^ (13 / 5 : ℝ) * (1 + Real.log X)) ∧
      ¬ (∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        (((Finset.Icc 1 ⌊X⌋₊).filter
          (fun n => Even n ∧ X ^ (1 - d) < |f X n|)).card : ℝ) ≤
          C * X ^ (3 / 5 + ε)) := by
  classical
  refine ⟨fun X n => Real.sqrt (X ^ (13 / 5 : ℝ) / n), ?_, ?_⟩
  · intro X hX
    have hX₀ : 0 ≤ X := by linarith
    calc
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, |Real.sqrt (X ^ (13 / 5 : ℝ) / n)| ^ 2 =
          X ^ (13 / 5 : ℝ) * (harmonic ⌊X⌋₊ : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
          div_eq_mul_inv, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (harmonic_floor_le_one_add_log X (by linarith)) (by positivity)
  · rintro ⟨d, hd, hcount⟩
    let a : ℝ := min d (1 / 5)
    have ha : 0 < a := lt_min hd (by norm_num)
    have had : a ≤ d := min_le_left _ _
    have ha' : a ≤ 1 / 5 := min_le_right _ _
    obtain ⟨C, hC⟩ := hcount (a / 2) (by positivity)
    have hlarge : ∀ᶠ X : ℝ in atTop, 4 * max C 0 + 4 ≤ X ^ (a / 2) :=
      (tendsto_rpow_atTop (show 0 < a / 2 by positivity)).eventually_ge_atTop _
    obtain ⟨X, hX, hlarge⟩ := ((eventually_ge_atTop (2 : ℝ)).and hlarge).exists
    have hX₀ : 0 < X := by linarith
    have hX₁ : 1 < X := by linarith
    let Y := X ^ (3 / 5 + a)
    have hY : Y = X ^ (3 / 5 + a / 2) * X ^ (a / 2) := by
      rw [← Real.rpow_add hX₀]
      dsimp [Y]
      congr 1
      ring
    have hY₄ : 4 ≤ Y := by
      rw [hY]
      have hfactor : 1 ≤ X ^ (3 / 5 + a / 2) :=
        Real.one_le_rpow hX₁.le (by linarith)
      calc
        4 ≤ X ^ (a / 2) := by linarith [le_max_right C 0]
        _ ≤ X ^ (3 / 5 + a / 2) * X ^ (a / 2) :=
          le_mul_of_one_le_left (by positivity) hfactor
    have hYX : Y ≤ X := by
      dsimp [Y]
      calc
        X ^ (3 / 5 + a) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX₁.le (by linarith)
        _ = X := Real.rpow_one _
    let k := ⌊Y / 2⌋₊
    have hk : (k : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith)
    have hk₄ : Y ≤ 4 * (k : ℝ) := by
      have hk' := Nat.lt_floor_add_one (Y / 2)
      change Y / 2 < (k : ℝ) + 1 at hk'
      linarith
    let twice : ℕ ↪ ℕ := ⟨fun n => 2 * n, by
      intro m n hmn
      dsimp only at hmn
      omega⟩
    have hsub : (Finset.Icc 1 k).map twice ⊆
        (Finset.Icc 1 ⌊X⌋₊).filter (fun n =>
          Even n ∧ X ^ (1 - d) < |Real.sqrt (X ^ (13 / 5 : ℝ) / n)|) := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      obtain ⟨hm₁, hmk⟩ := Finset.mem_Icc.mp hm
      change 2 * m ∈ _
      have hNm : (↑(2 * m) : ℝ) ≤ Y := by
        push_cast
        have hmR : (m : ℝ) ≤ k := by exact_mod_cast hmk
        linarith
      have hN₀ : 0 < (↑(2 * m) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hNm.trans hYX)⟩,
        ⟨m, by omega⟩, ?_⟩
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt (by positivity),
        lt_div_iff₀ hN₀]
      have hsq : (X ^ (1 - d)) ^ 2 = X ^ (2 - 2 * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀.le]
        push_cast
        congr 1
        ring
      rw [hsq]
      calc
        X ^ (2 - 2 * d) * (↑(2 * m) : ℝ) ≤ X ^ (2 - 2 * d) * Y :=
          mul_le_mul_of_nonneg_left hNm (by positivity)
        _ = X ^ (13 / 5 + a - 2 * d) := by
          dsimp [Y]
          rw [← Real.rpow_add hX₀]
          congr 1
          ring
        _ < X ^ (13 / 5 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hX₁ (by linarith)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard
    have hcardR : (k : ℝ) ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
          Even n ∧ X ^ (1 - d) < |Real.sqrt (X ^ (13 / 5 : ℝ) / (n : ℝ))|)).card : ℝ) := by
      exact_mod_cast hcard
    have hupper := hcardR.trans (hC X hX)
    have hpow : 0 < X ^ (3 / 5 + a / 2) := by positivity
    have himpossible : Y ≤ 4 * C * X ^ (3 / 5 + a / 2) := by
      linarith
    rw [hY] at himpossible
    have := (le_of_mul_le_mul_right
      (show X ^ (a / 2) * X ^ (3 / 5 + a / 2) ≤
        (4 * C) * X ^ (3 / 5 + a / 2) by linarith) hpow)
    linarith [le_max_left C 0]

end LeanLab.BhowmikGrimmelt2026
