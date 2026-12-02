import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The elementary change of logarithmic height from Knapowski's Theorem II to
Gallagher's common height parameter.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet

/-- Rescale the logarithmic height in Knapowski's Theorem II to a common height bound.
Source: Knapowski 1962 page 169 display 1.3 and Gallagher 1970 page 336 display 27. -/
theorem knapowski_width_ge_gallagher {T q t δ c₂ c₃ : ℝ}
    (hq : 3 ≤ q) (hqT : q ≤ T) (ht : |t| ≤ T)
    (hδ : 0 < δ) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hnear : δ * Real.log T ≤ c₂ / 3) :
    δ * Real.log (q * (|t| + 1)) ≤ c₂ ∧
    (c₃ / 3) / Real.log T * Real.log (Real.exp 1 * (c₂ / 3) / (δ * Real.log T)) ≤
      c₃ / Real.log (q * (|t| + 1)) *
        Real.log (Real.exp 1 * c₂ / (δ * Real.log (q * (|t| + 1)))) := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hheight : 1 < q * (|t| + 1) := by nlinarith [abs_nonneg t]
  have hlogq : 0 < Real.log (q * (|t| + 1)) := Real.log_pos hheight
  have hbound : q * (|t| + 1) ≤ T ^ 3 := by
    calc
      _ ≤ T * (T + 1) := mul_le_mul hqT (by linarith) (by positivity) hT0.le
      _ ≤ T * T ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hT0.le
        nlinarith [sq_nonneg (T - 2)]
      _ = _ := by ring
  have hlog_bound : Real.log (q * (|t| + 1)) ≤ 3 * Real.log T := by
    have h := Real.log_le_log (by linarith) hbound
    rw [Real.log_pow] at h
    exact h
  have hδq : 0 < δ * Real.log (q * (|t| + 1)) := mul_pos hδ hlogq
  have hδT : 0 < δ * Real.log T := mul_pos hδ hlogT
  have hδbound : δ * Real.log (q * (|t| + 1)) ≤ 3 * (δ * Real.log T) := by
    calc
      _ ≤ δ * (3 * Real.log T) := mul_le_mul_of_nonneg_left hlog_bound hδ.le
      _ = _ := by ring
  have hfrac : Real.exp 1 * (c₂ / 3) / (δ * Real.log T) ≤
      Real.exp 1 * c₂ / (δ * Real.log (q * (|t| + 1))) := by
    rw [show Real.exp 1 * (c₂ / 3) / (δ * Real.log T) =
      Real.exp 1 * c₂ / (3 * (δ * Real.log T)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hδq hδbound
  have hone : 1 ≤ Real.exp 1 * (c₂ / 3) / (δ * Real.log T) := by
    rw [le_div_iff₀ hδT, one_mul]
    have hexp : 1 ≤ Real.exp 1 := by simp
    exact hnear.trans (le_mul_of_one_le_left (by positivity) hexp)
  have hcoeff : (c₃ / 3) / Real.log T ≤ c₃ / Real.log (q * (|t| + 1)) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hc₃.le hlogq hlog_bound
  refine ⟨hδbound.trans (by linarith), ?_⟩
  exact mul_le_mul hcoeff (Real.log_le_log (by linarith) hfrac)
    (Real.log_nonneg hone) (by positivity)

/-- Knapowski 1962 page 170 lemma i, displays 2.3 and 2.4. Starting from a zero, move to a zero
with at least as large a real part and an empty rectangle to its right. The proof uses only the
upper bound on the real parts of the zeros. -/
theorem knapowski_exists_zero_with_empty_rectangle
    (f : ℂ → ℂ) (z₀ : ℂ) {q : ℕ} (hq : 3 ≤ q) {α : ℝ} (hα : 1 < α)
    (hf : ∀ z, f z = 0 → z.re ≤ 1) (hz₀ : f z₀ = 0) :
    let H := Real.log ((q : ℝ) * (|z₀.im| + 1))
    ∃ z : ℂ, f z = 0 ∧ z₀.re ≤ z.re ∧
      |z.im - z₀.im| ≤ Real.exp (5 * α) * ((1 - z₀.re) * H) ∧
      ∀ w : ℂ, z.re + 1 / (α * H) ≤ w.re → w.re ≤ 2 →
        |w.im - z.im| ≤ Real.exp (4 * α) → f w ≠ 0 := by
  classical
  intro H
  let step := 1 / (α * H)
  let radius := Real.exp (4 * α)
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hH : 0 < H := by
    apply Real.log_pos
    nlinarith [abs_nonneg z₀.im]
  have hstep : 0 < step := by
    dsimp [step]
    positivity
  have hradius : 0 < radius := Real.exp_pos _
  have search (n : ℕ) (z : ℂ) (hz : f z = 0)
      (hgap : 1 - z.re < ((n : ℝ) + 1) * step) :
      ∃ u : ℂ, f u = 0 ∧ z.re ≤ u.re ∧ |u.im - z.im| ≤ (n : ℝ) * radius ∧
        ∀ w : ℂ, u.re + step ≤ w.re → |w.im - u.im| ≤ radius → f w ≠ 0 := by
    induction n generalizing z with
    | zero =>
      refine ⟨z, hz, le_rfl, by simp, ?_⟩
      intro w hw _ hwzero
      norm_num at hgap
      linarith only [hgap, hw, hf w hwzero]
    | succ n ih =>
      by_cases hnext : ∃ w : ℂ, f w = 0 ∧ z.re + step ≤ w.re ∧ |w.im - z.im| ≤ radius
      · obtain ⟨w, hw, hright, hvertical⟩ := hnext
        have hwgap : 1 - w.re < ((n : ℝ) + 1) * step := by
          rw [Nat.cast_succ] at hgap
          linarith
        obtain ⟨u, hu, hwu, hmove, hempty⟩ := ih w hw hwgap
        refine ⟨u, hu, by linarith, ?_, hempty⟩
        calc
          |u.im - z.im| ≤ |u.im - w.im| + |w.im - z.im| := abs_sub_le _ _ _
          _ ≤ (n : ℝ) * radius + radius := add_le_add hmove hvertical
          _ = ((n + 1 : ℕ) : ℝ) * radius := by push_cast; ring
      · refine ⟨z, hz, le_rfl, ?_, ?_⟩
        · rw [sub_self, abs_zero]
          positivity
        · intro w hw hv hwzero
          exact hnext ⟨w, hwzero, hw, hv⟩
  let n := ⌊(1 - z₀.re) / step⌋₊
  have hroom : 0 ≤ 1 - z₀.re := sub_nonneg.mpr (hf z₀ hz₀)
  have hgap : 1 - z₀.re < ((n : ℝ) + 1) * step :=
    (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one _)
  have hn : (n : ℝ) ≤ (1 - z₀.re) / step := Nat.floor_le (div_nonneg hroom hstep.le)
  obtain ⟨z, hz, hright, hmove, hempty⟩ := search n z₀ hz₀ hgap
  refine ⟨z, hz, hright, ?_, fun w hw _ hv => hempty w hw hv⟩
  have hαexp : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  calc
    |z.im - z₀.im| ≤ (n : ℝ) * radius := hmove
    _ ≤ ((1 - z₀.re) / step) * radius := mul_le_mul_of_nonneg_right hn hradius.le
    _ = ((1 - z₀.re) * H) * (α * Real.exp (4 * α)) := by
      dsimp [step, radius]
      rw [one_div, div_inv_eq_mul]
      ring
    _ ≤ ((1 - z₀.re) * H) * (Real.exp α * Real.exp (4 * α)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαexp (Real.exp_pos _).le)
        (mul_nonneg hroom hH.le)
    _ = Real.exp (5 * α) * ((1 - z₀.re) * H) := by
      rw [← Real.exp_add, show α + 4 * α = 5 * α by ring, mul_comm]

end LeanLab.ExceptionalSet
