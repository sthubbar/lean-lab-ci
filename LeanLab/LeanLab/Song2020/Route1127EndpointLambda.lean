/-
AI wrote the Lean code. CLOUD S1 ROUTE BURST burst-20261127, step p4.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, pages 5 to 8, the per h display of
page 8 and its sum over h. Route step of `Route1127EndpointS1.endpoint_lambda_sum139`.

The paper bounds each von Mangoldt sum for one frequency h, page 8 first display, and then
sums over 1 ≤ |h| ≤ H. This file states the per h step as one LEAF with a bound uniform in
h, of size y n^(3γ-3) / log^8 n, which is the target y n^(γ-1) / log^4 n divided by the
number n^(2-2γ) log^4 n of frequencies, and proves `endpoint_lambda_sum139` from it.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Route1127EndpointS1

namespace LeanLab.Song2020.Route1127EndpointLambda

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139

noncomputable section

/-- LEAF: Song 2020 page 8, first display, the per h bound for the von Mangoldt sums of
pages 5 to 7, on the endpoint range, uniformly for 1 ≤ |h| ≤ ⌈n^(2-2γ) log^4 n⌉ and every
initial segment, of size y n^(3γ-3) / log^8 n. Class HARD. The printed per h bound carries
n^ε, QUESTION Q139c; at h = 1 its leading terms n^(1-γ/2) and n^(1-γ/4) are below this
size by the powers (20 - 17γ)/8 and (20 - 19γ)/8 of n when y is n^songExponent. -/
theorem endpoint_lambda_uniform139 :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
        y ≤ (n : ℝ) / 3 → ∀ α : ℝ, ∀ h : ℤ, h ≠ 0 →
          |h| ≤ (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℤ) → ∀ t : ℝ,
            ‖lambdaSum γ n y α h t‖ ≤
              C * (y * (n : ℝ) ^ (3 * γ - 3) / Real.log (n : ℝ) ^ 8) := by
  sorry

/-- CONDITIONAL ON `endpoint_lambda_uniform139`. The exact statement of
`Route1127EndpointS1.endpoint_lambda_sum139`: the constant bound summed over the 2H
frequencies, with H at most 2 n^(2-2γ) log^4 n. -/
theorem endpoint_lambda_sum139_of_leaf :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y < (n : ℝ) ^ (songExponent γ + δ) →
        y ≤ (n : ℝ) / 3 → ∀ α : ℝ, ∃ B : ℤ → ℝ,
          (∀ h : ℤ, h ≠ 0 →
            |h| ≤ (⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊ : ℤ) →
            ∀ t : ℝ, ‖lambdaSum γ n y α h t‖ ≤ B h) ∧
          ∑ k ∈ Finset.Icc 1 ⌈(n : ℝ) ^ (2 - 2 * γ) * Real.log (n : ℝ) ^ 4⌉₊,
              (B k + B (-(k : ℤ))) ≤
            C * (y * (n : ℝ) ^ (γ - 1) / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨δ, hδ, C, N₀, hU⟩ := endpoint_lambda_uniform139 γ hγ hγ1
  refine ⟨δ, hδ, 4 * |C|, max 3 N₀, ?_⟩
  intro n hn y hy hyδ hy3 α
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hne : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hne
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos hn0 _) hy
  set X := (n : ℝ) ^ (2 - 2 * γ) * L ^ 4 with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by linarith))
      (one_le_pow₀ hL1)
  set H := ⌈X⌉₊ with hH
  have hHle : (H : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    rw [← hH] at this; linarith
  set b : ℝ := |C| * (y * (n : ℝ) ^ (3 * γ - 3) / L ^ 8) with hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨fun _ => b, fun h h0 hh t => ?_, ?_⟩
  · exact (hU n (le_trans (le_max_right _ _) hn) y hy hyδ hy3 α h h0 hh t).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hexp : (n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3) = (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hL8 : L ^ 8 = L ^ 4 * L ^ 4 := by ring
    calc (H : ℝ) * (b + b) ≤ (2 * X) * (b + b) := mul_le_mul_of_nonneg_right hHle (by linarith)
      _ = 4 * |C| * (y * ((n : ℝ) ^ (2 - 2 * γ) * (n : ℝ) ^ (3 * γ - 3)) / L ^ 4) := by
          rw [hX, hb, hL8]; field_simp; ring
      _ = 4 * |C| * (y * (n : ℝ) ^ (γ - 1) / L ^ 4) := by rw [hexp]

end

end LeanLab.Song2020.Route1127EndpointLambda

#print axioms LeanLab.Song2020.Route1127EndpointLambda.endpoint_lambda_uniform139
#print axioms LeanLab.Song2020.Route1127EndpointLambda.endpoint_lambda_sum139_of_leaf
