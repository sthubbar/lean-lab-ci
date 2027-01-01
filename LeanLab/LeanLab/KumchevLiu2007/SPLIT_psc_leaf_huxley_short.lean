/-
Split of the short interval von Mangoldt estimate for the window
`X - windowY X ε ≤ u ≤ v ≤ X`: the small-width subinterval is handled by
the elementary term bound, the long-width subinterval is reduced through the
rounded Chebyshev psi difference to one analytic long-interval estimate.
-/
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: the window size facts for large `X`, including `1 ≤ windowY X ε`,
`4 * windowY X ε ≤ X`, `1 ≤ log X`, and the two log-saving size bounds. -/
theorem leaf_window_size_facts_huxley (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ X0 : ℝ, 6 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      1 ≤ windowY X ε ∧ 4 * windowY X ε ≤ X ∧ 1 ≤ Real.log X ∧
      4 * windowY X ε / X ≤ (Real.log X ^ B) ^ (-5 : ℤ) ∧
      6 * Real.sqrt X * Real.log X ^ 2 ≤
        windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- LEAF: the small-width subinterval estimate, where the width is at most
`windowY X ε * (log X ^ B)^(-5) / log X`, obtained from the term bound
`|Λ(m) - 1| ≤ log X`. -/
theorem leaf_small_width_bound_huxley (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
      X - windowY X ε ≤ u → u ≤ v → v ≤ X →
      v - u ≤ windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) / Real.log X →
      |∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
        2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- LEAF: the rounding identity expressing the centered von Mangoldt sum on
`[u, v)` as the difference of the two centered Chebyshev psi values at
`a = ⌈u⌉₊ - 1` and `b = ⌈v⌉₊ - 1`. -/
theorem leaf_centered_sum_identity_huxley {X Y u v : ℝ}
    (hstart : 0 < X - Y) (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    let a := ⌈u⌉₊ - 1
    let b := ⌈v⌉₊ - 1
    (∑ n ∈ (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v),
      ((ArithmeticFunction.vonMangoldt n : ℝ) - 1)) =
      (Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a) := by
  sorry

/-- LEAF: the long-width subinterval estimate for the centered Chebyshev psi
difference, for widths strictly larger than
`windowY X ε * (log X ^ B)^(-5) / log X`, with the final logarithmic saving. -/
theorem leaf_long_width_psi_bound_huxley (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
      X - windowY X ε ≤ u → u ≤ v → v ≤ X →
      windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) / Real.log X < v - u →
      let a := ⌈u⌉₊ - 1
      let b := ⌈v⌉₊ - 1
      |(Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a)| ≤
        C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- Assembly: the exact statement of the short interval von Mangoldt estimate,
proved from the four new leaves with no sorry. -/
theorem psc_leaf_huxley_short_split (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
      X - windowY X ε ≤ u → u ≤ v → v ≤ X →
      |∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
        C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨Xw, hXw, hF⟩ := leaf_window_size_facts_huxley B ε hB hε hε1
  obtain ⟨Xs, hXs, hsmall⟩ := leaf_small_width_bound_huxley B ε hB hε hε1
  obtain ⟨Cl, Xl, hCl, hXl, hlong⟩ := leaf_long_width_psi_bound_huxley B ε hB hε hε1
  refine ⟨max 2 Cl, max (max Xw Xs) Xl, (by positivity), ?_, ?_⟩
  · have := le_max_left (2 : ℝ) Cl
    have h1 : (2 : ℝ) ≤ max (max Xw Xs) Xl :=
      (by norm_num : (2 : ℝ) ≤ 6).trans
        (hXw.trans ((le_max_left Xw Xs).trans (le_max_left (max Xw Xs) Xl)))
    exact h1
  intro X hX u v hu huv hv
  have hXw' : Xw ≤ X :=
    ((le_max_left Xw Xs).trans (le_max_left (max Xw Xs) Xl)).trans hX
  have hXs' : Xs ≤ X :=
    ((le_max_right Xw Xs).trans (le_max_left (max Xw Xs) Xl)).trans hX
  have hXl' : Xl ≤ X := (le_max_right (max Xw Xs) Xl).trans hX
  obtain ⟨hY1, hY4, hL1, -, -⟩ := hF X hXw'
  set M := windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) with hM
  have hMnonneg : 0 ≤ M := by
    rw [hM]
    have hL0 : 0 < Real.log X := by linarith
    have hpow : 0 < (Real.log X ^ B) ^ (-5 : ℤ) :=
      zpow_pos (Real.rpow_pos_of_pos hL0 B) (-5)
    positivity
  have hC2 : (2 : ℝ) ≤ max 2 Cl := le_max_left _ _
  have hCCl : Cl ≤ max 2 Cl := le_max_right _ _
  by_cases hw : v - u ≤ M / Real.log X
  · have hs := hsmall X hXs' u v hu huv hv (by simpa only [hM] using hw)
    calc
      |∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)|
          ≤ 2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := hs
      _ = 2 * M := by rw [hM]; ring
      _ ≤ max 2 Cl * M := by
            exact mul_le_mul_of_nonneg_right hC2 hMnonneg
      _ = max 2 Cl * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
            rw [hM]; ring
  · have hgt : M / Real.log X < v - u := lt_of_not_ge hw
    have hstart : 0 < X - windowY X ε := by linarith
    have hid := leaf_centered_sum_identity_huxley (X := X) (Y := windowY X ε)
      (u := u) (v := v) hstart hu huv hv
    dsimp only at hid
    rw [hid]
    have hl := hlong X hXl' u v hu huv hv (by simpa only [hM] using hgt)
    calc
      |(Chebyshev.psi ((⌈v⌉₊ - 1 : ℕ) : ℝ) - ((⌈v⌉₊ - 1 : ℕ) : ℝ)) -
          (Chebyshev.psi ((⌈u⌉₊ - 1 : ℕ) : ℝ) - ((⌈u⌉₊ - 1 : ℕ) : ℝ))|
          ≤ Cl * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := hl
      _ = Cl * M := by rw [hM]; ring
      _ ≤ max 2 Cl * M := by
            exact mul_le_mul_of_nonneg_right hCCl hMnonneg
      _ = max 2 Cl * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
            rw [hM]; ring

end LeanLab.KumchevLiu2007.Task556a
