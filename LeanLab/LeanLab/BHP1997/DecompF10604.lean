/-
SPLIT of `s208_leaf_prime_block_32` for FREE-nv-8 task10604.

The proof on pages 20 and 21 first bounds the von Mangoldt polynomial by a contour shift.
It then removes higher prime powers and the logarithmic weight by partial summation.
The repository already proves that conversion in `DecompF9689`. This split supplies the two
range steps needed to apply it on the shorter block. The empty interval is handled directly.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.S208UpD52BlockSplit
import LeanLab.BHP1997.DecompF9689

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The lower endpoint of the short block eventually dominates the contour cutoff.
More precisely, half of `Y^ε` is eventually at least `exp ((log x)^(9/10))`, where
`Y = x^(11/20 + ε)`. This is the single exponential-versus-power comparison needed before
the contour estimate can be applied. -/
theorem leaf_f10604_lower_contour_cutoff {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℝ,
      (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ P := by
  sorry

/-- LEAF: The upper endpoint of a short block lies in the dyadic contour range. If `x ≥ 1`,
`P ≤ Y^c1`, `P ≤ u ≤ v`, and `v ≤ 2P`, then `u ≤ 2Y`. The proof uses only `c1 ≤ 1` and
monotonicity of real powers. -/
theorem leaf_f10604_upper_contour_range {ε : ℝ} (hε : 0 < ε) :
    ∀ x : ℝ, 1 ≤ x → ∀ P u v : ℝ,
      P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → P ≤ u → u ≤ v → v ≤ 2 * P →
        u ≤ 2 * x ^ (11 / 20 + ε) := by
  sorry

/-- The assembly applies the proved passage from von Mangoldt weights to prime weights.
The two range leaves verify its hypotheses, and a separate degenerate case covers `u = v`. -/
theorem s208_leaf_prime_block_32_F10604 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → P ≤ u → u ≤ v → v ≤ 2 * P → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v), (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K, C, hprime⟩ := LEAF_f9689_prime_from_vonMangoldt hε hε8
    (LEAF_f9689_vonMangoldt_contour hε hε8) A' hA'
  obtain ⟨C0, hC0⟩ := leaf_f10604_lower_contour_cutoff hε hε8
  refine ⟨Real.sqrt 2 * max K 1, max (max C C0) 1, ?_⟩
  intro x hx q hq1 hqQ P u v hPl hPu hP_u huv hv2P t ht1 ht2
  have hxC : C ≤ x := (le_max_left C C0).trans (le_max_left (max C C0) 1) |>.trans hx
  have hxC0 : C0 ≤ x := (le_max_right C C0).trans (le_max_left (max C C0) 1) |>.trans hx
  have hx1 : 1 ≤ x := (le_max_right (max C C0) 1).trans hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hP0 : 0 ≤ P := by
    have hY : 0 ≤ (x ^ (11 / 20 + ε)) ^ ε :=
      Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
    linarith
  have huExp : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ u :=
    (hC0 x hxC0 P hPl).trans hP_u
  have huY : u ≤ 2 * x ^ (11 / 20 + ε) :=
    leaf_f10604_upper_contour_range hε x hx1 P u v hPu hP_u huv hv2P
  by_cases huv' : u = v
  · subst v
    have hzero : ∑ p ∈ (Finset.range (⌊u⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ u),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨_, hpu, hup⟩ := (Finset.mem_filter.mp hp).2
      linarith
    rw [hzero, norm_zero]
    positivity
  · have huvlt : u < v := lt_of_le_of_ne huv huv'
    have hv2u : v ≤ 2 * u := by linarith
    have hbound := hprime x hxC q hq1 hqQ u v huExp huvlt hv2u huY t ht1 ht2
    refine hbound.trans ?_
    have hu2P : u ≤ 2 * P := huv.trans hv2P
    have hpow : u ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * P ^ (1 / 2 : ℝ) := by
      calc u ^ (1 / 2 : ℝ) ≤ (2 * P) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hP0 hu2P (by norm_num)
        _ = 2 ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) hP0
        _ = Real.sqrt 2 * P ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
    have hK : K ≤ max K 1 := le_max_left K 1
    have hlogpow : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0 _
    calc
      K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A')
          ≤ max K 1 * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by linarith) _)) hlogpow
      _ ≤ max K 1 * (Real.sqrt 2 * P ^ (1 / 2 : ℝ)) * Real.log x ^ (-A') := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hlogpow
      _ = Real.sqrt 2 * max K 1 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d
