/-
Split of the positive-frequency half of the sealed prefix mean-square estimate into a
near-origin piece and a far piece, split at the arithmetic midpoint of the two limits.
Each leaf bounds one of the two subinterval integrals; the assembly adds the two bounds
with their constants controlled uniformly in the prefix cut and handles the reversed
ordering case directly. No new definition. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_518_M1_prefix

namespace LeanLab.BHP1997.Fable1129M1Split
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split
open scoped BigOperators
open MeasureTheory

/-- LEAF: bound the lower subinterval integral of the positive-frequency prefix
polynomial, namely the integral over `t` from `exp(log x^(1/3))` to the arithmetic
midpoint of `exp(log x^(1/3))` and `x^(11/20+ε)`, by a constant times the standard main
factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_pos_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..((Real.exp (Real.log x ^ (1 / 3 : ℝ)) + x ^ (11 / 20 + ε)) / 2),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- LEAF: bound the upper subinterval integral of the positive-frequency prefix
polynomial, namely the integral over `t` from the arithmetic midpoint of
`exp(log x^(1/3))` and `x^(11/20+ε)` to `x^(11/20+ε)`, by a constant times the standard
main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_pos_high (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- The sealed positive-frequency prefix estimate assembled from the lower and upper
subinterval bounds. -/
theorem leaf_518_M1_prefix_pos_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, h1⟩ := leaf_518_M1_prefix_pos_low h4 h9 hε hε8 A hA
  obtain ⟨C2, h2⟩ := leaf_518_M1_prefix_pos_high h4 h9 hε hε8 A hA
  set M : ℝ := max (max C1 C2) 1 with hM
  refine ⟨2 * M, fun x hx q hq hqs i hi => ?_⟩
  have hM1 : 1 ≤ M := le_max_right _ _
  have hx1 : 1 ≤ x := by linarith
  have hC1 : C1 ≤ x := by
    have hle : C1 ≤ M := le_trans (le_max_left C1 C2) (le_max_left _ 1)
    linarith
  have hC2 : C2 ≤ x := by
    have hle : C2 ≤ M := le_trans (le_max_right C1 C2) (le_max_left _ 1)
    linarith
  have hb1 := h1 x hC1 q hq hqs i hi
  have hb2 := h2 x hC2 q hq hqs i hi
  set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0def
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set T2 : ℝ := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hT2def
  set K : ℝ := (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A) with hK
  have hT0pos : 0 < T0 := Real.exp_pos _
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsieve : (0 : ℝ) < (sieveQ ε x : ℝ) := by
    have hnat : 0 < sieveQ ε x := lt_of_lt_of_le hq hqs
    exact_mod_cast hnat
  have hT2pos : 0 < T2 := by
    rw [hT2def]
    exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
  have hK0 : 0 ≤ K := by
    rw [hK]
    have hL0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    exact mul_nonneg (div_nonneg hYpos.le (sq_nonneg _)) hL0
  have hmul : ∀ C : ℝ, C * (Y / T2 ^ 2) * Real.log x ^ (-A) = C * K := fun C => by
    rw [hK]; ring
  simp only [hmul] at hb1 hb2 ⊢
  have hle1 : C1 * K ≤ M * K := by
    refine mul_le_mul_of_nonneg_right ?_ hK0
    exact le_trans (le_max_left C1 C2) (le_max_left _ 1)
  have hle2 : C2 * K ≤ M * K := by
    refine mul_le_mul_of_nonneg_right ?_ hK0
    exact le_trans (le_max_right C1 C2) (le_max_left _ 1)
  have hR0 : 0 ≤ 2 * M * K := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    positivity
  by_cases hTY : T0 ≤ Y
  · have hc1 : T0 ≤ (T0 + Y) / 2 := by linarith
    have hc2 : (T0 + Y) / 2 ≤ Y := by linarith
    have hcont : Continuous (fun t : ℝ =>
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
      have hP := dirichlet_poly_continuous ((rightInterval ε x).filter (fun m => m ≤ i))
        (fun m => (rawLower ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      refine Continuous.div ?_ ?_ ?_
      · exact hP.norm.pow 2
      · fun_prop
      · intro t
        have hpos : 0 < (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2 := by
          have : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := by
            rw [hT2def] at hT2pos; exact hT2pos
          positivity
        exact ne_of_gt hpos
    have hInt1 : IntervalIntegrable (fun t : ℝ =>
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) volume T0 ((T0 + Y) / 2) :=
      hcont.intervalIntegrable _ _
    have hInt2 : IntervalIntegrable (fun t : ℝ =>
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) volume ((T0 + Y) / 2) Y :=
      hcont.intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    simp only [hT0def, hYdef, hT2def] at hsplit hb1 hb2 ⊢
    rw [← hsplit]
    have hsum := add_le_add (le_trans hb1 hle1) (le_trans hb2 hle2)
    linarith
  · rw [not_le] at hTY
    have hYleT0 : Y ≤ T0 := hTY.le
    have hnonneg := integral52_nonneg ((rightInterval ε x).filter (fun m => m ≤ i))
      (fun m => (rawLower ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hYleT0
    simp only [hT0def, hYdef, hT2def] at hnonneg ⊢
    have hneg : (∫ t in Real.exp (Real.log x ^ (1 / 3 : ℝ))..x ^ (11 / 20 + ε),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      linarith
    linarith

end LeanLab.BHP1997.Fable1129M1Split
