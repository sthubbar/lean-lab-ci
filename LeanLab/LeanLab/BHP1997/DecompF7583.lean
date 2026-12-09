/-
Decomposition of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_mid_z_principal`
from `LeanLab.BHP1997.SPLIT_leaf_mean_square_mid_z` into six leaf steps and the
sorry-free assembly `leaf_mean_square_mid_z_principal_F7583`.

The principal-character short-interval mean-square estimate on medium windows
`(q * sieveQ ε x) / Y ≤ z ≤ 2 * q * sieveQ ε x / Y` for small moduli
`q ≤ (log x) ^ (4 * A)` splits along the three-part contour chain through
`DQLowerExceptionalMeanSquare.perronW` and `DQLowerExceptionalMeanSquare.perronH`:
1. `leaf_mid_z_window_inclusion_F7583`, PROVED: the medium window range sits inside
   the nonnegativity and full six-factor window range;
2. `leaf_mid_z_principal_regularity_F7583`, PROVED: interval integrability on
   `[Y / 2, 3 * Y]` for all three squared-norm pieces;
3. `leaf_mid_z_principal_three_split_F7583`, PROVED: the three-term mean-square
   triangle inequality for the principal character on `[Y / 2, 3 * Y]`;
4. `leaf_mid_z_principal_perron_F7583`, OPEN LEAF: the truncated Perron contour
   approximation for the principal character on medium windows;
5. `leaf_mid_z_principal_linear_F7583`, PROVED CONDITIONAL on `step_523`: the
   contour linearization replacing `perronW` by `z * perronH` on medium windows;
6. `leaf_mid_z_principal_centre_F7583`, OPEN LEAF: the constant-centre replacement
   comparing `z * perronH` with the window sum of `lowerV0 ω ε / log Y`.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_mid_z
import LeanLab.BHP1997.DQLowerExceptionalMeanSquareDecisions

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open MeasureTheory
open scoped BigOperators

/-- LEAF: Window range inclusion for medium windows. When `1 ≤ x`, `0 < ε`, and `z`
lies between `(q * sieveQ ε x) / x ^ (11 / 20 + ε)` and
`2 * q * sieveQ ε x / x ^ (11 / 20 + ε)`, the relative window width `z` is nonnegative
and lies inside the wider range from `(q * sieveQ ε x) / (6 * x ^ (11 / 20 + ε))` to
`6 * q * sieveQ ε x / x ^ (11 / 20 + ε)`. -/
theorem leaf_mid_z_window_inclusion_F7583 {ε x z : ℝ} {q : ℕ}
    (hx : 1 ≤ x) (hε : 0 < ε)
    (hz1 : (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z)
    (hz2 : z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    0 ≤ z ∧
    (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z ∧
    z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
  have hqQ : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) := mul_nonneg hq0 hQ0
  have hlo : (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
      (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    rw [div_le_div_iff₀ (by positivity) hY]
    nlinarith [hqQ, hY.le]
  have hhi : 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤
      6 * q * sieveQ ε x / x ^ (11 / 20 + ε) := by
    apply div_le_div_of_nonneg_right _ hY.le
    nlinarith [hqQ]
  exact ⟨le_trans (div_nonneg (by positivity) hY.le) hz1, le_trans hlo hz1, le_trans hz2 hhi⟩

/-- LEAF: Interval integrability on `[Y / 2, 3 * Y]` for the three principal-character
mean-square pieces: the short-interval sum minus the truncated Perron integral `perronW`,
the difference `perronW - z * perronH`, and `z * perronH` minus the window sum of the
constant centre `lowerV0 ω ε / log Y`. -/
theorem leaf_mid_z_principal_regularity_F7583 (ω : ℝ → ℝ) (ε : ℝ) :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, ∀ z : ℝ, 0 ≤ z →
      IntervalIntegrable (fun y =>
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          Thm2.delta (1 : DirichletCharacter ℂ q) *
            DQLowerExceptionalMeanSquare.perronW ω ε x q y z‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      IntervalIntegrable (fun y =>
        ‖DQLowerExceptionalMeanSquare.perronW ω ε x q y z -
          (z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      IntervalIntegrable (fun y =>
        ‖(z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y -
          ∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  intro x hx q z hz0
  refine ⟨?_, DQLowerExceptionalMeanSquare.leaf_regularity ω ε x hx q z hz0⟩
  unfold DQLowerExceptionalMeanSquare.perronW DQLowerExceptionalMeanSquare.lowerG
    DQLowerExceptionalMeanSquare.perronT0
  exact DQLeaf518Split.leaf_lemma29_integrable (lowerShortWeight ω ε) ε x hx q
    (1 : DirichletCharacter ℂ q) z hz0

/-- LEAF: Three-way mean-square decomposition for the principal character on `[Y / 2, 3 * Y]`.
When the three intermediate differences through `perronW` and `z * perronH` are interval
integrable, the mean square of the centred short-interval sum is at most three times the
sum of the three component mean squares. -/
theorem leaf_mid_z_principal_three_split_F7583 (ω : ℝ → ℝ) {ε x z : ℝ} (q : ℕ)
    (hx : 1 ≤ x) (hε : 0 < ε)
    (hint1 : IntervalIntegrable (fun y =>
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        Thm2.delta (1 : DirichletCharacter ℂ q) *
          DQLowerExceptionalMeanSquare.perronW ω ε x q y z‖ ^ 2) volume
      (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)))
    (hint2 : IntervalIntegrable (fun y =>
      ‖DQLowerExceptionalMeanSquare.perronW ω ε x q y z -
        (z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y‖ ^ 2) volume
      (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)))
    (hint3 : IntervalIntegrable (fun y =>
      ‖(z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y -
        ∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
      (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) :
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      3 * (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          Thm2.delta (1 : DirichletCharacter ℂ q) *
            DQLowerExceptionalMeanSquare.perronW ω ε x q y z‖ ^ 2) +
      3 * (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖DQLowerExceptionalMeanSquare.perronW ω ε x q y z -
          (z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y‖ ^ 2) +
      3 * (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y -
          ∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  simp only [LowerShortMeanSquare.window_sum_sub]
  have hmain := LowerShortMeanSquare.mean_square_three
    ({1} : Finset (DirichletCharacter ℂ q)) hab
    (fun χ y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))
    (fun y => DQLowerExceptionalMeanSquare.perronW ω ε x q y z)
    (fun y => (z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y)
    (fun y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
    (fun χ hχ => by
      rw [Finset.mem_singleton] at hχ
      subst hχ
      exact hint1) hint2 hint3
  simpa only [Finset.sum_singleton] using hmain

/-- LEAF: Truncated Perron approximation for the principal character on medium windows.
For moduli `q ≤ (log x) ^ (4 * A)` and window widths `z` between `(q * sieveQ ε x) / Y`
and `2 * q * sieveQ ε x / Y`, the mean square of the difference between the principal
character short-interval sum of `lowerShortWeight` and `Thm2.delta 1 * perronW` over
`[Y / 2, 3 * Y]` is bounded by `C * (q * sieveQ ε x) ^ 2 * Y * (log x) ^ (-A)`. -/
theorem leaf_mid_z_principal_perron_F7583 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
        z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            Thm2.delta (1 : DirichletCharacter ℂ q) *
              DQLowerExceptionalMeanSquare.perronW ω ε x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Contour linearization for the principal character on medium windows.
For window widths `z` between `(q * sieveQ ε x) / Y` and `2 * q * sieveQ ε x / Y`,
the mean square of `perronW ω ε x q y z - z * perronH ω ε x q y` over `[Y / 2, 3 * Y]`
is bounded by `C * (q * sieveQ ε x) ^ 2 * Y * (log x) ^ (-A)`. -/
theorem leaf_mid_z_principal_linear_F7583 (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
        z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖DQLowerExceptionalMeanSquare.perronW ω ε x q y z -
            (z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := DQLowerExceptionalMeanSquare.step_523 ω hω hz hε hε8 A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨_, hlo, hhi⟩ := leaf_mid_z_window_inclusion_F7583 hx1 hε hz1 hz2
  have hb := (hC x hxC q hq hqQ z hlo hhi).2
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  refine hb.trans ?_
  have hle : C ≤ max C 1 := le_max_left _ _
  calc C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
      = C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hle hR0
    _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

/-- LEAF: Constant-centre replacement for the principal character on medium windows.
For moduli `q ≤ (log x) ^ (4 * A)` and window widths `z` between `(q * sieveQ ε x) / Y`
and `2 * q * sieveQ ε x / Y`, the mean square of the difference between `z * perronH`
and the window sum of the constant density `lowerV0 ω ε / log Y` over `[Y / 2, 3 * Y]`
is bounded by `C * (q * sieveQ ε x) ^ 2 * Y * (log x) ^ (-A)`. -/
theorem leaf_mid_z_principal_centre_F7583 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
        z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(z : ℂ) * DQLowerExceptionalMeanSquare.perronH ω ε x q y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem `leaf_mean_square_mid_z_principal_F7583`, with its statement after the
name copied character for character from `leaf_mean_square_mid_z_principal`, proved from the
six leaves above with no `sorry`. -/
theorem leaf_mean_square_mid_z_principal_F7583 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z → z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) → ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) - Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := leaf_mid_z_principal_perron_F7583 h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ := leaf_mid_z_principal_linear_F7583 ω hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ := leaf_mid_z_principal_centre_F7583 h4 h9 ω hω hz hε hε8 A hA
  set K := max (max (max C1 C2) C3) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hC1K : C1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2K : C2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3K : C3 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨9 * K, fun x hx q hq hqQ hqL z hz1 hz2 => ?_⟩
  have hxK : K ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hz0, _, _⟩ := leaf_mid_z_window_inclusion_F7583 hx1 hε hz1 hz2
  obtain ⟨hint1, hint2, hint3⟩ := leaf_mid_z_principal_regularity_F7583 ω ε x hx1 q z hz0
  have hsplit := leaf_mid_z_principal_three_split_F7583 ω q hx1 hε hint1 hint2 hint3
  have hb1 := hC1 x (le_trans hC1K hxK) q hq hqQ hqL z hz1 hz2
  have hb2 := hC2 x (le_trans hC2K hxK) q hq hqQ z hz1 hz2
  have hb3 := hC3 x (le_trans hC3K hxK) q hq hqQ hqL z hz1 hz2
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hK9 : 3 * (C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) +
      3 * (C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) +
      3 * (C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      9 * K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have e : ∀ c : ℝ, c * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := fun c => by ring
    rw [e, e, e, e]
    have h1 := mul_le_mul_of_nonneg_right hC1K hR0
    have h2 := mul_le_mul_of_nonneg_right hC2K hR0
    have h3 := mul_le_mul_of_nonneg_right hC3K hR0
    nlinarith
  linarith [hsplit, hb1, hb2, hb3, hK9]

end LeanLab.BHP1997.LowerShortC165
