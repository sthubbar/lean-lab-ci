import LeanLab.Halupczok2012.U1439Thm2Reduction

/-!
# P0077 Halupczok 2012, Theorem 2 split into leaves, FREE-nv-1 task6417

AI-written Lean code, model nvidia/mistralai/mistral-large-4-1t-a52b, 2026-12-05.
Checked only by the Lean kernel. Binary Goldbach is OPEN; ternary Goldbach is a
theorem, Helfgott 2013.

The assembly `theorem_2_F6417` proves `Theorem2` from the leaves with no sorry,
via the existing reduction `theorem2_of_inputs`.
-/

open Finset
open scoped Classical

namespace LeanLab.Halupczok2012

/-- LEAF: Step 1 of the argument for Theorem 2, the substitution `2 k1 = n - p1`:
the ternary sum over `p1 + p2 + p3 = n` with `p1` in the progression equals the sum
over `p1` in the progression of `log p1` times the binary sum for `n - p1`.
Proved from the existing identity `ternSum_eq`. -/
theorem leaf_substitution_step (n : ℕ) (X1 Y1 X2 Y2 : ℝ) (q : ℕ) (a : ℤ) :
    ternSum n X1 Y1 X2 Y2 q a =
      ∑ p ∈ P1 n X1 Y1 q a, Real.log p * binSum X2 Y2 (n - p) :=
  ternSum_eq n X1 Y1 X2 Y2 q a

/-- LEAF: Step 2 of the argument for Theorem 2, the binary part: assuming the mean
square input `Theorem5`, the sum over `q` up to `Q` of the absolute value of
`∑_{p1 ≡ a (q)} log p1 (binSum (n - p1) - S (n - p1) Y2)` is at most
`C * Y1 * Y2 * (log Y2) ^ (-A)` under `Thm2Hyp`. Proved from the existing
`binaryPart`; the divisor-moment and Cauchy-Schwarz step needs no large sieve input
because `Q^2 ≪ Y1` follows from `Q ≪ Y1 X1^{-1/2} (log Y2)^{-B}`. -/
theorem leaf_binary_part_bound (h5 : Theorem5) :
    ∀ A ε ε1 ε2 : ℝ, 0 < A → 0 < ε → 0 < ε1 → 0 < ε2 →
    ∀ B : ℝ, 0 < B → ∀ c : Fin 7 → ℝ, (∀ i, 0 < c i) → ∀ a : ℤ, ∃ C Y0 : ℝ,
    ∀ (n : ℕ) (X1 Y1 X2 Y2 Q : ℝ), Y0 ≤ Y1 → Y0 ≤ Y2 → Thm2Hyp ε ε1 ε2 B c n X1 Y1 X2 Y2 Q →
      ∑ q ∈ Icc 1 ⌊Q⌋₊, |binPart n X1 Y1 X2 Y2 q a| ≤ C * Y1 * Y2 * Real.log Y2 ^ (-A) :=
  binaryPart h5

/-- LEAF: Step 2 input of the argument for Theorem 2, the mean square estimate for
binary Goldbach sums in short intervals: under `Y^(1/3+ε) ≪ R ≪ Y ≍ 2X1 - X2 - Y ≥ 0`,
`R ≤ X1`, `X2^(7/12+ε2) ≪ Y ≤ X2`, the sum over `k ∈ [X1, X1+R]` of the square of
`binSum X2 Y (2k) - S (2k) Y` is at most `C R Y^2 (log Y)^(-A)`. This is the
Perelli-Pintz type mean square that the binary part consumes. Open. -/
theorem leaf_mean_square_input : Theorem5 := by sorry

/-- LEAF: Step 3 input of the argument for Theorem 2, the main term mean value:
under `Thm2Hyp` and `Q ≪ Y1^(3/2) (n - X1)^(-1/2)`, the sum over coprime `q ≤ Q` of
`|∑_{p1 ≡ a (q)} log p1 S (n - p1) - T n q a Y1|` is at most `C Y1 (log Y2)^(-A)`.
This is the step the argument derives from the short-interval Bombieri-Vinogradov
estimate together with the truncation of the singular series, the Chinese remainder
theorem and the Euler product of `T`. Open. -/
theorem leaf_main_term_input : MainTermMV := by sorry

/-- The assembly of Theorem 2 from the leaves: the binary part bound follows from the
mean square input, and the full deviation splits into the binary part plus the main
term mean value, so `theorem2_of_inputs` closes the target from the two open leaves. -/
theorem theorem_2_F6417 : Theorem2 :=
  theorem2_of_inputs leaf_mean_square_input leaf_main_term_input

end LeanLab.Halupczok2012
