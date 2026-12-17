import LeanLab.BHP1997.DecompF9994

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Expand the squared norm of the finite window sum and integrate term by term.
The diagonal consists of equal-index terms, while the second sum ranges over ordered
pairs of distinct indices. This is an identity for every finite coefficient family. -/
theorem LEAF_g_piece_window_integral_diagonal_identity
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ‖∑ m ∈ S.filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      (∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in A..B,
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  sorry

/-- LEAF Bound the ordered unequal-index character correlations after removing the
diagonal mass. The remaining slack is the requested first-power window factor times
the integration length, less that diagonal mass. -/
theorem LEAF_g_piece_window_off_diagonal_bound
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    (∑ m ∈ rightInterval ε x, ∑ n ∈ (rightInterval ε x).filter (fun n : ℕ => n ≠ m),
        ∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
              (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
            ((((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)) *
              (starRingEnd ℂ)
                (((upperG ε (x ^ (11 / 20 + ε)) n : ℝ) : ℂ) * χ (n : ZMod q))).re
          else 0) ≤
      (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) -
        ∑ m ∈ rightInterval ε x, ∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then
            ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
          else 0 := by
  sorry

/-- The window estimate assembled from its diagonal identity and the unequal-index
correlation bound. -/
theorem LEAF_g_piece_window_integral_bound_split
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
      ≤ (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
  have h_identity := LEAF_g_piece_window_integral_diagonal_identity
    (rightInterval ε x)
    (fun m => ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q))
    z (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))
  have h_off_diagonal := LEAF_g_piece_window_off_diagonal_bound
    ε hε hε8 hx hq hqQ hχ hy hz hz1 hz2
  linarith

end LeanLab.BHP1997.DecompC165d
