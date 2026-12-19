/-
Split of `LEAF_g_piece_window_off_diagonal_bound` in
`LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_integral_bound` into five leaves.

The target bounds the ordered unequal-index correlation sum of the moving window
`u <= m <= u + u z` over the right interval `(x^(11/20+ε), 2 x^(11/20+ε)]`, after
subtracting the diagonal square-norm mass, by the first-power window factor times
the length of the integration range minus that diagonal mass.

The cut separates the elementary measure-theoretic skeleton from the window
square-integral estimate. The first leaf expands the squared norm of a finite
moving-window sum pointwise into its diagonal square-norm mass and the ordered
unequal-index correlation terms. The second and third leaves move the finite
sums through the interval integral, one for the diagonal sum and one for the
ordered unequal-index double sum. The fourth and fifth leaves bound the square
integral of the moving window sum on the lower and upper halves of the
integration range, each by the first-power window factor times the length of
that half; adding the two half bounds recovers the full integration length.
The assembly below uses only these five leaves and never invokes the target.
-/
import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_integral_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF 1 of 5. Step: pointwise expansion of the squared norm of the moving
window sum into its diagonal square-norm mass and the ordered unequal-index
correlation terms, for an arbitrary finite index set and coefficient family. -/
theorem LEAF_g_piece_window_norm_sq_expansion
    (S : Finset ℕ) (c : ℕ → ℂ) (z u : ℝ) :
    ‖∑ m ∈ S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2 =
      (∑ m ∈ S, if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  sorry

/-- LEAF 2 of 5. Step: interchange the interval integral with the finite sum of
pointwise diagonal square-norm terms, for an arbitrary finite index set and
coefficient family. -/
theorem LEAF_g_piece_window_diagonal_integral_interchange
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ∑ m ∈ S,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) =
      ∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0 := by
  sorry

/-- LEAF 3 of 5. Step: interchange the interval integral with the double finite
sum of ordered unequal-index correlation terms, for an arbitrary finite index
set and coefficient family. -/
theorem LEAF_g_piece_window_off_diagonal_integral_interchange
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0) =
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in A..B,
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  sorry

/-- LEAF 4 of 5. Step: on the lower half of the integration range, the square
integral of the moving window sum is bounded by the first-power window factor
times the length of that half. -/
theorem LEAF_g_piece_window_square_bound_lower
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    ∫ u in (x ^ (11 / 20 + ε) / 2)..(x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
      ≤ (y * z + 1) * (x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
  sorry

/-- LEAF 5 of 5. Step: on the upper half of the integration range, the square
integral of the moving window sum is bounded by the first-power window factor
times the length of that half. -/
theorem LEAF_g_piece_window_square_bound_upper
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    ∫ u in (x ^ (11 / 20 + ε))..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
      ≤ (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε)) := by
  sorry

/-- A constant on a measurable moving-window predicate is interval integrable. -/
private lemma window_ite_intervalIntegrable {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {u | P u}) (r A B : ℝ) :
    IntervalIntegrable (fun u => if P u then r else 0) volume A B := by
  have hmeas : Measurable (fun u => if P u then r else 0) :=
    Measurable.ite hP measurable_const measurable_const
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable ‖r‖
    (Filter.Eventually.of_forall fun u => ?_)
  split_ifs <;> simp

/-- The squared norm of a moving-window sum of a finite coefficient family
expands into the diagonal mass plus the ordered unequal-index correlations, and
both finite sums interchange with the interval integral. -/
private lemma window_integral_identity (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ‖∑ m ∈ S.filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      (∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in A..B,
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  classical
  let P : ℝ → ℕ → Prop := fun u m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  have hP (m : ℕ) : MeasurableSet {u : ℝ | P u m} := by
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z)))
  have hPand (m n : ℕ) : MeasurableSet {u : ℝ | P u m ∧ P u n} := by
    change MeasurableSet ({u : ℝ | P u m} ∩ {u : ℝ | P u n})
    exact (hP m).inter (hP n)
  have hDi (m : ℕ) : IntervalIntegrable
      (fun u => if P u m then ‖c m‖ ^ 2 else 0) volume A B :=
    window_ite_intervalIntegrable (hP m) _ _ _
  have hOi (m n : ℕ) : IntervalIntegrable (fun u =>
      if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B :=
    window_ite_intervalIntegrable (hPand m n) _ _ _
  have hOs (m : ℕ) : IntervalIntegrable (fun u =>
      ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B := by
    have h := IntervalIntegrable.sum (S.filter (fun n : ℕ => n ≠ m))
      (fun n _ => hOi m n)
    simpa only [Finset.sum_fn] using h
  have hD : IntervalIntegrable
      (fun u => ∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) volume A B := by
    have h := IntervalIntegrable.sum S (fun m _ => hDi m)
    simpa only [Finset.sum_fn] using h
  have hO : IntervalIntegrable (fun u =>
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B := by
    have h := IntervalIntegrable.sum S (fun m _ => hOs m)
    simpa only [Finset.sum_fn] using h
  change (∫ u in A..B, ‖∑ m ∈ S.filter (P u), c m‖ ^ 2) = _
  calc
    (∫ u in A..B, ‖∑ m ∈ S.filter (P u), c m‖ ^ 2) =
        ∫ u in A..B, ((∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) +
          ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
            if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact LEAF_g_piece_window_norm_sq_expansion S c z u
    _ = (∫ u in A..B, ∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) +
        ∫ u in A..B, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 :=
      intervalIntegral.integral_add hD hO
    _ = (∑ m ∈ S, ∫ u in A..B, if P u m then ‖c m‖ ^ 2 else 0) +
        ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in A..B,
          if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 := by
      rw [LEAF_g_piece_window_diagonal_integral_interchange S c z A B,
        LEAF_g_piece_window_off_diagonal_integral_interchange S c z A B]

/-- The target statement, assembled from the five leaves with no sorry. The
pointwise expansion and the two finite-sum integral interchanges identify the
off-diagonal sum plus the diagonal mass with the square integral of the window
sum; the two half-range leaves bound that square integral on the two halves of
the integration range, and adding them gives the full range. No step uses the
target theorem. -/
theorem LEAF_g_piece_window_off_diagonal_bound_split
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
  let c : ℕ → ℂ := fun m =>
    ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)
  have hId := window_integral_identity (rightInterval ε x) c z
    (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))
  have hlow := LEAF_g_piece_window_square_bound_lower
    ε hε hε8 hx hq hqQ hχ hy hz hz1 hz2
  have hup := LEAF_g_piece_window_square_bound_upper
    ε hε hε8 hx hq hqQ hχ hy hz hz1 hz2
  have hsplit : (∫ u in (x ^ (11 / 20 + ε) / 2)..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) +
      (∫ u in (x ^ (11 / 20 + ε))..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      (∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (upslack_window_integrable (rightInterval ε x) c z
        (x ^ (11 / 20 + ε) / 2) (x ^ (11 / 20 + ε)))
      (upslack_window_integrable (rightInterval ε x) c z
        (x ^ (11 / 20 + ε)) (3 * x ^ (11 / 20 + ε)))
  have hle : (∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2)
      ≤ (y * z + 1) *
          (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
    rw [← hsplit]
    calc (∫ u in (x ^ (11 / 20 + ε) / 2)..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) +
        (∫ u in (x ^ (11 / 20 + ε))..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2)
        ≤ (y * z + 1) * (x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) +
          (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε)) :=
        add_le_add hlow hup
      _ = (y * z + 1) *
          (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by ring
  linarith [hId, hle]

end LeanLab.BHP1997.DecompC165d
