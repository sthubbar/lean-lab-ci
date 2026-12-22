import Mathlib.Order.Interval.Set.Union
import LeanLab.BHP1997.UpperDeletedCutoff
import LeanLab.BHP1997.UpperRawExplicitProfile

/-!
P0069 page 53. A rational lower sum bounds the signed change of the deleted
Buchstab integral on the old active region. The moving cutoff contributes
separately. The resulting increase of the raw profile rules out its exact
left endpoint density for an eventual majorant satisfying display 1.8.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open LeanLab.ChenDoubleSieve.Wu04Functional
open MeasureTheory Decomp132 DecompC165b

/-- Page 53. Numerators of the 96-panel subdivision of the deleted integral box.
The common denominator is 1200000. -/
private def slopeGridPoint (i : ℕ) : ℕ := 149988 + 1758 * i

/-- A possible Lemma 33 covering pair over a rational cell. The enlarged
integer cutoffs hold for the full allowed range of epsilon. -/
private def slopeGridPossible (m M n N : ℕ) : Bool :=
  decide (n ≤ M ∧ m ≤ 600000 ∧ n ≤ 272652 ∧
    ((2 * n ≤ M + 149976 ∧ m ≤ 272652) ∨
     (2400000 ≤ 4 * M + 3 * N + 149976 ∧ 4 * m + 3 * n ≤ 2549976) ∨
     (2400000 ≤ 4 * M + N + 149976 ∧ 4 * m + n ≤ 2549976)))

/-- The twelve groupings from the deleted integral tested for possible coverage. -/
private def slopeGridPossiblyCovered (a A b B c C : ℕ) : Bool :=
  slopeGridPossible a A b B || slopeGridPossible b B a A ||
  slopeGridPossible a A c C || slopeGridPossible c C a A ||
  slopeGridPossible b B c C || slopeGridPossible c C b B ||
  slopeGridPossible (a + b) (A + B) c C || slopeGridPossible c C (a + b) (A + B) ||
  slopeGridPossible (a + c) (A + C) b B || slopeGridPossible b B (a + c) (A + C) ||
  slopeGridPossible (b + c) (B + C) a A || slopeGridPossible a A (b + c) (B + C)

/-- Signed integer envelopes for the active deleted density over the 96-panel
grid. Each unit of weight is one hundredth in the slope. -/
private def slopeGridWeight (i j k : ℕ) : ℤ :=
  let a := slopeGridPoint i
  let b := slopeGridPoint j
  let c := slopeGridPoint k
  let A := slopeGridPoint (i + 1)
  let B := slopeGridPoint (j + 1)
  let C := slopeGridPoint (k + 1)
  let scale := 100 * 1200000 ^ 5
  let residual := 1200000 - (A + B + C)
  let argUpper := 1200120 - (a + b + c)
  let argPredUpper := 1200120 - (a + b + 2 * c)
  let minArg := max (2 * C) residual
  if 1200000 < a + b + 2 * c then 0
  else if upperGridCovered (a / 3) (upperGridCeil A 3) (b / 3)
      (upperGridCeil B 3) (c / 3) (upperGridCeil C 3) then 0
  else if j < i ∧ k < j ∧ 150000 ≤ c ∧ A ≤ 318744 ∧ A + B + 3 * C ≤ 1200000 ∧ 1200120 ≤ a + b + 4 * c ∧
      567144 * argPredUpper ≤ 1000000 * c ∧
      slopeGridPossiblyCovered a A b B c C = false then
    Int.ofNat (((1000000 * c - 567144 * argPredUpper) * c * scale) /
      (1000000 * argPredUpper * argUpper * A * B * C^3))
  else
    let reciprocalLoss := if 1200000 ≤ A + B + 3 * C then
      upperGridCeil scale (a * b * c * (max c residual)^2)
      else 0
    let delayLoss := if 1200120 ≤ a + b + 4 * c then
      upperGridCeil ((567144 * argPredUpper - 1000000 * c) * C * scale)
        (1000000 * argPredUpper * minArg * a * b * c^3)
      else upperGridCeil (67144 * C * scale) (1000000 * minArg * a * b * c^3)
    Int.negOfNat (max reciprocalLoss delayLoss)

private def slopeGridRow (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1), slopeGridWeight i j k

private def slopeGridExpected : List ℤ :=
  [
    -44847, -131559, -257363, -247530, -403785, -388710, -571023, -550191,
    -754801, -727879, -951565, -918377, -1158364, -1118864, -1372763, -1326987,
    -1592754, -1540818, -1816690, -1758747, -2043214, -1979473, -2271222, -2201927,
    -2499845, -2425245, -2728376, -2648753, -2956265, -2870023, -3171493, -3058543,
    -3280163, -3013741, -3069401, -2592111, -2439703, -1821609, -1631298, -1140899,
    -989776, -621241, -509014, -261026, -186837, -55376, -18546, 0,
    46530, 279455, 743766, 1234353, 1463211, 1838376, 2105781, 2238297,
    1843000, 1857413, 2582434, 3401319, 3222416, 3479481, 3453946, 3500107,
    3167285, 3225394, 3016042, 2863859, 2322444, 894821, 3294872, 2851924,
    2232533, 1530960, 775168, -62697, -1258599, -3900126, -8048778, -13684108,
    -20857946, -29083899, -37613990, -45989061, -53821119, -61537317, -69058912, -76216505,
    -83193476, -89921482, -96311459, -102534839, -108464576, -114144261, -119933196, -143158302
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slope_grid_row_eq (i : ℕ) (hi : i < 96) :
    slopeGridRow i = slopeGridExpected[i]! := by
  interval_cases i <;> decide +kernel

/-- Page 53. The rational lower sum for the slope of the old active region is
strictly greater than minus 0.041. -/
theorem upper_deleted_slope_grid_total :
    (-41 / 1000 : ℝ) < ((∑ i ∈ Finset.range 96, slopeGridRow i : ℤ) : ℝ) /
      100 * (1758 / 1200000 : ℝ) ^ 3 := by
  have hsum : (∑ i ∈ Finset.range 96, slopeGridRow i) = -1289448198 := by
    calc
      _ = ∑ i ∈ Finset.range 96, slopeGridExpected[i]! :=
        Finset.sum_congr rfl (fun i hi => slope_grid_row_eq i (Finset.mem_range.mp hi))
      _ = _ := by decide +kernel
  rw [hsum]
  norm_num

/-- A covered pair passes the enlarged integer test on every cell containing it. -/
private theorem slope_grid_possible_sound {ε x y : ℝ} (hε : 0 ≤ ε)
    {m M n N : ℕ}
    (hx : x ∈ Set.Icc ((m : ℝ) / 1200000) ((M : ℝ) / 1200000))
    (hy : y ∈ Set.Icc ((n : ℝ) / 1200000) ((N : ℝ) / 1200000))
    (hc : upperPairRegion ε x y) : slopeGridPossible m M n N = true := by
  simp only [slopeGridPossible, decide_eq_true_eq]
  rcases hc with ⟨hyx, hxhalf, _, hycut, hR | hP | hP⟩
  all_goals
    have hnm : n ≤ M := by exact_mod_cast (by linarith only [hy.1, hx.2, hyx] : (n : ℝ) ≤ M)
    have hm : m ≤ 600000 := by
      exact_mod_cast (by linarith only [hx.1, hxhalf] : (m : ℝ) ≤ 600000)
    have hn : n ≤ 272652 := by
      exact_mod_cast (by linarith only [hy.1, hycut, hε] : (n : ℝ) ≤ 272652)
    refine ⟨hnm, hm, hn, ?_⟩
  · refine Or.inl ⟨?_, ?_⟩
    · exact_mod_cast (by linarith only [hy.1, hx.2, hR.1, hε] :
          2 * (n : ℝ) ≤ M + 149976)
    · exact_mod_cast (by linarith only [hx.1, hR.2, hε] : (m : ℝ) ≤ 272652)
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · exact_mod_cast (by linarith only [hx.2, hy.2, (abs_le.mp hP).1, hε] :
          (2400000 : ℝ) ≤ 4 * M + 3 * N + 149976)
    · exact_mod_cast (by linarith only [hx.1, hy.1, (abs_le.mp hP).2, hε] :
          4 * (m : ℝ) + 3 * n ≤ 2549976)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · exact_mod_cast (by linarith only [hx.2, hy.2, (abs_le.mp hP).1, hε] :
          (2400000 : ℝ) ≤ 4 * M + N + 149976)
    · exact_mod_cast (by linarith only [hx.1, hy.1, (abs_le.mp hP).2, hε] :
          4 * (m : ℝ) + n ≤ 2549976)

/-- The enlarged cell tests include all twelve pair groupings of page 53. -/
private theorem slope_grid_possibly_covered_sound {ε x y z : ℝ} (hε : 0 ≤ ε)
    {a A b B c C : ℕ}
    (hx : x ∈ Set.Icc ((a : ℝ) / 1200000) ((A : ℝ) / 1200000))
    (hy : y ∈ Set.Icc ((b : ℝ) / 1200000) ((B : ℝ) / 1200000))
    (hz : z ∈ Set.Icc ((c : ℝ) / 1200000) ((C : ℝ) / 1200000))
    (h : upperPrimeCovered ε x y z) : slopeGridPossiblyCovered a A b B c C = true := by
  have hsum {p q : ℝ} {l L r R : ℕ}
      (hp : p ∈ Set.Icc ((l : ℝ) / 1200000) ((L : ℝ) / 1200000))
      (hq : q ∈ Set.Icc ((r : ℝ) / 1200000) ((R : ℝ) / 1200000)) :
      p + q ∈ Set.Icc (((l + r : ℕ) : ℝ) / 1200000)
        (((L + R : ℕ) : ℝ) / 1200000) := by
    constructor <;> push_cast <;> linarith only [hp.1, hp.2, hq.1, hq.2]
  simp only [slopeGridPossiblyCovered, Bool.or_eq_true, or_assoc]
  unfold upperPrimeCovered at h
  exact h.imp (slope_grid_possible_sound hε hx hy) (fun h =>
    h.imp (slope_grid_possible_sound hε hy hx) (fun h =>
    h.imp (slope_grid_possible_sound hε hx hz) (fun h =>
    h.imp (slope_grid_possible_sound hε hz hx) (fun h =>
    h.imp (slope_grid_possible_sound hε hy hz) (fun h =>
    h.imp (slope_grid_possible_sound hε hz hy) (fun h =>
    h.imp (slope_grid_possible_sound hε (hsum hx hy) hz) (fun h =>
    h.imp (slope_grid_possible_sound hε hz (hsum hx hy)) (fun h =>
    h.imp (slope_grid_possible_sound hε (hsum hx hz) hy) (fun h =>
    h.imp (slope_grid_possible_sound hε hy (hsum hx hz)) (fun h =>
    h.imp (slope_grid_possible_sound hε (hsum hy hz) hx)
      (slope_grid_possible_sound hε hx (hsum hy hz))))))))))))

/-- The original page 53 grid coverage test applies to a finer cell after
rounding outwards to the original integer lattice. -/
private theorem slope_grid_covered_sound {ε x y z : ℝ} (hε : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) {a A b B c C : ℕ}
    (hx : x ∈ Set.Icc ((a : ℝ) / 1200000) ((A : ℝ) / 1200000))
    (hy : y ∈ Set.Icc ((b : ℝ) / 1200000) ((B : ℝ) / 1200000))
    (hz : z ∈ Set.Icc ((c : ℝ) / 1200000) ((C : ℝ) / 1200000))
    (hca : upperC1 ε ≤ x) (hcb : upperC1 ε ≤ y) (hcc : upperC1 ε ≤ z)
    (h : upperGridCovered (a / 3) (upperGridCeil A 3) (b / 3)
      (upperGridCeil B 3) (c / 3) (upperGridCeil C 3) = true) :
    upperPrimeCovered ε x y z := by
  have hround {u : ℝ} {n N : ℕ}
      (hu : u ∈ Set.Icc ((n : ℝ) / 1200000) ((N : ℝ) / 1200000)) :
      u ∈ Set.Icc (((n / 3 : ℕ) : ℝ) / 400000)
        ((upperGridCeil N 3 : ℝ) / 400000) := by
    have hlow : ((n / 3 : ℕ) : ℝ) * 3 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3
    have hup : (N : ℝ) / 3 ≤ upperGridCeil N 3 := by
      exact upper_grid_ceil_bound (by decide : 0 < (3 : ℕ))
    constructor
    · linarith only [hlow, hu.1]
    · linarith only [hup, hu.2]
  exact upper_grid_covered_sound hε hε8 (hround hx) (hround hy) (hround hz) hca hcb hcc h

/-- The positive delay estimate on a cell uses the largest argument in the
denominator and the smallest value of the delayed reciprocal. -/
private theorem slope_delay_pos {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {u v R : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ R) (hR : R ≤ 3)
    (hd : 0 ≤ 1 / (R - 1) - (567144 / 1000000 : ℝ)) :
    (1 / (R - 1) - (567144 / 1000000 : ℝ)) / R * (v - u) ≤ ω v - ω u := by
  have h := upper_buchstab_increment_two_three hω (l := u) hu le_rfl huv hv hR
  dsimp only at h
  rw [min_eq_right (div_le_div_of_nonneg_left hd (by linarith) (huv.trans hv))] at h
  exact h

/-- The negative delay estimate on a cell uses its lower argument bound. -/
private theorem slope_delay_neg {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {L u v R : ℝ} (hL : 2 ≤ L) (hLu : L ≤ u) (huv : u ≤ v) (hv : v ≤ R) (hR : R ≤ 3) :
    -(max 0 ((567144 / 1000000 : ℝ) - 1 / (R - 1))) / L * (v - u) ≤
      ω v - ω u := by
  let d := 1 / (R - 1) - (567144 / 1000000 : ℝ)
  have h := upper_buchstab_increment_two_three hω hL hLu huv hv hR
  change min (d / L) (d / R) * (v - u) ≤ _ at h
  have hF : -(max 0 ((567144 / 1000000 : ℝ) - 1 / (R - 1))) = min 0 d := by
    by_cases hd : 0 ≤ d
    · rw [max_eq_left (by dsimp [d] at hd; linarith only [hd]), min_eq_left hd, neg_zero]
    · have hd' : d ≤ 0 := le_of_not_ge hd
      rw [max_eq_right (by dsimp [d] at hd'; linarith only [hd']), min_eq_right hd']
      dsimp [d]
      ring
  rw [hF]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr huv)) h
  have hL0 : 0 < L := by linarith
  have hLR := hLu.trans (huv.trans hv)
  refine le_min (div_le_div_of_nonneg_right (min_le_right _ _) hL0.le) ?_
  calc
    _ ≤ min 0 d / R := by
      have h' := div_le_div_of_nonneg_left (a := -min 0 d)
        (neg_nonneg.mpr (min_le_left _ _)) hL0 hLR
      simpa only [neg_div, neg_neg] using neg_le_neg h'
    _ ≤ _ := div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)

/-- A Buchstab slope bound transfers to the active deleted integrand after
division by the three prime exponents and two further powers of the third. -/
private theorem slope_integrand_from_buchstab {ω : ℝ → ℝ} {ε s x y z d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 1 ≤ s)
    (hbox : upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
      ¬ upperPrimeCovered ε x y z)
    (hu : 1 ≤ (1 - x - y - z) / z)
    (hb : d * ((s - x - y - z) / z - (1 - x - y - z) / z) ≤
      ω ((s - x - y - z) / z) - ω ((1 - x - y - z) / z)) :
    d / (x * y * z ^ 3) * (s - 1) ≤
      upperDeletedProfileIntegrand ω ε s x y z - upperDeletedProfileIntegrand ω ε 1 x y z := by
  have hv : 1 ≤ (s - x - y - z) / z :=
    hu.trans (div_le_div_of_nonneg_right (by linarith only [hs]) hz.le)
  unfold upperC1 upperC4 at hbox
  unfold upperDeletedProfileIntegrand
  rw [ite_eq_left hbox, ite_eq_left hbox, ite_eq_right hv.not_gt,
    ite_eq_right hu.not_gt, ← sub_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hb (by positivity))
  field_simp <;> ring

/-- Buchstab arguments over a rational cell are bounded by evaluating the
affine numerator and the positive denominator at opposite corners. -/
private theorem slope_cell_arguments {a A b B c C x y z s : ℝ}
    (hc : 0 < c) (hx : x ∈ Set.Icc a A) (hy : y ∈ Set.Icc b B)
    (hz : z ∈ Set.Icc c C) (hs : s ≤ 10001 / 10000) (hr : 0 ≤ 1 - A - B - C) :
    (1 - A - B - C) / C ≤ (1 - x - y - z) / z ∧
      (s - x - y - z) / z ≤ (10001 / 10000 - a - b - c) / c := by
  have hz0 := hc.trans_le hz.1
  have hC0 := hz0.trans_le hz.2
  constructor
  · calc
      _ ≤ (1 - A - B - C) / z := div_le_div_of_nonneg_left hr hz0 hz.2
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx.2, hy.2, hz.2]) hz0.le
  · have htop : 0 ≤ 10001 / 10000 - a - b - c := by
      linarith only [hr, hx.1.trans hx.2, hy.1.trans hy.2, hz.1.trans hz.2]
    calc
      _ ≤ (10001 / 10000 - a - b - c) / z :=
        div_le_div_of_nonneg_right (by linarith only [hs, hx.1, hy.1, hz.1]) hz0.le
      _ ≤ _ := div_le_div_of_nonneg_left htop hc hz.1

/-- A positive lower slope for a cell contained in the delayed Buchstab branch
and entirely outside the covered region. -/
private theorem slope_cell_positive {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε s a A b B c C x y z : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x ∈ Set.Icc a A) (hy : y ∈ Set.Icc b B) (hz : z ∈ Set.Icc c C)
    (hbox : upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
      ¬ upperPrimeCovered ε x y z)
    (h2 : 2 ≤ (1 - A - B - C) / C)
    (h3 : (10001 / 10000 - a - b - c) / c ≤ 3)
    (hd : 0 ≤ 1 / ((10001 / 10000 - a - b - c) / c - 1) - 567144 / 1000000) :
    let R := (10001 / 10000 - a - b - c) / c
    ((1 / (R - 1) - 567144 / 1000000) / (R * A * B * C ^ 3)) * (s - 1) ≤
      upperDeletedProfileIntegrand ω ε s x y z - upperDeletedProfileIntegrand ω ε 1 x y z := by
  have hx0 := ha.trans_le hx.1
  have hy0 := hb.trans_le hy.1
  have hz0 := hc.trans_le hz.1
  have hA0 := hx0.trans_le hx.2
  have hB0 := hy0.trans_le hy.2
  have hC0 := hz0.trans_le hz.2
  have hr := (le_div_iff₀ hC0).mp h2
  have hargs := slope_cell_arguments hc hx hy hz hs.2 (by linarith only [hr, hC0])
  let u := (1 - x - y - z) / z
  let v := (s - x - y - z) / z
  let R := (10001 / 10000 - a - b - c) / c
  let d := 1 / (R - 1) - (567144 / 1000000 : ℝ)
  have hu : 2 ≤ u := h2.trans hargs.1
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith only [hs.1]) hz0.le
  have hR0 : 0 < R := by linarith only [hu.trans (huv.trans hargs.2)]
  have hw : d / R * (v - u) ≤ ω v - ω u := slope_delay_pos hω hu huv hargs.2 h3 hd
  have h := slope_integrand_from_buchstab hx0 hy0 hz0 hs.1 hbox (by linarith only [hu]) hw
  have hh : R * (x * y * z ^ 3) ≤ R * (A * B * C ^ 3) := by gcongr <;> first | positivity | exact hx.2 | exact hy.2 | exact hz.2
  change (d / (R * A * B * C ^ 3)) * (s - 1) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs.1)) h
  rw [div_div, show R * A * B * C ^ 3 = R * (A * B * C ^ 3) by ring]
  exact div_le_div_of_nonneg_left hd (by positivity) hh

/-- A lower slope on an old active cell from the reciprocal and the two
delay envelopes. Each denominator uses the whole-cell lower bounds. -/
private theorem slope_cell_lower {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε s a A b B c C x y z : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x ∈ Set.Icc a A) (hy : y ∈ Set.Icc b B) (hz : z ∈ Set.Icc c C)
    (hr : 0 ≤ 1 - A - B - C)
    (hbox : upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
      ¬ upperPrimeCovered ε x y z)
    (hu : 1 ≤ (1 - x - y - z) / z) :
    let l := (1 - A - B - C) / C
    let L := max 2 l
    let R := (10001 / 10000 - a - b - c) / c
    let reciprocal := if l ≤ 2 then 1 / (a * b * c * max c (1 - A - B - C) ^ 2) else 0
    let del := (if R ≤ 3 then max 0 ((567144 / 1000000 : ℝ) - 1 / (R - 1))
      else (67144 / 1000000 : ℝ)) / (L * a * b * c ^ 3)
    Neg.neg (max reciprocal del) * (s - 1) ≤
      upperDeletedProfileIntegrand ω ε s x y z - upperDeletedProfileIntegrand ω ε 1 x y z := by
  let u := (1 - x - y - z) / z
  let v := (s - x - y - z) / z
  let l := (1 - A - B - C) / C
  let L := max 2 l
  let R := (10001 / 10000 - a - b - c) / c
  let reciprocal := if l ≤ 2 then 1 / (a * b * c * max c (1 - A - B - C) ^ 2) else 0
  let d := if R ≤ 3 then max 0 ((567144 / 1000000 : ℝ) - 1 / (R - 1))
    else (67144 / 1000000 : ℝ)
  let del := d / (L * a * b * c ^ 3)
  change -max reciprocal del * (s - 1) ≤ _
  have hx0 := ha.trans_le hx.1
  have hy0 := hb.trans_le hy.1
  have hz0 := hc.trans_le hz.1
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith only [hs.1]) hz0.le
  have hd : 0 ≤ d := by
    dsimp only [d]
    split_ifs
    · exact le_max_left _ _
    · norm_num
  have hargs := slope_cell_arguments hc hx hy hz hs.2 hr
  rcases le_total u 2 with h2 | h2
  · have hl2 : l ≤ 2 := hargs.1.trans h2
    have h := upper_deleted_reciprocal_loss hω hε hε8 hs.1 hbox.1 hbox.2.1
      hbox.2.2.1 hbox.2.2.2.1 hu h2
    have hrest : z ≤ 1 - x - y - z := by
      have hh := (le_div_iff₀ hz0).mp hu
      linarith only [hh]
    have hmax : max c (1 - A - B - C) ≤ 1 - x - y - z :=
      max_le (hz.1.trans hrest) (by linarith only [hx.2, hy.2, hz.2])
    have hd : a * b * c * max c (1 - A - B - C) ^ 2 ≤
        x * y * z * (1 - x - y - z)^2 := by gcongr <;> first | positivity | exact hx.1 | exact hy.1 | exact hz.1 | exact hmax
    calc
      _ ≤ -reciprocal * (s - 1) := mul_le_mul_of_nonneg_right
        (neg_le_neg (le_max_left _ _)) (sub_nonneg.mpr hs.1)
      _ ≤ _ := by
        apply le_trans _ h
        dsimp only [reciprocal]
        rw [ite_eq_left hl2]
        have hr0 : 0 < max c (1 - A - B - C) := hc.trans_le (le_max_left _ _)
        have hm := div_le_div_of_nonneg_left (sub_nonneg.mpr hs.1) (by positivity) hd
        rw [neg_div]
        convert neg_le_neg hm using 1 <;> ring
  · have hL : 2 ≤ L := le_max_left _ _
    have huL : L ≤ u := max_le h2 hargs.1
    have hw : -d / L * (v - u) ≤ ω v - ω u := by
      by_cases hR : R ≤ 3
      · simpa only [d, ite_eq_left hR] using slope_delay_neg hω hL huL huv hargs.2 hR
      · simpa only [d, ite_eq_right hR] using upper_buchstab_increment_above_two hω hL huL huv
    have h := slope_integrand_from_buchstab hx0 hy0 hz0 hs.1 hbox hu hw
    have hden : L * a * b * c ^ 3 ≤ L * (x * y * z ^ 3) := by
      rw [show L * a * b * c ^ 3 = L * (a * b * c ^ 3) by ring]
      have hL0 : 0 ≤ L := by linarith only [hL]
      gcongr <;> first | positivity | exact hx.1 | exact hy.1 | exact hz.1
    have hL0 : 0 < L := by linarith only [hL]
    calc
      _ ≤ -del * (s - 1) := mul_le_mul_of_nonneg_right
        (neg_le_neg (le_max_right _ _)) (sub_nonneg.mpr hs.1)
      _ ≤ _ := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs.1)) h
        dsimp only [del]
        rw [div_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hd (by positivity) hden)

/-- Downward integer division bounds the corresponding rational quotient. -/
private theorem slope_floor_le (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact_mod_cast Nat.div_mul_le_self n d

/-- Truncated subtraction on the integer grid is the positive part of the
difference of the real coordinates. -/
private theorem slope_nat_sub (n m : ℕ) :
    ((n - m : ℕ) : ℝ) = max 0 ((n : ℝ) - m) := by
  rcases le_total m n with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

/-- Integer scaling of the reciprocal loss envelope. -/
private theorem slope_scale_reciprocal {a b c r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    100 / ((a / 1200000 : ℝ) * (b / 1200000) * (c / 1200000) *
      max ((c : ℝ) / 1200000) ((r : ℝ) / 1200000) ^ 2) =
      ((100 * 1200000 ^ 5 : ℕ) : ℝ) / ((a * b * c * (max c r)^2 : ℕ) : ℝ) := by
  have hcr : 0 < max c r := hc.trans_le (le_max_left _ _)
  push_cast
  rw [max_div_div_right (by norm_num : (0 : ℝ) ≤ 1200000)]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hcr0 : (0 : ℝ) < max (c : ℝ) r := by exact_mod_cast hcr
  field_simp
  ring

/-- Integer scaling of the uniform delayed loss envelope. -/
private theorem slope_scale_delay_uniform {a b c C m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) :
    100 * ((67144 / 1000000 : ℝ) /
      (((m : ℝ) / C) * (a / 1200000) * (b / 1200000) * (c / 1200000) ^ 3)) =
      ((67144 * C * (100 * 1200000 ^ 5) : ℕ) : ℝ) /
        ((1000000 * m * a * b * c^3 : ℕ) : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp
  ring

/-- Integer scaling of the negative envelope on the delayed reciprocal branch. -/
private theorem slope_scale_delay_negative {a b c C m t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (ht : 0 < t) :
    100 * (max 0 ((567144 / 1000000 : ℝ) - 1 / ((t : ℝ) / c)) /
      (((m : ℝ) / C) * (a / 1200000) * (b / 1200000) * (c / 1200000) ^ 3)) =
      (((567144 * t - 1000000 * c) * C * (100 * 1200000 ^ 5) : ℕ) : ℝ) /
        ((1000000 * t * m * a * b * c^3 : ℕ) : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hd : max 0 ((567144 / 1000000 : ℝ) - 1 / ((t : ℝ) / c)) =
      ((567144 * t - 1000000 * c : ℕ) : ℝ) / (1000000 * t) := by
    rw [slope_nat_sub]
    push_cast
    rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ 1000000 * t), zero_div]
    congr 1
    field_simp
  rw [hd]
  push_cast
  field_simp
  ring

/-- Integer scaling of the positive envelope on the delayed reciprocal branch. -/
private theorem slope_scale_delay_positive {A B C c r t : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hc : 0 < c)
    (hr : 0 < r) (ht : 0 < t) (hd : 567144 * t ≤ 1000000 * c) :
    100 * (((1 / ((t : ℝ) / c)) - (567144 / 1000000 : ℝ)) /
      (((r : ℝ) / c) * (A / 1200000) * (B / 1200000) * (C / 1200000) ^ 3)) =
      (((1000000 * c - 567144 * t) * c * (100 * 1200000 ^ 5) : ℕ) : ℝ) /
        ((1000000 * t * r * A * B * C^3 : ℕ) : ℝ) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
  push_cast
  field_simp
  ring

/-- A real endpoint of the 96-panel subdivision of the deleted integral box. -/
private noncomputable def slopeGridReal (i : ℕ) : ℝ :=
  (slopeGridPoint i : ℝ) / 1200000

/-- The old active part of the difference of two deleted integrands. -/
private noncomputable def upperDeletedActiveIncrement (ω : ℝ → ℝ) (ε s x y z : ℝ) : ℝ :=
  if x + y + 2 * z ≤ 1 then
    upperDeletedProfileIntegrand ω ε s x y z - upperDeletedProfileIntegrand ω ε 1 x y z
  else 0

/-- The active increment vanishes when one of the ordered support conditions
fails, or when the prime triple is covered by Lemma 33. -/
private theorem slope_active_zero {ω : ℝ → ℝ} {ε s x y z : ℝ}
    (h : ¬ (upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
      ¬ upperPrimeCovered ε x y z)) :
    upperDeletedActiveIncrement ω ε s x y z = 0 := by
  unfold upperC1 upperC4 at h
  unfold upperDeletedActiveIncrement upperDeletedProfileIntegrand
  simp only [ite_eq_right h, sub_self, ite_self]

/-- Each rounded integer cell weight is a pointwise lower slope for the old
active part of the page 53 deleted density. -/
private theorem slope_grid_weight_sound {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε s : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000))
    {i j k : ℕ} (hi : i < 96) (hji : j ≤ i) (hkj : k ≤ j) {x y z : ℝ}
    (hx : x ∈ Set.Ioc (slopeGridReal i) (slopeGridReal (i + 1)))
    (hy : y ∈ Set.Ioc (slopeGridReal j) (slopeGridReal (j + 1)))
    (hz : z ∈ Set.Ioc (slopeGridReal k) (slopeGridReal (k + 1))) :
    ((slopeGridWeight i j k : ℤ) : ℝ) / 100 * (s - 1) ≤
      upperDeletedActiveIncrement ω ε s x y z := by
  let a := slopeGridPoint i
  let b := slopeGridPoint j
  let c := slopeGridPoint k
  let A := slopeGridPoint (i + 1)
  let B := slopeGridPoint (j + 1)
  let C := slopeGridPoint (k + 1)
  let scale : ℕ := 100 * 1200000 ^ 5
  let residual := 1200000 - (A + B + C)
  let q := 1200120 - (a + b + c)
  let t := 1200120 - (a + b + 2 * c)
  let m := max (2 * C) residual
  let l := (1 - (A : ℝ) / 1200000 - (B : ℝ) / 1200000 - (C : ℝ) / 1200000) /
    ((C : ℝ) / 1200000)
  let L := max 2 l
  let R := (10001 / 10000 - (a : ℝ) / 1200000 - (b : ℝ) / 1200000 -
      (c : ℝ) / 1200000) / ((c : ℝ) / 1200000)
  let Rec := if 1200000 ≤ A + B + 3 * C then
    upperGridCeil scale (a * b * c * (max c residual)^2) else 0
  let Del := if 1200120 ≤ a + b + 4 * c then
    upperGridCeil ((567144 * t - 1000000 * c) * C * scale) (1000000 * t * m * a * b * c^3)
    else upperGridCeil (67144 * C * scale) (1000000 * m * a * b * c^3)
  have hx' : x ∈ Set.Icc ((a : ℝ) / 1200000) ((A : ℝ) / 1200000) :=
    Set.Ioc_subset_Icc_self hx
  have hy' : y ∈ Set.Icc ((b : ℝ) / 1200000) ((B : ℝ) / 1200000) :=
    Set.Ioc_subset_Icc_self hy
  have hz' : z ∈ Set.Icc ((c : ℝ) / 1200000) ((C : ℝ) / 1200000) :=
    Set.Ioc_subset_Icc_self hz
  have ha : 0 < a := by dsimp [a, slopeGridPoint]; omega
  have hb : 0 < b := by dsimp [b, slopeGridPoint]; omega
  have hc : 0 < c := by dsimp [c, slopeGridPoint]; omega
  have hA : 0 < A := by dsimp [A, slopeGridPoint]; omega
  have hB : 0 < B := by dsimp [B, slopeGridPoint]; omega
  have hC : 0 < C := by dsimp [C, slopeGridPoint]; omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hm : 0 < m := lt_of_lt_of_le (by omega : 0 < 2 * C) (le_max_left _ _)
  let P := j < i ∧ k < j ∧ 150000 ≤ c ∧ A ≤ 318744 ∧ A + B + 3 * C ≤ 1200000 ∧
    1200120 ≤ a + b + 4 * c ∧ 567144 * t ≤ 1000000 * c ∧
    slopeGridPossiblyCovered a A b B c C = false
  let Cov := upperGridCovered (a / 3) (upperGridCeil A 3) (b / 3)
    (upperGridCeil B 3) (c / 3) (upperGridCeil C 3)
  have hweight : slopeGridWeight i j k =
      if 1200000 < a + b + 2 * c then 0
      else if Cov = true then 0
      else if P then
        Int.ofNat (((1000000 * c - 567144 * t) * c * scale) /
          (1000000 * t * q * A * B * C^3))
      else Int.negOfNat (max Rec Del) := rfl
  rw [hweight]
  by_cases hcut : 1200000 < a + b + 2 * c
  · rw [ite_eq_left hcut]
    have hcutR : (1200000 : ℝ) < a + b + 2 * (c : ℝ) := by exact_mod_cast hcut
    have hInactive : ¬ x + y + 2 * z ≤ 1 := by
      intro hh
      linarith only [hx'.1, hy'.1, hz'.1, hh, hcutR]
    simp [upperDeletedActiveIncrement, hInactive]
  rw [ite_eq_right hcut]
  by_cases hCov : Cov = true
  · rw [ite_eq_left hCov]
    have hdom : ¬ (upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε x y z) := by
      intro h
      exact h.2.2.2.2 (slope_grid_covered_sound hε hε8 hx' hy' hz'
        (h.1.trans (h.2.1.trans h.2.2.1)) (h.1.trans h.2.1) h.1 hCov)
    simp [slope_active_zero hdom]
  rw [ite_eq_right hCov]
  have hABCs : A + B + C ≤ 1200000 := by
    dsimp [A,B,C,slopeGridPoint]
    omega
  have hactN : a + b + 2 * c ≤ 1200000 := Nat.le_of_not_gt hcut
  have ht : 0 < t := by dsimp [t]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hres : (residual : ℝ) = 1200000 - ((A : ℝ) + B + C) := by
    unfold residual
    rw [Nat.cast_sub hABCs]
    push_cast
    ring
  have htR : (t : ℝ) = 1200120 - ((a : ℝ) + b + 2 * (c : ℝ)) := by
    unfold t
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hqR : (q : ℝ) = 1200120 - ((a : ℝ) + b + c) := by
    unfold q
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hl : l = (residual : ℝ) / C := by
    dsimp [l]
    rw [hres]
    field_simp
    ring
  have hR : R = (q : ℝ) / c := by
    dsimp [R]
    rw [hqR]
    field_simp
    ring
  have hRsub : R - 1 = (t : ℝ) / c := by
    rw [hR, htR, hqR]
    field_simp
    ring
  have hL : L = (m : ℝ) / C := by
    dsimp [L]
    rw [hl, show (2 : ℝ) = 2 * (C : ℝ) / C by field_simp,
      max_div_div_right hC0.le]
    simp only [m, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  have hR3 : R ≤ 3 ↔ 1200120 ≤ a + b + 4 * c := by
    rw [hR, div_le_iff₀ hc0, hqR]
    constructor
    · intro h
      exact_mod_cast (by linarith only [h] : (1200120 : ℝ) ≤ a + b + 4 * (c : ℝ))
    · intro h
      have h' : (1200120 : ℝ) ≤ a + b + 4 * (c : ℝ) := by exact_mod_cast h
      linarith only [h']
  have hl2 : l ≤ 2 ↔ 1200000 ≤ A + B + 3 * C := by
    rw [hl, div_le_iff₀ hC0, hres]
    constructor
    · intro h
      exact_mod_cast (by linarith only [h] : (1200000 : ℝ) ≤ A + B + 3 * (C : ℝ))
    · intro h
      have h' : (1200000 : ℝ) ≤ A + B + 3 * (C : ℝ) := by exact_mod_cast h
      linarith only [h']
  have hr0 : 0 ≤ 1 - (A : ℝ) / 1200000 - (B : ℝ) / 1200000 - (C : ℝ) / 1200000 := by
    have hn : (A : ℝ) + B + C ≤ 1200000 := by exact_mod_cast hABCs
    linarith only [hn]
  have hrScaled : 1 - (A : ℝ) / 1200000 - (B : ℝ) / 1200000 - (C : ℝ) / 1200000 =
      (residual : ℝ) / 1200000 := by rw [hres]; ring
  by_cases hP : P
  · rw [ite_eq_left hP, Int.ofNat_eq_natCast, Int.cast_natCast]
    obtain ⟨hpji, hpkj, hcmin, hAmax, hmin, hmax, hd, hcovered⟩ := hP
    have hbc : z ≤ y := by
      have hNC : C ≤ b := by
        change 149988 + 1758 * (k + 1) ≤ 149988 + 1758 * j
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 1758 (by omega : k + 1 ≤ j)) 149988
      have hN : (C : ℝ) ≤ b := by exact_mod_cast hNC
      linarith only [hz'.2, hy'.1, hN]
    have hab : y ≤ x := by
      have hNB : B ≤ a := by
        change 149988 + 1758 * (j + 1) ≤ 149988 + 1758 * i
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 1758 (by omega : j + 1 ≤ i)) 149988
      have hN : (B : ℝ) ≤ a := by exact_mod_cast hNB
      linarith only [hy'.2, hx'.1, hN]
    have hcz : upperC1 ε ≤ z := by
      have hN : (150000 : ℝ) ≤ c := by exact_mod_cast hcmin
      unfold upperC1
      linarith only [hz'.1, hN, hε]
    have hax : x ≤ upperC4 ε := by
      have hN : (A : ℝ) ≤ 318744 := by exact_mod_cast hAmax
      unfold upperC4
      linarith only [hx'.2, hN, hε8]
    have hnot : ¬ upperPrimeCovered ε x y z := by
      intro h
      have hh := slope_grid_possibly_covered_sound hε hx' hy' hz' h
      simp [hcovered] at hh
    have h2 : 2 ≤ l := by
      rw [hl, le_div_iff₀ hC0, hres]
      have hN : (A : ℝ) + B + 3 * (C : ℝ) ≤ 1200000 := by exact_mod_cast hmin
      linarith only [hN]
    have hdR : 0 ≤ 1 / (R - 1) - (567144 / 1000000 : ℝ) := by
      rw [hRsub, one_div_div, sub_nonneg, le_div_iff₀ (by exact_mod_cast ht : (0 : ℝ) < t)]
      have hN : (567144 : ℝ) * t ≤ 1000000 * (c : ℝ) := by exact_mod_cast hd
      linarith only [hN]
    have hOld : x + y + 2 * z ≤ 1 := by
      have hN : (A : ℝ) + B + 3 * (C : ℝ) ≤ 1200000 := by exact_mod_cast hmin
      linarith only [hx'.2, hy'.2, hz'.2, hN, hC0]
    rw [upperDeletedActiveIncrement, ite_eq_left hOld]
    have hcell := slope_cell_positive hω hs (by positivity : 0 < (a : ℝ) / 1200000)
      (by positivity : 0 < (b : ℝ) / 1200000) (by positivity : 0 < (c : ℝ) / 1200000)
      hx' hy' hz' ⟨hcz, hbc, hab, hax, hnot⟩ h2 (hR3.mpr hmax) hdR
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs.1)) hcell
    change _ ≤ (1 / (R - 1) - (567144 / 1000000 : ℝ)) /
      (R * ((A : ℝ) / 1200000) * ((B : ℝ) / 1200000) * ((C : ℝ) / 1200000) ^ 3)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).2
    rw [mul_comm _ (100 : ℝ), hRsub, hR, slope_scale_delay_positive hA hB hC hc hq ht hd]
    exact slope_floor_le _ _ (by positivity)
  · rw [ite_eq_right hP]
    have hneg : ((Int.negOfNat (max Rec Del) : ℤ) : ℝ) / 100 * (s - 1) ≤ 0 := by
      rw [Int.cast_negOfNat]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)) (sub_nonneg.mpr hs.1)
    by_cases hdom : upperC1 ε ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε x y z
    · by_cases hOld : x + y + 2 * z ≤ 1
      · rw [upperDeletedActiveIncrement, ite_eq_left hOld]
        have hz0 : 0 < z := (by positivity : 0 < (c : ℝ) / 1200000).trans_le hz'.1
        have hu : 1 ≤ (1 - x - y - z) / z := by
          apply (le_div_iff₀ hz0).2
          linarith only [hOld]
        have hcell := slope_cell_lower hω hε hε8 hs
          (by positivity : 0 < (a : ℝ) / 1200000)
          (by positivity : 0 < (b : ℝ) / 1200000)
          (by positivity : 0 < (c : ℝ) / 1200000) hx' hy' hz' hr0 hdom hu
        let Rrec := if l ≤ 2 then 1 / (((a : ℝ) / 1200000) * ((b : ℝ) / 1200000) *
          ((c : ℝ) / 1200000) * max ((c : ℝ) / 1200000)
          (1 - (A : ℝ) / 1200000 - (B : ℝ) / 1200000 - (C : ℝ) / 1200000) ^ 2)
          else 0
        let Rdel := (if R ≤ 3 then max 0 ((567144 / 1000000 : ℝ) - 1 / (R - 1))
          else (67144 / 1000000 : ℝ)) /
          (L * ((a : ℝ) / 1200000) * ((b : ℝ) / 1200000) * ((c : ℝ) / 1200000) ^ 3)
        have hRec : Rrec ≤ (Rec : ℝ) / 100 := by
          dsimp only [Rrec, Rec]
          by_cases h : l ≤ 2
          · rw [ite_eq_left h, ite_eq_left (hl2.mp h), hrScaled]
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
            rw [mul_comm _ (100 : ℝ), mul_one_div, slope_scale_reciprocal ha hb hc]
            exact upper_grid_ceil_bound (by positivity)
          · rw [ite_eq_right h, ite_eq_right (fun hh => h (hl2.mpr hh)), Nat.cast_zero, zero_div]
        have hDel : Rdel ≤ (Del : ℝ) / 100 := by
          dsimp only [Rdel, Del]
          by_cases h : R ≤ 3
          · rw [ite_eq_left h, ite_eq_left (hR3.mp h), hRsub, hL]
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
            rw [mul_comm _ (100 : ℝ), slope_scale_delay_negative ha hb hc hC hm ht]
            exact upper_grid_ceil_bound (by positivity)
          · rw [ite_eq_right h, ite_eq_right (fun hh => h (hR3.mpr hh)), hL]
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
            rw [mul_comm _ (100 : ℝ), slope_scale_delay_uniform ha hb hc hC hm]
            exact upper_grid_ceil_bound (by positivity)
        have hBoth : max Rrec Rdel ≤ (max Rec Del : ℕ) / (100 : ℝ) := by
          rw [Nat.cast_max, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 100)]
          exact max_le_max hRec hDel
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs.1)) hcell
        simpa only [Int.cast_negOfNat, neg_div] using neg_le_neg hBoth
      · simpa only [upperDeletedActiveIncrement, ite_eq_right hOld] using hneg
    · simpa only [slope_active_zero hdom] using hneg

/-- Every cell of the 96-panel grid has the stated rational width. -/
private theorem slope_grid_width (i : ℕ) :
    slopeGridReal (i + 1) - slopeGridReal i = 1758 / 1200000 := by
  simp only [slopeGridReal, slopeGridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The ordered grid lower sum bounds the integral of any integrable function
with the same pointwise cell bounds. -/
private theorem slope_grid_integral_lower_bound
    (f : ℝ × ℝ × ℝ → ℝ) {s : ℝ}
    (hf : let ν : Measure ℝ := volume.restrict upperBoxSide
      Integrable f (ν.prod (ν.prod ν)))
    (horder : ∀ p : ℝ × ℝ × ℝ, ¬ (p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1) → f p = 0)
    (hb : ∀ i j k : ℕ, i < 96 → j ≤ i → k ≤ j →
      ∀ x ∈ Set.Ioc (slopeGridReal i) (slopeGridReal (i + 1)),
      ∀ y ∈ Set.Ioc (slopeGridReal j) (slopeGridReal (j + 1)),
      ∀ z ∈ Set.Ioc (slopeGridReal k) (slopeGridReal (k + 1)),
      ((slopeGridWeight i j k : ℤ) : ℝ) / 100 * (s - 1) ≤ f (x, y, z)) :
    let ν : Measure ℝ := volume.restrict upperBoxSide
    ((∑ i ∈ Finset.range 96, slopeGridRow i : ℤ) : ℝ) / 100 *
      (1758 / 1200000 : ℝ) ^ 3 * (s - 1) ≤ ∫ p, f p ∂(ν.prod (ν.prod ν)) := by
  classical
  dsimp only
  let ν : Measure ℝ := volume.restrict upperBoxSide
  let μ := ν.prod (ν.prod ν)
  let B (i : ℕ) := Set.Ioc (slopeGridReal i) (slopeGridReal (i + 1))
  let C (i j k : ℕ) := B i ×ˢ (B j ×ˢ B k)
  let w (i j k : ℕ) : ℝ := ((slopeGridWeight i j k : ℤ) : ℝ) / 100 * (s - 1)
  let cell (i j k : ℕ) := (C i j k).indicator (fun _ => w i j k)
  let g (p : ℝ × ℝ × ℝ) := ∑ i ∈ Finset.range 96, ∑ j ∈ Finset.range (i + 1),
    ∑ k ∈ Finset.range (j + 1), cell i j k p
  change _ ≤ ∫ p, f p ∂μ
  have hEnds : upperBoxSide = Set.Ioc (slopeGridReal 0) (slopeGridReal 96) := by
    norm_num [upperBoxSide, slopeGridReal, slopeGridPoint, upperGridReal, upperGridPoint]
  have hmono : StrictMono slopeGridReal := strictMono_nat_of_lt_succ fun i =>
    sub_pos.mp (by rw [slope_grid_width]; norm_num)
  have hpart {x : ℝ} (hx : x ∈ upperBoxSide) : ∃ i ∈ Finset.range 96, x ∈ B i := by
    rw [hEnds] at hx
    have h := Ioc_subset_biUnion_Ioc 96 slopeGridReal hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨hi, hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, hi, hxi⟩
  have huniq {i j : ℕ} {x : ℝ} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (not_lt_of_ge (hi.2.trans (hmono.monotone hij)) hj.1)
    · exact hij
    · exact False.elim (not_lt_of_ge (hj.2.trans (hmono.monotone hij)) hi.1)
  have hBoxMem : ∀ᵐ p ∂μ, p ∈ upperBoxSide ×ˢ (upperBoxSide ×ˢ upperBoxSide) := by
    have heq : μ =
        ((volume : Measure ℝ).prod (volume.prod volume)).restrict
          (upperBoxSide ×ˢ (upperBoxSide ×ˢ upperBoxSide)) := by
      dsimp [μ, ν]
      rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [heq]
    exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hpoint : ∀ᵐ p ∂μ, g p ≤ f p := by
    filter_upwards [hBoxMem] with p hp
    obtain ⟨i, hi, hx⟩ := hpart hp.1
    obtain ⟨j, _, hy⟩ := hpart hp.2.1
    obtain ⟨k, _, hz⟩ := hpart hp.2.2
    have hcellZero {i' j' k' : ℕ} (h : i' ≠ i ∨ j' ≠ j ∨ k' ≠ k) :
        cell i' j' k' p = 0 := by
      apply Set.indicator_of_notMem
      intro hmem
      exact h.elim (fun hh => hh (huniq hmem.1 hx))
        (fun hh => hh.elim (fun hhh => hhh (huniq hmem.2.1 hy))
          (fun hhh => hhh (huniq hmem.2.2 hz)))
    dsimp only [g]
    rw [Finset.sum_eq_single_of_mem i hi (fun i' _ hne =>
      Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => hcellZero (Or.inl hne))]
    by_cases hji : j ≤ i
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)) (fun j' _ hne =>
        Finset.sum_eq_zero fun _ _ => hcellZero (Or.inr (Or.inl hne)))]
      by_cases hkj : k ≤ j
      · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))
          (fun k' _ hne => hcellZero (Or.inr (Or.inr hne)))]
        rw [show cell i j k p = w i j k from Set.indicator_of_mem (show p ∈ C i j k from ⟨hx, hy, hz⟩) _]
        exact hb i j k (Finset.mem_range.mp hi) hji hkj _ hx _ hy _ hz
      · rw [Finset.sum_eq_zero fun k' hk' =>
          hcellZero (Or.inr (Or.inr (by have := Finset.mem_range.mp hk'; omega)))]
        have hlt : p.2.1 < p.2.2 :=
          (hy.2.trans (hmono.monotone (show j + 1 ≤ k by omega))).trans_lt hz.1
        rw [horder p (fun h => (not_lt_of_ge h.1) hlt)]
    · rw [Finset.sum_eq_zero fun j' hj' =>
        Finset.sum_eq_zero fun _ _ =>
          hcellZero (Or.inr (Or.inl (by have := Finset.mem_range.mp hj'; omega)))]
      have hlt : p.1 < p.2.1 :=
        (hx.2.trans (hmono.monotone (show i + 1 ≤ j by omega))).trans_lt hy.1
      rw [horder p (fun h => (not_lt_of_ge h.2) hlt)]
  have : IsFiniteMeasure ν := by
    constructor
    simpa only [ν, Measure.restrict_apply_univ, upperBoxSide] using
      (measure_Ioc_lt_top : volume (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤)
  have hmeas (i j k : ℕ) : MeasurableSet (C i j k) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hcInt (i j k : ℕ) : Integrable (cell i j k) μ :=
    (integrable_const (w i j k)).indicator (hmeas i j k)
  have hg : Integrable g μ :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => hcInt i j k
  have hCompare := integral_mono_ae hg hf hpoint
  refine le_trans (le_of_eq ?_) hCompare
  have hνBox {i : ℕ} (hi : i < 96) : B i ⊆ upperBoxSide := by
    rw [hEnds]
    exact Set.Ioc_subset_Ioc (hmono.monotone (Nat.zero_le i)) (hmono.monotone hi)
  have hνPart {i : ℕ} (hi : i < 96) : ν (B i) = ENNReal.ofReal (1758 / 1200000) := by
    change volume.restrict upperBoxSide (B i) = _
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hνBox hi)]
    dsimp only [B]
    rw [Real.volume_Ioc, slope_grid_width]
  have hpanelInt (i j k : ℕ) (hi : i < 96) (hj : j < 96) (hk : k < 96) :
      (∫ p, cell i j k p ∂μ) = (1758 / 1200000 : ℝ) ^ 3 * w i j k := by
    rw [MeasureTheory.integral_indicator_const (w i j k) (hmeas i j k)]
    simp only [C, μ, measureReal_def, Measure.prod_prod, hνPart hi, hνPart hj, hνPart hk,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1758 / 1200000),
      smul_eq_mul]
    ring
  have hrow (i : ℕ) (hi : i ∈ Finset.range 96) :
      (∫ p, ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1), cell i j k p ∂μ) =
        ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1),
          (1758 / 1200000 : ℝ) ^ 3 * w i j k := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hcInt i j k)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ (fun k _ => hcInt i j k)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    exact hpanelInt i j k hi' (by omega) (by omega)
  have htotal :
      (∫ p, g p ∂μ) = ∑ i ∈ Finset.range 96, ∑ j ∈ Finset.range (i + 1),
        ∑ k ∈ Finset.range (j + 1), (1758 / 1200000 : ℝ) ^ 3 * w i j k := by
    dsimp only [g]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hcInt i j k)]
    exact Finset.sum_congr rfl hrow
  rw [htotal]
  simp_rw [show ∀ i j k, (1758 / 1200000 : ℝ) ^ 3 * w i j k =
      ((1758 / 1200000 : ℝ) ^ 3 * (s - 1) / 100) *
        ((slopeGridWeight i j k : ℤ) : ℝ) from fun _ _ _ => by dsimp [w]; ring]
  simp only [← Finset.mul_sum, slopeGridRow, Int.cast_sum]
  ring

/-- Page 53. The deleted Buchstab profile loses at most 0.021 times the
exponent increment near the left endpoint. This includes the new cutoff
region and the signed contribution from the old active region. -/
theorem upper_deleted_profile_signed_lower {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε s : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hs : s ∈ Set.Icc (1 : ℝ) (10001 / 10000)) :
    -(21 / 1000 : ℝ) * (s - 1) ≤
      upperDeletedProfile ω ε s - upperDeletedProfile ω ε 1 := by
  let ν : Measure ℝ := volume.restrict upperBoxSide
  let μ := ν.prod (ν.prod ν)
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 + p.2.1 + 2 * p.2.2 ≤ 1}
  let Δ := fun p : ℝ × ℝ × ℝ =>
    upperDeletedProfileIntegrand ω ε s p.1 p.2.1 p.2.2 -
      upperDeletedProfileIntegrand ω ε 1 p.1 p.2.1 p.2.2
  let f := fun p : ℝ × ℝ × ℝ => upperDeletedActiveIncrement ω ε s p.1 p.2.1 p.2.2
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hΔ : Integrable Δ μ :=
    (upper_deleted_profile_integral_prod hω hz hε hε8 s).1.sub
      (upper_deleted_profile_integral_prod hω hz hε hε8 1).1
  have hf : f = A.indicator Δ := by
    funext p
    rfl
  have hi : Integrable f μ := by rw [hf]; exact hΔ.indicator hA
  have horder (p : ℝ × ℝ × ℝ)
      (hp : ¬ (p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1)) : f p = 0 :=
    slope_active_zero (fun h => hp ⟨h.2.1, h.2.2.1⟩)
  have hgrid := slope_grid_integral_lower_bound f hi horder
    (fun _ _ _ hi hj hk _ hx _ hy _ hz' => slope_grid_weight_sound hω hε.le hε8 hs hi hj hk hx hy hz')
  have htotal := upper_deleted_slope_grid_total
  have hold : (-41 / 1000 : ℝ) * (s - 1) ≤ ∫ p in A, Δ p ∂μ := by
    rw [← MeasureTheory.integral_indicator hA, ← hf]
    exact le_trans (mul_le_mul_of_nonneg_right htotal.le (sub_nonneg.mpr hs.1)) hgrid
  have hsum := upper_deleted_profile_increment_of_active hω hz hε hε8 hs hold
  linarith only [hsum]

/-- Pages 3 and 53. The raw upper weight has recurring excess of order
Y divided by the square of the logarithm at the left endpoint density. -/
theorem upper_raw_fixed_center_excess {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ d : ℝ, 0 < d ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      d * x ^ (11 / 20 + ε) / (Real.log x) ^ 2 ≤
        ∑ m ∈ rightInterval ε x, upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          ((rightInterval ε x).card : ℝ) *
            (ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε) /
            Real.log (x ^ (11 / 20 + ε)) := by
  let F (s : ℝ) := ω (s / upperC4 ε) / upperC4 ε + upperDeletedProfile ω ε s
  have hcl : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by unfold upperC4; linarith
  have hcu : upperC4 ε ≤ 106249 / 400000 := by unfold upperC4; linarith
  have hgrowth : ∀ s ∈ Set.Icc (1 : ℝ) (1 + 1 / 10000),
      (1 / 1000 : ℝ) * (s - 1) ≤ F s - F 1 := by
    intro s hs
    have hnear : s ∈ Set.Icc (1 : ℝ) (10001 / 10000) :=
      ⟨hs.1, by linarith only [hs.2]⟩
    have hbig : s ∈ Set.Icc (1 : ℝ) (1001 / 1000) :=
      ⟨hs.1, by linarith only [hs.2]⟩
    have hrough := upper_buchstab_scaled_growth hω hcl hcu hbig
    have hdeleted := upper_deleted_profile_signed_lower hω hz hε hε8 hnear
    dsimp only [F]
    linarith only [hrough, hdeleted]
  have h := Upper312Route.upper_profile_cofinal_mass_excess hε hε8
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (0 : ℝ) < 1 / 10000)
    hgrowth (upper_raw_explicit_profile_cofinal hω hz hε hε8)
  simpa only [F, upperDeletedProfile_one] using h

/-- Pages 3 and 53. No coefficient can both eventually dominate the raw
upper weight on J and satisfy display 1.8 at the exact left endpoint density. -/
theorem upper_raw_fixed_center_impossible {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ ∃ b : ℝ → ℕ → ℝ, Task308.ShortDistribution ε
        (ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε) b ∧
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        upperRawWeight ε (x ^ (11 / 20 + ε)) m ≤ b x m := by
  obtain ⟨d, hd, hex⟩ := upper_raw_fixed_center_excess hω hz hε hε8
  exact Upper312Route.short_majorant_false_of_excess hd hex

/-- The exact normalization leaf of the page 53 upper weight has a false
conclusion under the stated Buchstab and epsilon data. -/
theorem upper_normalized_raw_conditions_refutation
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@upper_normalized_raw_conditions h4 h9 ω hω hz ε hε hε8)) := by
  rintro ⟨lam, _, _, ⟨X, hX⟩, hdist, _⟩
  apply upper_raw_fixed_center_impossible hω hz hε hε8
  refine ⟨upperNormCoeff ε lam, hdist, max X 4, fun x hx m hm => ?_⟩
  have hY := upper_Y_ge_two hε ((le_max_right _ _).trans hx)
  have hraw := upper_raw_nonneg ε (by linarith : 1 ≤ x ^ (11 / 20 + ε)) m
  have hlam := hX x ((le_max_left _ _).trans hx) m hm
  simp only [upperNormCoeff, hY, hm, and_self, ↓reduceIte]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam hraw

/-- The exact-center upper short coefficient leaf also has a false conclusion
because it requires eventual domination of the raw upper sieve weight. -/
theorem upper_short_coefficient_refutation
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (type_of% (@upper_short_coefficient h4 h9 ω hω hz B ε hB hε hε8)) := by
  rintro ⟨b, _, hdist, _, hmajor⟩
  exact upper_raw_fixed_center_impossible hω hz hε hε8 ⟨b, hdist, hmajor⟩

end LeanLab.BHP1997.DecompC165d
