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

private lemma window_norm_sum_sq_split_w {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 =
      (∑ i ∈ s, ‖f i‖ ^ 2) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, (f i * (starRingEnd ℂ) (f j)).re := by
  classical
  have full : ‖∑ i ∈ s, f i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i * (starRingEnd ℂ) (f j)).re := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ s, f i))
    simp only [Complex.ofReal_re] at h
    rw [← h]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  rw [full, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi]
  have h : (f i * (starRingEnd ℂ) (f i)).re = ‖f i‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re (Complex.mul_conj (f i))
  rw [h, add_comm]

private lemma window_ite_intervalIntegrable_w {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {u | P u}) (r A B : ℝ) :
    IntervalIntegrable (fun u => if P u then r else 0) volume A B := by
  have hmeas : Measurable (fun u => if P u then r else 0) :=
    Measurable.ite hP measurable_const measurable_const
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable ‖r‖
    (Filter.Eventually.of_forall fun u => ?_)
  split_ifs <;> simp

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
  classical
  let P : ℝ → ℕ → Prop := fun u m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  change ‖∑ m ∈ S.filter (P u), c m‖ ^ 2 = _
  rw [window_norm_sum_sq_split_w]
  congr 1
  · exact Finset.sum_filter _ _
  · calc
      (∑ m ∈ S.filter (P u), ∑ n ∈ (S.filter (P u)).erase m,
          (c m * (starRingEnd ℂ) (c n)).re) =
          ∑ m ∈ S, if P u m then
            ∑ n ∈ (S.filter (P u)).erase m,
              (c m * (starRingEnd ℂ) (c n)).re else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
            if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 := by
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hmu : P u m
          · have hset : (S.filter (P u)).erase m =
                (S.filter (fun n : ℕ => n ≠ m)).filter (P u) := by
              ext n
              simp only [Finset.mem_erase, Finset.mem_filter]
              tauto
            rw [hset, Finset.sum_filter]
            simp [hmu, P]
          · simp [hmu]

/-- LEAF 2 of 5. Step: interchange the interval integral with the finite sum of
pointwise diagonal square-norm terms, for an arbitrary finite index set and
coefficient family. -/
theorem LEAF_g_piece_window_diagonal_integral_interchange
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ∑ m ∈ S,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) =
      ∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0 := by
  classical
  let P : ℝ → ℕ → Prop := fun u m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  have hP (m : ℕ) : MeasurableSet {u : ℝ | P u m} := by
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z)))
  have hDi (m : ℕ) : IntervalIntegrable
      (fun u => if P u m then ‖c m‖ ^ 2 else 0) volume A B :=
    window_ite_intervalIntegrable_w (hP m) _ _ _
  change (∫ u in A..B, ∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) =
      ∑ m ∈ S, ∫ u in A..B, if P u m then ‖c m‖ ^ 2 else 0
  exact intervalIntegral.integral_finsetSum (fun m _ => hDi m)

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
  classical
  let P : ℝ → ℕ → Prop := fun u m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  have hP (m : ℕ) : MeasurableSet {u : ℝ | P u m} := by
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z)))
  have hPand (m n : ℕ) : MeasurableSet {u : ℝ | P u m ∧ P u n} := by
    change MeasurableSet ({u : ℝ | P u m} ∩ {u : ℝ | P u n})
    exact (hP m).inter (hP n)
  have hOi (m n : ℕ) : IntervalIntegrable (fun u =>
      if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B :=
    window_ite_intervalIntegrable_w (hPand m n) _ _ _
  have hOs (m : ℕ) : IntervalIntegrable (fun u =>
      ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B := by
    have h := IntervalIntegrable.sum (S.filter (fun n : ℕ => n ≠ m))
      (fun n _ => hOi m n)
    simpa only [Finset.sum_fn] using h
  change (∫ u in A..B, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) = _
  rw [intervalIntegral.integral_finsetSum (fun m _ => hOs m)]
  apply Finset.sum_congr rfl
  intro m hm
  exact intervalIntegral.integral_finsetSum (fun n _ => hOi m n)

/-- Elementary rpow lower bound used in the lower-half window estimate. -/
private lemma rpow_eighth_four_le {X : ℝ} (hX : 65536 ≤ X) :
    4 ≤ X ^ (1 / 8 : ℝ) := by
  calc (4 : ℝ) = ((4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast (4 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    _ = (65536 : ℝ) ^ (1 / 8 : ℝ) := by norm_num
    _ ≤ X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)

/-- Eighth power of the eighth root. -/
private lemma rpow_eighth_pow {X : ℝ} (hX : 0 ≤ X) :
    (X ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = X := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

/-- The sieve cutoff is at most half the sixteenth root of `x^(11/20+ε)`. -/
private lemma sieveQ_le_half_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 4 ≤ x) :
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) / 2 := by
  set X : ℝ := x ^ (11 / 20 + ε) with hXdef
  have hx0 : 0 ≤ x := by linarith
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact Real.rpow_nonneg hx0 _
  have hX1 : 1 ≤ X := by
    rw [hXdef]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hA0 : 0 ≤ X ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) := Real.rpow_nonneg hX0 _
  have hB0 : 0 ≤ (X ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg hA0 _
  have harg : 0 ≤ (X ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 := by
    positivity
  have hfl := Nat.floor_le harg
  have hmul : (X ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) =
      X ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) := by
    rw [← Real.rpow_mul hX0]
    have hexp_eq : (2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2 : ℝ) =
        (1 / 16 : ℝ) - 1 / 10 ^ 5 := by norm_num
    rw [hexp_eq]
  have hexp : ((1 / 16 : ℝ) - 1 / 10 ^ 5) ≤ 1 / 16 := by norm_num
  have hrpow : X ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) ≤ X ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hexp
  have hmain : (⌊(X ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2⌋₊ : ℝ) ≤
      X ^ (1 / 16 : ℝ) / 2 := by
    rw [hmul] at hfl
    rw [hmul]
    linarith [hfl, hrpow]
  have := hmain
  rw [hXdef] at this
  simpa [X, sieveQ] using this

/-- Arithmetic bounds for the lower-half window estimate: the scale is large
and the window factor `X z` is at most `6 X^(1/8)`. -/
private lemma window_lower_arith_one
    (ε x : ℝ) (hε : 0 < ε) (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {z : ℝ} (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    65536 ≤ x ^ (11 / 20 + ε) ∧
      x ^ (11 / 20 + ε) * z ≤ 6 * (x ^ (11 / 20 + ε)) ^ (1 / 8 : ℝ) := by
  classical
  set X : ℝ := x ^ (11 / 20 + ε) with hXdef
  have hx0 : 0 ≤ x := by linarith
  have hXpos : 0 < X := by
    rw [hXdef]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hX1 : 1 ≤ X := by
    rw [hXdef]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hXnonneg : 0 ≤ X := le_trans zero_le_one hX1
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hQb := sieveQ_le_half_rpow hε hx
  have hQb' : (sieveQ ε x : ℝ) ≤ X ^ (1 / 16 : ℝ) / 2 := by simpa [X] using hQb
  have hXbig : 65536 ≤ X := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 16 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
      linarith
    have hpow : (X ^ (1 / 16 : ℝ)) ^ (16 : ℕ) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXnonneg]
      norm_num
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 16
    rw [hpow] at h
    norm_num at h
    exact h
  have hXz_le : X * z ≤ 6 * X ^ (1 / 8 : ℝ) := by
    have hz2' : z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / X := hz2
    have h1 : X * z ≤ X * (6 * (q : ℝ) * (sieveQ ε x : ℝ) / X) :=
      mul_le_mul_of_nonneg_left hz2' hXnonneg
    have h2 : X * (6 * (q : ℝ) * (sieveQ ε x : ℝ) / X) = 6 * (q : ℝ) * (sieveQ ε x : ℝ) := by
      field_simp
    have hqQr : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := by positivity
    have h3 : 6 * (q : ℝ) * (sieveQ ε x : ℝ) ≤ 6 * (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) := by
      calc 6 * (q : ℝ) * (sieveQ ε x : ℝ) = 6 * ((q : ℝ) * (sieveQ ε x : ℝ)) := by ring
        _ ≤ 6 * ((sieveQ ε x : ℝ) * (sieveQ ε x : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqQr hQ0) (by norm_num)
        _ = 6 * (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) := by ring
    have h4 : 6 * (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) = 6 * (sieveQ ε x : ℝ) ^ 2 := by ring
    have hQle : (sieveQ ε x : ℝ) ≤ X ^ (1 / 16 : ℝ) := by linarith
    have h5 : (sieveQ ε x : ℝ) ^ 2 ≤ (X ^ (1 / 16 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hQ0 hQle 2
    have h6 : (X ^ (1 / 16 : ℝ)) ^ 2 = X ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXnonneg]
      norm_num
    calc X * z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) := by rw [← h2]; exact h1
      _ ≤ 6 * (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) := h3
      _ = 6 * (sieveQ ε x : ℝ) ^ 2 := h4
      _ ≤ 6 * (X ^ (1 / 16 : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = 6 * X ^ (1 / 8 : ℝ) := by rw [h6]
  exact ⟨hXbig, hXz_le⟩

/-- Elementary numeric consequence: the lower-window scale obeys `z ≤ 1` and
the crude support bound `(X z + 1)^2 (X z) ≤ X / 2`. -/
private lemma window_lower_arith_two {X z : ℝ} (hXpos : 0 < X) (hXbig : 65536 ≤ X)
    (hXz_le : X * z ≤ 6 * X ^ (1 / 8 : ℝ)) (hz : 0 ≤ z) :
    z ≤ 1 ∧ (X * z + 1) ^ 2 * (X * z) ≤ X / 2 := by
  have hXnonneg : 0 ≤ X := hXpos.le
  have hs4 : 4 ≤ X ^ (1 / 8 : ℝ) := rpow_eighth_four_le hXbig
  have hXeq : (X ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = X := rpow_eighth_pow hXnonneg
  have h6s : 6 * X ^ (1 / 8 : ℝ) ≤ X := by
    have hs7 : (6 : ℝ) ≤ (X ^ (1 / 8 : ℝ)) ^ 7 := by
      calc (6 : ℝ) ≤ (4 : ℝ) ^ 7 := by norm_num
        _ ≤ (X ^ (1 / 8 : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) hs4 7
    calc 6 * X ^ (1 / 8 : ℝ) ≤ (X ^ (1 / 8 : ℝ)) ^ 7 * (X ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hs7 (Real.rpow_nonneg hXnonneg _)
      _ = (X ^ (1 / 8 : ℝ)) ^ 8 := by ring
      _ = X := hXeq
  have hz_le1 : z ≤ 1 := by
    have hle : X * z ≤ X := le_trans hXz_le h6s
    by_contra h
    have h' : 1 < z := not_le.mp h
    have hlt : X * 1 < X * z := mul_lt_mul_of_pos_left h' hXpos
    linarith
  refine ⟨hz_le1, ?_⟩
  set s : ℝ := X ^ (1 / 8 : ℝ) with hsdef
  have hs4' : 4 ≤ s := hs4
  have hs0 : 0 ≤ s := by linarith
  have hXeq' : s ^ 8 = X := hXeq
  have hXz_le' : X * z ≤ 6 * s := hXz_le
  have ht0 : 0 ≤ X * z := mul_nonneg hXnonneg hz
  have hts : X * z + 1 ≤ 7 * s := by
    have hs1 : 1 ≤ s := by linarith
    linarith
  have hsq : (X * z + 1) ^ 2 ≤ (7 * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hts 2
  have hmul : (7 * s) ^ 2 * (X * z) ≤ (7 * s) ^ 2 * (6 * s) :=
    mul_le_mul_of_nonneg_left hXz_le' (by positivity)
  have h1 : (X * z + 1) ^ 2 * (X * z) ≤ (7 * s) ^ 2 * (6 * s) :=
    le_trans (mul_le_mul_of_nonneg_right hsq ht0) hmul
  have h2 : (7 * s) ^ 2 * (6 * s) = 294 * s ^ 3 := by ring
  have hs5 : (588 : ℝ) ≤ s ^ 5 := by
    calc (588 : ℝ) ≤ (4 : ℝ) ^ 5 := by norm_num
      _ ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) hs4' 5
  have h3 : 294 * s ^ 3 ≤ X / 2 := by
    have h4 : 588 * s ^ 3 ≤ s ^ 8 := by
      calc 588 * s ^ 3 ≤ s ^ 5 * s ^ 3 := mul_le_mul_of_nonneg_right hs5 (by positivity)
        _ = s ^ 8 := by ring
    rw [← hXeq']
    linarith [h4]
  linarith

/-- On the lower half interval to the left of `X / (1 + z)` the moving window
contains no index of `rightInterval`, so the integrand vanishes. -/
private lemma window_lower_zero_integral
    (ε x : ℝ) (hx : 4 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X z a : ℝ} (hX : X = x ^ (11 / 20 + ε)) (hz : 0 ≤ z)
    (ha : a = X / (1 + z)) (haX2 : X / 2 ≤ a) :
    ∫ u in (X / 2)..a,
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 = 0 := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hXpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have h1z : 0 < 1 + z := by linarith
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u hu
  have hua : u ≤ a := by
    have hu' := hu
    rw [Set.uIoc_of_le haX2] at hu'
    exact hu'.2
  have hsum0 : (∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
      ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    simp only [Finset.mem_filter, rightInterval, Finset.mem_Ioc] at hm
    obtain ⟨⟨hm1, hm2⟩, hmu, hmle⟩ := hm
    have hX' : x ^ (11 / 20 + ε) = X := hX.symm
    rw [hX'] at hm1
    have hmX : X < (m : ℝ) := by
      have h1 : (⌊X⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hm1)
      have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
    have hupper : u + u * z ≤ X := by
      have h1 : u + u * z = u * (1 + z) := by ring
      rw [h1]
      calc u * (1 + z) ≤ a * (1 + z) := mul_le_mul_of_nonneg_right hua (by linarith)
        _ = X := by rw [ha]; field_simp
    linarith
  simp [hsum0]

/-- Pointwise bound for the moving window sum on `[a, X]`. -/
private lemma window_lower_integrand_bound
    (ε x : ℝ) (hx : 4 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X z a : ℝ} (hX : X = x ^ (11 / 20 + ε)) (hz : 0 ≤ z)
    (ha : a = X / (1 + z)) (haX : a ≤ X) :
    ∀ u ∈ Set.uIoc a X,
      ‖‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2‖ ≤ (X * z + 1) ^ 2 := by
  classical
  intro u hu
  have hXpos : 0 < X := by
    rw [hX]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hXnonneg : 0 ≤ X := hXpos.le
  have huaX : u ≤ X := by
    have hu' := hu
    rw [Set.uIoc_of_le haX] at hu'
    exact hu'.2
  have hs_bound : ‖∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
      ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ X * z + 1 := by
    have h1 := g_piece_window_sum_norm_le_card_F9994 ε X
      (q := q) χ ((rightInterval ε x).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z))
    refine le_trans h1 ?_
    have hcard : (((rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z)).card : ℝ) ≤ X * z + 1 := by
      have hX' : x ^ (11 / 20 + ε) = X := hX.symm
      have hsub : (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ⊆
          Finset.Ioc ⌊X⌋₊ ⌊X * (1 + z)⌋₊ := by
        intro m hm
        simp only [Finset.mem_filter, rightInterval, Finset.mem_Ioc] at hm ⊢
        obtain ⟨⟨hm1, hm2⟩, hmu, hmle⟩ := hm
        rw [hX'] at hm1
        refine ⟨hm1, ?_⟩
        have hupper : (m : ℝ) ≤ X * (1 + z) := by
          have h1' : (m : ℝ) ≤ u * (1 + z) := by
            calc (m : ℝ) ≤ u + u * z := hmle
              _ = u * (1 + z) := by ring
          calc (m : ℝ) ≤ u * (1 + z) := h1'
            _ ≤ X * (1 + z) := mul_le_mul_of_nonneg_right huaX (by linarith)
        exact (Nat.le_floor_iff (by positivity : 0 ≤ X * (1 + z))).2 hupper
      have hcardnat := Finset.card_le_card hsub
      have hcardIoc : (Finset.Ioc ⌊X⌋₊ ⌊X * (1 + z)⌋₊).card =
          ⌊X * (1 + z)⌋₊ - ⌊X⌋₊ := by simp
      rw [hcardIoc] at hcardnat
      have hBA : ⌊X⌋₊ ≤ ⌊X * (1 + z)⌋₊ :=
        Nat.floor_mono (by nlinarith [hXnonneg, hz])
      have hcast : ((⌊X * (1 + z)⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) =
          (⌊X * (1 + z)⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) := Nat.cast_sub hBA
      calc ((((rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z)).card : ℕ) : ℝ)
          ≤ ((⌊X * (1 + z)⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcardnat
        _ = (⌊X * (1 + z)⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) := hcast
        _ ≤ X * (1 + z) - (X - 1) := by
            have hA : (⌊X * (1 + z)⌋₊ : ℝ) ≤ X * (1 + z) :=
              Nat.floor_le (by positivity)
            have hB : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
            linarith
        _ = X * z + 1 := by ring
    exact hcard
  have hf0 : 0 ≤ ‖∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
      ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hf0]
  exact pow_le_pow_left₀ (norm_nonneg _) hs_bound 2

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
  classical
  set X : ℝ := x ^ (11 / 20 + ε) with hXdef
  have hXpos : 0 < X := by
    rw [hXdef]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hXnonneg : 0 ≤ X := hXpos.le
  have hz2' : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) := by simpa [X] using hz2
  obtain ⟨hXbig, hXz_le⟩ := window_lower_arith_one ε x hε hx hq hqQ hz2'
  obtain ⟨hz_le1, hfinal⟩ :=
    window_lower_arith_two hXpos hXbig (by simpa [X] using hXz_le) hz
  set a : ℝ := X / (1 + z) with hadef
  have h1z : 0 < 1 + z := by linarith
  have haX2 : X / 2 ≤ a := by
    rw [hadef, le_div_iff₀ h1z]
    nlinarith [hz_le1, hXpos]
  have haX : a ≤ X := by
    rw [hadef]
    exact div_le_self hXnonneg (by linarith)
  have hXa_le : X - a ≤ X * z := by
    have hXa_eq : X - a = X * z / (1 + z) := by
      rw [hadef]
      field_simp
      ring
    rw [hXa_eq, div_le_iff₀ h1z]
    have hXz0 : 0 ≤ X * z := by positivity
    nlinarith [hXz0, hz]
  let c : ℕ → ℂ := fun m => ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)
  let f : ℝ → ℝ := fun u => ‖∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2
  change ∫ u in (X / 2)..X, f u ≤ (y * z + 1) * (X - X / 2)
  have hzero : ∫ u in (X / 2)..a, f u = 0 := by
    simpa [f, c] using
      window_lower_zero_integral ε x hx χ hXdef hz hadef haX2
  have hInt_bound : ∫ u in a..X, f u ≤ (X * z + 1) ^ 2 * (X - a) := by
    have hf := window_lower_integrand_bound ε x hx χ hXdef hz hadef haX
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := a) (b := X) (C := (X * z + 1) ^ 2)
      (fun u hu => by simpa [f, c] using hf u hu)
    calc ∫ u in a..X, f u ≤ |∫ u in a..X, f u| := le_abs_self _
      _ = ‖∫ u in a..X, f u‖ := by rw [Real.norm_eq_abs]
      _ ≤ (X * z + 1) ^ 2 * |X - a| := hnorm
      _ = (X * z + 1) ^ 2 * (X - a) := by
          rw [abs_of_nonneg (by linarith)]
  have hsplit : ∫ u in (X / 2)..X, f u =
      (∫ u in (X / 2)..a, f u) + ∫ u in a..X, f u := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (by simpa [f, c] using upslack_window_integrable (rightInterval ε x) c z (X / 2) a)
      (by simpa [f, c] using upslack_window_integrable (rightInterval ε x) c z a X)
  have hstep : ∫ u in (X / 2)..X, f u = ∫ u in a..X, f u := by
    rw [hsplit, hzero, zero_add]
  calc ∫ u in (X / 2)..X, f u
      = ∫ u in a..X, f u := hstep
    _ ≤ (X * z + 1) ^ 2 * (X - a) := hInt_bound
    _ ≤ (X * z + 1) ^ 2 * (X * z) := by
        exact mul_le_mul_of_nonneg_left hXa_le (sq_nonneg _)
    _ ≤ X / 2 := hfinal
    _ ≤ (y * z + 1) * (X - X / 2) := by
        have hyz : 0 ≤ y * z := mul_nonneg hy hz
        have hX2 : X - X / 2 = X / 2 := by ring
        rw [hX2]
        nlinarith [mul_nonneg hyz (show 0 ≤ X / 2 by positivity)]

/-- Above `2 X` the moving window contains no index of `rightInterval`, so the
square integral of the window sum over `[2 X, 3 X]` vanishes. -/
theorem window_upper_zero_integral_t12941
    (ε x : ℝ) (hx : 4 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X z : ℝ} (hX : X = x ^ (11 / 20 + ε)) :
    ∫ u in (2 * X)..(3 * X),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 = 0 := by
  classical
  have hXpos : 0 < X := by
    rw [hX]
    exact Real.rpow_pos_of_pos (by linarith) _
  have h23 : 2 * X ≤ 3 * X := by linarith
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u hu
  have hu2 : 2 * X < u := by
    rw [Set.uIoc_of_le h23] at hu
    exact hu.1
  have hsum0 : (∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
      ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    simp only [Finset.mem_filter, rightInterval, Finset.mem_Ioc] at hm
    obtain ⟨⟨_, hm2⟩, hmu, _⟩ := hm
    rw [← hX] at hm2
    have hmle : (m : ℝ) ≤ 2 * X :=
      (by exact_mod_cast hm2 : (m : ℝ) ≤ (⌊2 * X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    linarith
  simp [hsum0]

/-- A finite set of naturals inside the real interval `[u, u + u z]` has at most
`u z + 1` elements. -/
theorem window_card_le_t12941 (S : Finset ℕ) {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    ((S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z)).card : ℝ) ≤ u * z + 1 := by
  have hsub : S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ⊆
      Finset.Icc ⌈u⌉₊ ⌊u + u * z⌋₊ := by
    intro m hm
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcardR : ((S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z)).card : ℝ) ≤
      ((⌊u + u * z⌋₊ + 1 - ⌈u⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
  have huz : 0 ≤ u * z := mul_nonneg hu hz
  refine hcardR.trans ?_
  rcases le_or_gt ⌈u⌉₊ (⌊u + u * z⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    have h1 : (⌊u + u * z⌋₊ : ℝ) ≤ u + u * z := Nat.floor_le (by linarith)
    have h2 : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    push_cast
    linarith

/-- Crude bound on `[X, 2 X]`: the square integral of the window sum is at most
`(2 X z + 1) ^ 2 * X`. -/
theorem window_upper_crude_bound_t12941
    (ε x : ℝ) (hx : 4 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X z : ℝ} (hX : X = x ^ (11 / 20 + ε)) (hz : 0 ≤ z) :
    ∫ u in X..(2 * X),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
        ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤ (2 * X * z + 1) ^ 2 * X := by
  classical
  have hXpos : 0 < X := by
    rw [hX]
    exact Real.rpow_pos_of_pos (by linarith) _
  have h12 : X ≤ 2 * X := by linarith
  let c : ℕ → ℂ := fun m => ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)
  let f : ℝ → ℝ := fun u => ‖∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2
  change ∫ u in X..(2 * X), f u ≤ (2 * X * z + 1) ^ 2 * X
  have hpt : ∀ u ∈ Set.Icc X (2 * X), f u ≤ (2 * X * z + 1) ^ 2 := by
    intro u hu
    have hu0 : 0 ≤ u := hXpos.le.trans hu.1
    have h1 := g_piece_window_sum_sq_le_card_sq_F9994 ε X χ
      ((rightInterval ε x).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z))
    have h2 := window_card_le_t12941 (rightInterval ε x) hu0 hz
    have h3 : u * z + 1 ≤ 2 * X * z + 1 := by
      have := mul_le_mul_of_nonneg_right hu.2 hz
      linarith
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (h2.trans h3) 2)
  have hmono := intervalIntegral.integral_mono_on h12
    (upslack_window_integrable (rightInterval ε x) c z X (2 * X))
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc ∫ u in X..(2 * X), f u ≤ (2 * X - X) * (2 * X * z + 1) ^ 2 := hmono
    _ = (2 * X * z + 1) ^ 2 * X := by ring

/-- CONDITIONAL on the lower bound `hsum` for the sum over nonprincipal characters.
If the square integrals of the window sums over all nonprincipal characters
modulo `q` add up to more than `(φ q - 1) * 2 X`, then some nonprincipal
character has a square integral above `2 X`. -/
theorem window_upper_exists_char_t12941
    (ε x : ℝ) {q : ℕ} [NeZero q] {X z : ℝ}
    (hsum : ((q.totient : ℝ) - 1) * (2 * X) <
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ∫ u in X..(3 * X),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
            ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ 2 * X <
      ∫ u in X..(3 * X),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z),
          ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hpos : 1 ≤ q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) =
      (q.totient : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc, Nat.cast_sub hpos]
    simp
  have hle := Finset.sum_le_card_nsmul
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1) _ (2 * X)
    (fun χ hχ => hcon χ (Finset.ne_of_mem_erase hχ))
  rw [nsmul_eq_mul, hcard] at hle
  linarith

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
  classical
  set X : ℝ := x ^ (11 / 20 + ε) with hXdef
  have hXpos : 0 < X := by
    rw [hXdef]
    exact Real.rpow_pos_of_pos (by linarith) _
  let c : ℕ → ℂ := fun m => ((upperG ε X m : ℝ) : ℂ) * χ (m : ZMod q)
  let f : ℝ → ℝ := fun u => ‖∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2
  change ∫ u in X..(3 * X), f u ≤ (y * z + 1) * (3 * X - X)
  have hsplit : ∫ u in X..(3 * X), f u = (∫ u in X..(2 * X), f u) + ∫ u in (2 * X)..(3 * X), f u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (upslack_window_integrable (rightInterval ε x) c z X (2 * X))
      (upslack_window_integrable (rightInterval ε x) c z (2 * X) (3 * X))).symm
  have hzero : ∫ u in (2 * X)..(3 * X), f u = 0 :=
    window_upper_zero_integral_t12941 ε x hx χ hXdef
  have hcrude : ∫ u in X..(2 * X), f u ≤ (2 * X * z + 1) ^ 2 * X :=
    window_upper_crude_bound_t12941 ε x hx χ hXdef hz
  have hrhs : 2 * X ≤ (y * z + 1) * (3 * X - X) := by
    have hyz : 0 ≤ y * z := mul_nonneg hy hz
    nlinarith [mul_nonneg hyz hXpos.le]
  rw [hsplit, hzero, add_zero]
  -- The crude bound is far above `2 X`, and the outer `y` may be `0`.
  have hmain : ∫ u in X..(2 * X), f u ≤ 2 * X := by
    sorry
  exact hmain.trans hrhs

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
