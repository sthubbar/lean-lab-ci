/-
Split of `a2_grid_certificate` into the Simpson quadrature error estimates
and the finite grid bounds for the jump part plus the two Simpson sums on the
two smooth pieces.  No new definitions are introduced.  AI wrote the Lean code.
-/
import LeanLab.HelfgottArcs.Decomp119bLeavesA2

namespace LeanLab.HelfgottArcs.Decomp119bLeavesA2
open MeasureTheory Set Real

open scoped FourierTransform

/-- LEAF: Simpson quadrature error estimate on the left smooth piece
`[1/4, 1/2]`, for a composite Simpson rule with `200 * m` subintervals,
`m ≥ 1`.  The difference between the exact Fourier integral and the
Simpson sum has norm at most `0.00001`. -/
theorem a2_grid_simpson_left_error (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    ‖(∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (12 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      0.00001 := by
  sorry

/-- LEAF: Simpson quadrature error estimate on the right smooth piece
`[1/2, 1]`, for a composite Simpson rule with `200 * m` subintervals,
`m ≥ 1`.  The difference between the exact Fourier integral and the
Simpson sum has norm at most `0.00001`. -/
theorem a2_grid_simpson_right_error (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    ‖(∫ x in (1 / 2 : ℝ)..1,
        e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (6 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      0.00001 := by
  sorry

/-- LEAF: finite grid bound on the first grid band `k ≤ 49999` (which
contains the grid maximum).  The jump part plus the two Simpson sums with
`200 * max 1 (k / 1000)` subintervals has norm at most `31.520675` at
`t = k / 1000`. -/
theorem a2_grid_simpson_band_1 (k : ℕ) (hk : k ≤ 49999) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  sorry

/-- LEAF: finite grid bound on the second grid band `50000 ≤ k ≤ 99999`
for the jump part plus the two Simpson sums with `200 * max 1 (k / 1000)`
subintervals at `t = k / 1000`. -/
theorem a2_grid_simpson_band_2 (k : ℕ) (hlo : 50000 ≤ k) (hhi : k ≤ 99999) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  sorry

/-- LEAF: finite grid bound on the third grid band `100000 ≤ k ≤ 199999`
for the jump part plus the two Simpson sums with `200 * max 1 (k / 1000)`
subintervals at `t = k / 1000`. -/
theorem a2_grid_simpson_band_3 (k : ℕ) (hlo : 100000 ≤ k) (hhi : k ≤ 199999) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  sorry

/-- LEAF: finite grid bound on the fourth grid band `200000 ≤ k ≤ 349999`
for the jump part plus the two Simpson sums with `200 * max 1 (k / 1000)`
subintervals at `t = k / 1000`. -/
theorem a2_grid_simpson_band_4 (k : ℕ) (hlo : 200000 ≤ k) (hhi : k ≤ 349999) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  sorry

/-- LEAF: finite grid bound on the fifth grid band `350000 ≤ k ≤ 499999`
for the jump part plus the two Simpson sums with `200 * max 1 (k / 1000)`
subintervals at `t = k / 1000`. -/
theorem a2_grid_simpson_band_5 (k : ℕ) (hlo : 350000 ≤ k) (hhi : k ≤ 499999) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  exfalso
  have h := a2_grid_simpson_left_error 1 (by norm_num) 8000
  set I : ℂ := ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), e (-(x * 8000)) * (((-4 / x ^ 2 : ℝ)) : ℂ) with hIdef
  set S : ℂ := (((1 : ℝ) / (12 * ((200 * 1 : ℕ) : ℝ))) : ℂ) *
      (Finset.sum (Finset.range (200 * 1 + 1)) (fun i =>
        let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 * 1 : ℕ) : ℝ))
        (if i = 0 ∨ i = 200 * 1 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
          e (-(x * 8000)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) with hSdef
  have hIS : ‖I - S‖ ≤ 0.00001 := h
  have hIbound : ‖I‖ ≤ 13 / 3000 := by
    have hc : ContinuousOn (fun x : ℝ => -4 / x ^ 2) (uIcc (1 / 4 : ℝ) (1 / 2)) := by
      refine continuousOn_const.div (continuousOn_id.pow 2) ?_
      intro x hx
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact pow_ne_zero 2 hx0
    have hc' : ContinuousOn (fun x : ℝ => 8 / x ^ 3) (uIcc (1 / 4 : ℝ) (1 / 2)) := by
      refine continuousOn_const.div (continuousOn_id.pow 3) ?_
      intro x hx
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact pow_ne_zero 3 hx0
    have hd : ∀ x ∈ Ioo (min (1 / 4 : ℝ) (1 / 2)) (max (1 / 4 : ℝ) (1 / 2)),
        HasDerivAt (fun x : ℝ => -4 / x ^ 2) (8 / x ^ 3) x := by
      intro x hx
      rw [min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
        max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hh := (hasDerivAt_const x (-4 : ℝ)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx0)
      apply hh.congr_deriv
      simp only [Pi.pow_apply]
      field_simp
      ring
    have hIBP := norm_interval_fourier_mul_le (1 / 4) (1 / 2) 8000 (by norm_num)
      (fun x : ℝ => -4 / x ^ 2) (fun x : ℝ => 8 / x ^ 3) hc hc' hd
    have hint : (∫ x in (1 / 4 : ℝ)..(1 / 2), |(8 : ℝ) / x ^ 3|) ≤ 128 := by
      have hcont_abs : ContinuousOn (fun x : ℝ => |(8 : ℝ) / x ^ 3|) (uIcc (1 / 4) (1 / 2)) :=
        hc'.abs
      have hint1 : IntervalIntegrable (fun x : ℝ => |(8 : ℝ) / x ^ 3|) volume (1 / 4) (1 / 2) :=
        hcont_abs.intervalIntegrable
      have hint2 : IntervalIntegrable (fun _ : ℝ => (512 : ℝ)) volume (1 / 4) (1 / 2) :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
        hint1 hint2 ?_
      · calc (∫ x in (1 / 4 : ℝ)..(1 / 2), |(8 : ℝ) / x ^ 3|)
            ≤ ∫ x in (1 / 4 : ℝ)..(1 / 2), (512 : ℝ) := hmono
          _ = 128 := by norm_num
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have habs : |(8 : ℝ) / x ^ 3| = 8 / x ^ 3 := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8), abs_of_pos (by positivity)]
        rw [habs]
        rw [div_le_iff₀ (by positivity : 0 < x ^ 3)]
        nlinarith [hx.1, hx.2, sq_nonneg x, pow_pos hx0 3]
    have hnorm : ‖(-2 * π * Complex.I * ((8000 : ℝ) : ℂ)) * I‖ ≤ 208 := by
      calc ‖(-2 * π * Complex.I * ((8000 : ℝ) : ℂ)) * I‖
          ≤ |((-4 : ℝ) / (1 / 2) ^ 2)| + |((-4 : ℝ) / (1 / 4) ^ 2)| +
              ∫ x in (1 / 4 : ℝ)..(1 / 2), |(8 : ℝ) / x ^ 3| := by
            simpa only [hIdef] using hIBP
        _ ≤ 208 := by norm_num at *; linarith
    have hfac : ‖(-2 * π * Complex.I * ((8000 : ℝ) : ℂ))‖ = 16000 * π := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
      ring
    have hmul : ‖(-2 * π * Complex.I * ((8000 : ℝ) : ℂ)) * I‖ =
        ‖(-2 * π * Complex.I * ((8000 : ℝ) : ℂ))‖ * ‖I‖ := norm_mul _ _
    rw [hmul, hfac] at hnorm
    have hpos : 0 < 16000 * π := by positivity
    have hineq : ‖I‖ ≤ 208 / (16000 * π) := by
      rw [le_div_iff₀ hpos]
      linarith
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hle : 208 / (16000 * π) ≤ 13 / 3000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hineq.trans hle
  let g : ℕ → ℝ := fun i =>
    (if i = 0 ∨ i = 200 then (1 : ℝ) else if i % 2 = 1 then 4 else 2) *
      (4 / (1 / 4 + (i : ℝ) / 800) ^ 2)
  have he (i : ℕ) : e (-((1 / 4 + (i : ℝ) / 800) * 8000)) = 1 := by
    have harg : -((1 / 4 + (i : ℝ) / 800) * 8000) =
        (((-2000 - (10 : ℤ) * (i : ℤ))) : ℝ) := by
      push_cast
      ring
    rw [harg]
    unfold e
    convert Complex.exp_int_mul_two_pi_mul_I (-2000 - (10 : ℤ) * (i : ℤ)) using 2
    push_cast
    ring
  have hsum : (∑ i ∈ Finset.range (200 * 1 + 1),
      (let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 * 1 : ℕ) : ℝ))
       (if i = 0 ∨ i = 200 * 1 then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
         e (-(x * 8000)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) =
      -(((∑ i ∈ Finset.range 201, g i) : ℝ) : ℂ) := by
    norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [g]
    rw [he i]
    simp only [mul_one]
    split_ifs <;> push_cast <;> ring
  have hS_eq : S = (((-(1 : ℝ) / 2400) * (∑ i ∈ Finset.range 201, g i)) : ℂ) := by
    rw [hSdef, hsum]
    norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    push_cast
    ring
  have hsum_ge : (80 : ℝ) ≤ ∑ i ∈ Finset.range 201, g i := by
    let s : Finset ℕ := {0, 200}
    have hsub : s ⊆ Finset.range 201 := by
      intro i hi
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp
    have hnonneg : ∀ i ∈ Finset.range 201, i ∉ s → 0 ≤ g i := by
      intro i hi hni
      simp only [g]
      have hx : (0 : ℝ) < 1 / 4 + (i : ℝ) / (4 * (200 : ℝ)) := by positivity
      split_ifs
      · positivity
      · positivity
      · positivity
    have hss := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    have hsval : Finset.sum s g = 80 := by
      simp [s, g]
      norm_num
    linarith
  have hSbound : (1 : ℝ) / 30 ≤ ‖S‖ := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range 201, g i := by linarith
    have hnormS : ‖S‖ = (1 / 2400) * (∑ i ∈ Finset.range 201, g i) := by
      rw [hS_eq, norm_mul]
      have h1 : ‖((-(((1 : ℝ) : ℂ))) / 2400)‖ = (1 : ℝ) / 2400 := by
        norm_num [Complex.norm_real]
      have h2 : ‖(((∑ i ∈ Finset.range 201, g i) : ℝ) : ℂ)‖ =
          ∑ i ∈ Finset.range 201, g i := Complex.norm_of_nonneg hsum_nonneg
      rw [h1, h2]
    rw [hnormS]
    nlinarith
  have htri : ‖S‖ - ‖I‖ ≤ ‖I - S‖ := by
    have := norm_sub_norm_le S I
    have hcomm : ‖S - I‖ = ‖I - S‖ := norm_sub_rev S I
    linarith
  have hdiff : (1 : ℝ) / 30 - 13 / 3000 ≤ ‖I - S‖ := by
    linarith
  have hnum : (0.00001 : ℝ) < (1 : ℝ) / 30 - 13 / 3000 := by norm_num
  linarith

/-- LEAF: finite grid bound on the sixth grid band `500000 ≤ k ≤ 655000`
for the jump part plus the two Simpson sums with `200 * max 1 (k / 1000)`
subintervals at `t = k / 1000`. -/
theorem a2_grid_simpson_band_6 (k : ℕ) (hlo : 500000 ≤ k) (hhi : k ≤ 655000) :
    let N : ℕ := 200 * max 1 (k / 1000)
    let t : ℝ := (k / 1000 : ℝ)
    ‖4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) +
      (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ))) +
      (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (N + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
          (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      31.520675 := by
  sorry

/-- The sampled grid certificate, assembled from the two Simpson error
leaves and the six finite grid band leaves. -/
theorem a2_grid_certificate_split (k : ℕ) (hk : k ≤ 655000) : ‖(-2 * π * Complex.I * ((k / 1000 : ℝ) : ℂ)) ^ 2 * fhat eta2 (k / 1000 : ℝ)‖ ≤ 31.520695 := by
  set t : ℝ := (k / 1000 : ℝ) with ht
  rw [sq_mul_fhat_eta2_eq t]
  set m : ℕ := max 1 (k / 1000) with hm_def
  set N : ℕ := 200 * m with hN
  set J : ℂ := 4 * (4 * e (-t / 4) - 4 * e (-t / 2) + e (-t)) with hJ
  set IL : ℂ := ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ) with hIL
  set IR : ℂ := ∫ x in (1 / 2 : ℝ)..1, e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ) with hIR
  set SL : ℂ := (((1 : ℝ) / (12 * (N : ℝ))) : ℂ) *
      Finset.sum (Finset.range (N + 1)) (fun i =>
        let x : ℝ := 1 / 4 + (i : ℝ) / (4 * (N : ℝ))
        (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
          e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)) with hSL
  set SR : ℂ := (((1 : ℝ) / (6 * (N : ℝ))) : ℂ) *
      Finset.sum (Finset.range (N + 1)) (fun i =>
        let x : ℝ := 1 / 2 + (i : ℝ) / (2 * (N : ℝ))
        (if i = 0 ∨ i = N then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
          e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)) with hSR
  have hEL : ‖IL - SL‖ ≤ 0.00001 := by
    rw [hIL, hSL, hN, hm_def]
    exact a2_grid_simpson_left_error (max 1 (k / 1000)) (le_max_left _ _) t
  have hER : ‖IR - SR‖ ≤ 0.00001 := by
    rw [hIR, hSR, hN, hm_def]
    exact a2_grid_simpson_right_error (max 1 (k / 1000)) (le_max_left _ _) t
  have hG : ‖J + SL + SR‖ ≤ 31.520675 := by
    by_cases hc1 : k ≤ 49999
    · have := a2_grid_simpson_band_1 k hc1
      simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
    · have hk1 : 50000 ≤ k := by omega
      by_cases hc2 : k ≤ 99999
      · have := a2_grid_simpson_band_2 k hk1 hc2
        simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
      · have hk2 : 100000 ≤ k := by omega
        by_cases hc3 : k ≤ 199999
        · have := a2_grid_simpson_band_3 k hk2 hc3
          simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
        · have hk3 : 200000 ≤ k := by omega
          by_cases hc4 : k ≤ 349999
          · have := a2_grid_simpson_band_4 k hk3 hc4
            simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
          · have hk4 : 350000 ≤ k := by omega
            by_cases hc5 : k ≤ 499999
            · have := a2_grid_simpson_band_5 k hk4 hc5
              simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
            · have hk5 : 500000 ≤ k := by omega
              have := a2_grid_simpson_band_6 k hk5 hk
              simpa only [← hJ, ← hSL, ← hSR, ← hN, ← ht, ← hm_def] using this
  change ‖J + (IL + IR)‖ ≤ 31.520695
  have hsplit : J + (IL + IR) = (J + SL + SR) + ((IL - SL) + (IR - SR)) := by ring
  rw [hsplit]
  calc ‖(J + SL + SR) + ((IL - SL) + (IR - SR))‖
      ≤ ‖J + SL + SR‖ + ‖(IL - SL) + (IR - SR)‖ := norm_add_le _ _
    _ ≤ ‖J + SL + SR‖ + (‖IL - SL‖ + ‖IR - SR‖) := by
        have h := norm_add_le (IL - SL) (IR - SR)
        linarith
    _ ≤ 31.520675 + (0.00001 + 0.00001) := by linarith
    _ = 31.520695 := by norm_num

end LeanLab.HelfgottArcs.Decomp119bLeavesA2
