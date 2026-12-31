/-
Split of `a2_grid_certificate` into the Simpson quadrature error estimates
and the finite grid bounds for the jump part plus the two Simpson sums on the
two smooth pieces.  No new definitions are introduced.  AI wrote the Lean code.
-/
import LeanLab.HelfgottArcs.Decomp119bLeavesA2
import LeanLab.HelfgottArcs.A2GridSimpsonDeriv

namespace LeanLab.HelfgottArcs.Decomp119bLeavesA2
open MeasureTheory Set Real

open scoped FourierTransform

/-- LEAF: RETIRED, FALSE as stated, do not prove, use the _bounded theorem.
Simpson quadrature error estimate on the left smooth piece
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

/-- LEAF: Simpson quadrature error estimate on the left smooth piece
`[1/4, 1/2]`, for a composite Simpson rule with `200 * m` subintervals,
`m ≥ 1`, and `0 ≤ t ≤ m + 1`.  The difference between the exact Fourier
integral and the Simpson sum has norm at most `0.00001`. -/
theorem a2_grid_simpson_left_error_bounded (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1) :
    ‖(∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (12 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      0.00001 := by
  let f : ℝ → ℂ := fun x => e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)
  have hC : ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), ContDiffAt ℝ 4 f x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hfun : f = fun y : ℝ => e (-(y * t)) * ((-4 : ℂ) / (y : ℂ) ^ 2) := by
      funext y
      simp only [f]
      congr 1
      have h : (-4 / y ^ 2 : ℝ) = (-4) * (y ^ 2)⁻¹ := by ring
      rw [h]
      push_cast
      ring
    rw [hfun]
    exact (a2_contDiff_e_neg_mul t).contDiffAt.mul
      (a2_contDiffAt_const_div_sq (-4) (ne_of_gt hxpos))
  have hder : ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2),
      ‖iteratedDeriv 4 f x‖ ≤ 20000000 * (m : ℝ) ^ 4 := by
    intro x hx
    simpa only [f] using a2_iteratedDeriv_four_left_bound t m hm ht0 htm hx.1
  have hmain := a2_simpson_error_bound f (1 / 4) (1 / 2) (20000000 * (m : ℝ) ^ 4)
    (by norm_num) (by positivity) m hm hC hder
  have hNne : ((200 * m : ℕ) : ℝ) ≠ 0 := by
    have hN : 0 < 200 * m := Nat.mul_pos (by norm_num) hm
    exact_mod_cast (ne_of_gt hN)
  have hcoef : ((((1 / 2 : ℝ) - 1 / 4) / (3 * ((200 * m : ℕ) : ℝ))) : ℝ) =
      (1 : ℝ) / (12 * ((200 * m : ℕ) : ℝ)) := by
    field_simp [hNne]
    ring
  have harg : ∀ i : ℕ,
      1 / 4 + (i : ℝ) * (((1 / 2 : ℝ) - 1 / 4) / ((200 * m : ℕ) : ℝ)) =
      1 / 4 + (i : ℝ) / (4 * ((200 * m : ℕ) : ℝ)) := by
    intro i
    field_simp [hNne]
    ring
  have hmain_target : ‖(∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), f x) -
      (((1 : ℝ) / (12 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (∑ i ∈ Finset.range (200 * m + 1),
          (if i = 0 ∨ i = 200 * m then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (1 / 4 + (i : ℝ) / (4 * ((200 * m : ℕ) : ℝ))))‖ ≤
      2 * ((1 / 2 : ℝ) - 1 / 4) * (20000000 * (m : ℝ) ^ 4) *
        ((((1 / 2 : ℝ) - 1 / 4) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
    simpa only [hcoef, harg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, mul_assoc] using hmain
  have hmain_expr : ‖(∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (12 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 4 + (i : ℝ) / (4 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((-4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      2 * ((1 / 2 : ℝ) - 1 / 4) * (20000000 * (m : ℝ) ^ 4) *
        ((((1 / 2 : ℝ) - 1 / 4) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
    simpa only [f, mul_assoc, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one] using hmain_target
  refine hmain_expr.trans ?_
  have hmne : (m : ℝ) ≠ 0 := by positivity
  have hN200 : ((200 * m : ℕ) : ℝ) = 200 * (m : ℝ) := by push_cast; ring
  rw [hN200]
  field_simp [hmne]
  norm_num

/-- LEAF: RETIRED, FALSE as stated, do not prove, use the _bounded theorem.
Simpson quadrature error estimate on the right smooth piece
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

/-- LEAF: Simpson quadrature error estimate on the right smooth piece
`[1/2, 1]`, for a composite Simpson rule with `200 * m` subintervals,
`m ≥ 1`, and `0 ≤ t ≤ m + 1`.  The difference between the exact Fourier
integral and the Simpson sum has norm at most `0.00001`. -/
theorem a2_grid_simpson_right_error_bounded (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1) :
    ‖(∫ x in (1 / 2 : ℝ)..1,
        e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (6 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      0.00001 := by
  let f : ℝ → ℂ := fun x => e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)
  have hC : ∀ x ∈ Icc (1 / 2 : ℝ) 1, ContDiffAt ℝ 4 f x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hfun : f = fun y : ℝ => e (-(y * t)) * ((4 : ℂ) / (y : ℂ) ^ 2) := by
      funext y
      simp only [f]
      congr 1
      have h : (4 / y ^ 2 : ℝ) = 4 * (y ^ 2)⁻¹ := by ring
      rw [h]
      push_cast
      ring
    rw [hfun]
    exact (a2_contDiff_e_neg_mul t).contDiffAt.mul
      (a2_contDiffAt_const_div_sq 4 (ne_of_gt hxpos))
  have hder : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
      ‖iteratedDeriv 4 f x‖ ≤ 1600000 * (m : ℝ) ^ 4 := by
    intro x hx
    simpa only [f] using a2_iteratedDeriv_four_right_bound t m hm ht0 htm hx.1
  have hmain := a2_simpson_error_bound f (1 / 2) 1 (1600000 * (m : ℝ) ^ 4)
    (by norm_num) (by positivity) m hm hC hder
  have hNne : ((200 * m : ℕ) : ℝ) ≠ 0 := by
    have hN : 0 < 200 * m := Nat.mul_pos (by norm_num) hm
    exact_mod_cast (ne_of_gt hN)
  have hcoef : ((((1 : ℝ) - 1 / 2) / (3 * ((200 * m : ℕ) : ℝ))) : ℝ) =
      (1 : ℝ) / (6 * ((200 * m : ℕ) : ℝ)) := by
    field_simp [hNne]
    ring
  have harg : ∀ i : ℕ,
      1 / 2 + (i : ℝ) * (((1 : ℝ) - 1 / 2) / ((200 * m : ℕ) : ℝ)) =
      1 / 2 + (i : ℝ) / (2 * ((200 * m : ℕ) : ℝ)) := by
    intro i
    field_simp [hNne]
    ring
  have hmain_target : ‖(∫ x in (1 / 2 : ℝ)..1, f x) -
      (((1 : ℝ) / (6 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (∑ i ∈ Finset.range (200 * m + 1),
          (if i = 0 ∨ i = 200 * m then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (1 / 2 + (i : ℝ) / (2 * ((200 * m : ℕ) : ℝ))))‖ ≤
      2 * ((1 : ℝ) - 1 / 2) * (1600000 * (m : ℝ) ^ 4) *
        ((((1 : ℝ) - 1 / 2) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
    simpa only [hcoef, harg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, mul_assoc] using hmain
  have hmain_expr : ‖(∫ x in (1 / 2 : ℝ)..1,
        e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)) -
      (((1 : ℝ) / (6 * ((200 * m : ℕ) : ℝ))) : ℂ) *
        (Finset.sum (Finset.range (200 * m + 1)) (fun i =>
          let x : ℝ := 1 / 2 + (i : ℝ) / (2 * ((200 * m : ℕ) : ℝ))
          (if i = 0 ∨ i = 200 * m then (1 : ℂ) else if i % 2 = 1 then 4 else 2) *
            e (-(x * t)) * (((4 / x ^ 2 : ℝ)) : ℂ)))‖ ≤
      2 * ((1 : ℝ) - 1 / 2) * (1600000 * (m : ℝ) ^ 4) *
        ((((1 : ℝ) - 1 / 2) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
    simpa only [f, mul_assoc, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one] using hmain_target
  refine hmain_expr.trans ?_
  have hmne : (m : ℝ) ≠ 0 := by positivity
  have hN200 : ((200 * m : ℕ) : ℝ) = 200 * (m : ℝ) := by push_cast; ring
  rw [hN200]
  field_simp [hmne]
  norm_num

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
  sorry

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
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htm_max : t ≤ ((max 1 (k / 1000) : ℕ) : ℝ) + 1 := by
    rw [ht]
    have hmod : k % 1000 < 1000 := Nat.mod_lt k (by norm_num)
    have hdecomp := Nat.div_add_mod k 1000
    have hlt_nat : k < 1000 * (k / 1000 + 1) := by omega
    have hltR : (k : ℝ) < 1000 * (((k / 1000 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt_nat
    have hdivlt : (k : ℝ) / 1000 < ((k / 1000 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [hltR]
    have hle : ((k / 1000 : ℕ) : ℝ) ≤ ((max 1 (k / 1000) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 1 (k / 1000)
    linarith
  have hEL : ‖IL - SL‖ ≤ 0.00001 := by
    rw [hIL, hSL, hN, hm_def]
    exact a2_grid_simpson_left_error_bounded (max 1 (k / 1000)) (le_max_left _ _) t
      ht0 htm_max
  have hER : ‖IR - SR‖ ≤ 0.00001 := by
    rw [hIR, hSR, hN, hm_def]
    exact a2_grid_simpson_right_error_bounded (max 1 (k / 1000)) (le_max_left _ _) t
      ht0 htm_max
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
