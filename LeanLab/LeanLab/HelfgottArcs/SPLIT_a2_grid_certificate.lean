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
