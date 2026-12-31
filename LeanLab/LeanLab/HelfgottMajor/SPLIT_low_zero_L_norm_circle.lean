import LeanLab.HelfgottMajor.SPLIT_low_zero_deriv_bounds_thirteen_seventeen
import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle_helpers_k7q2
import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle_q17main_w4n9c

/-!
# Split of the disk size leaves at conductors `13` and `17` by maximum modulus, burst 20261129 S3

The file `SPLIT_low_zero_deriv_bounds_thirteen_seventeen` reduces the derivative enclosures
used in Platt's isolation of one low zero of `L(s, χ)` for `χ` primitive modulo `13`,
respectively `17`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56, to the size LEAFs
`thirteen_L_norm_le` and `seventeen_L_norm_le`: `|L(w, χ)| ≤ 5` on the closed disk
`|w - c| ≤ 101/100`, at `c = 1/2 + 0.88396 i`, respectively `c = 1/2 + 0.39131 i`.

Here each is split by the maximum modulus principle, PROVED: `L` is entire for a nontrivial
character, and Mathlib `Complex.norm_le_of_forall_mem_frontier_norm_le` on the bounded open
ball `ball c (101/100)`, with `frontier_ball` and `closure_ball`, reduces the closed disk to its
boundary circle `|w - c| = 101/100`.

The circle bound is then split by grid plus Lipschitz along the angle, PROVED: writing
`w = c + R e^{iθ}` with `θ = arg (w - c)` and `k = round (θ N / π)`, the grid angle `π k / N`
with `|k| ≤ N` is within `π / (2N)` of `θ`, and the mean value inequality for
`t ↦ f (c + R e^{it})`, whose derivative has norm `R |f'(c + R e^{it})|`, gives
`|f(w)| ≤ B + R D π / (2N)` from `|f'| ≤ D` on the circle and `|f| ≤ B` at the grid points.
With `R = 101/100`, `N = 16`, `D = 10`, `B = 7/2` and `π ≤ 4` this is `≤ 7/2 + 1.2625 ≤ 5`.

What remains is two LEAFs per conductor, keeping the parent hypotheses: the derivative bound
`|L'(z)| ≤ 10` for `|z - c| = 101/100`, and the grid bound `|L(c + (101/100) e^{iπk/16})| ≤ 7/2`
for the `33` integers `|k| ≤ 16`. Numerically, mpmath at 15 digits, for the character with the
zero, the maximum of `|L'|` on the circle is `≈ 3.7544` at conductor `13` and `≈ 2.6398` at
conductor `17`, on 200 points, and the grid maxima are `≈ 1.8801` and `≈ 1.4101`.

The twins `thirteen_L_norm_le_of_leaves` and `seventeen_L_norm_le_of_leaves` have exactly the
statements of the two parent leaves, checked by `type_of%` and `rfl`. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Metric Real Set
open MeasureTheory Filter Topology HurwitzZeta

variable {q : ℕ} [NeZero q]

/-- Maximum modulus on a closed disk: if `f` is entire, `R > 0`, and `‖f w‖ ≤ M` whenever
`‖w - c‖ = R`, then `‖f w‖ ≤ M` whenever `‖w - c‖ ≤ R`. Proved, from Mathlib
`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball c R`. -/
theorem norm_le_of_forall_sphere (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ = R → ‖f w‖ ≤ M) (w : ℂ) (hw : ‖w - c‖ ≤ R) :
    ‖f w‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c R) isBounded_ball
    hf.diffContOnCl (fun z hz => ?_) ?_
  · rw [frontier_ball c hR.ne'] at hz
    exact hM z (by simpa [mem_sphere_iff_norm] using hz)
  · rw [closure_ball c hR.ne']
    simpa [mem_closedBall, dist_eq_norm] using hw

/-- Grid plus Lipschitz along the angle on a circle: if `f` is entire, `R > 0`, `N > 0`,
`‖f' z‖ ≤ D` whenever `‖z - c‖ = R`, and `‖f (c + R e^{iπk/N})‖ ≤ B` for every integer `k`
with `|k| ≤ N`, then `‖f w‖ ≤ B + R D π / (2N)` whenever `‖w - c‖ = R`. Proved, by the nearest
grid angle to `arg (w - c)` and the mean value inequality for `t ↦ f (circleMap c R t)`. -/
theorem norm_le_on_sphere_of_grid (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R D B : ℝ}
    (N : ℕ) (hN : 0 < N) (hR : 0 < R)
    (hD : ∀ z, ‖z - c‖ = R → ‖deriv f z‖ ≤ D)
    (hB : ∀ k : ℤ, |k| ≤ N → ‖f (circleMap c R (π * k / N))‖ ≤ B)
    (w : ℂ) (hw : ‖w - c‖ = R) : ‖f w‖ ≤ B + R * D * (π / (2 * N)) := by
  set θ := arg (w - c) with hθ
  have hwθ : circleMap c R θ = w := by
    have h := norm_mul_exp_arg_mul_I (w - c)
    rw [hw] at h
    simp only [circleMap]
    rw [h]; ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set x := θ * N / π with hx
  set k := round x with hk
  have hxk : |x - k| ≤ 1 / 2 := abs_sub_round x
  have hxN : |x| ≤ N := by
    rw [hx, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hNr]
    rw [div_le_iff₀ pi_pos]
    have := abs_arg_le_pi (w - c)
    nlinarith
  have hkN : |k| ≤ (N : ℤ) := by
    have h1 : |(k : ℝ)| < (N : ℝ) + 1 := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) x
      rw [abs_sub_comm] at hxk
      linarith
    have h2 : |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by push_cast; rfl
    rw [h2] at h1
    have h3 : (|k| : ℤ) < (N : ℤ) + 1 := by exact_mod_cast h1
    omega
  have hdist : |θ - π * k / N| ≤ π / (2 * N) := by
    have : θ - π * k / N = (π / N) * (x - k) := by
      rw [hx]; field_simp
    rw [this, abs_mul, abs_of_pos (div_pos pi_pos hNr)]
    calc π / N * |x - k| ≤ π / N * (1 / 2) :=
          mul_le_mul_of_nonneg_left hxk (div_pos pi_pos hNr).le
      _ = π / (2 * N) := by field_simp
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (circleMap c R 0) (by
    have := circleMap_mem_sphere c hR.le 0
    simpa [mem_sphere_iff_norm] using this))
  have hmvt : ‖f (circleMap c R θ) - f (circleMap c R (π * k / N))‖ ≤
      R * D * ‖θ - π * k / N‖ := by
    have hder : ∀ t : ℝ, HasDerivAt (fun t => f (circleMap c R t))
        (deriv f (circleMap c R t) * (circleMap 0 R t * I)) t := fun t =>
      (hf (circleMap c R t)).hasDerivAt.comp t (hasDerivAt_circleMap c R t)
    refine (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hder t).differentiableAt) (fun t _ => ?_) (Set.mem_univ _) (Set.mem_univ _)
    rw [(hder t).deriv, norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hR, mul_comm R D]
    exact mul_le_mul_of_nonneg_right (hD _ (by
      have := circleMap_mem_sphere c hR.le t
      simpa [mem_sphere_iff_norm] using this)) hR.le
  rw [hwθ] at hmvt
  have hg := hB k hkN
  calc ‖f w‖ = ‖(f w - f (circleMap c R (π * k / N))) + f (circleMap c R (π * k / N))‖ := by
        ring_nf
    _ ≤ ‖f w - f (circleMap c R (π * k / N))‖ + ‖f (circleMap c R (π * k / N))‖ :=
        norm_add_le _ _
    _ ≤ R * D * ‖θ - π * k / N‖ + B := add_le_add hmvt hg
    _ ≤ R * D * (π / (2 * N)) + B := by
        have := mul_le_mul_of_nonneg_left
          (show ‖θ - π * k / N‖ ≤ π / (2 * N) by rw [Real.norm_eq_abs]; exact hdist)
          (mul_nonneg hR.le hD0)
        linarith
    _ = B + R * D * (π / (2 * N)) := by ring

/-! ## Conductor `13`, centre `c = 1/2 + 0.88396 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, derivative of `L` on a circle, the Lipschitz input of a grid
bound: for `χ` primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.88396 i`, `|L'(z, χ)| ≤ 10` for every `z` with `|z - c| = 101/100`. Numerically, mpmath at
15 digits, for the character with `χ(2) = exp(5πi/6)`, the one with a zero in the small disk, the
maximum of `|L'|` on that circle is `≈ 3.7544` on 200 points. Class MEDIUM: a certified bound
for `L'` on a circle, for instance by a Cauchy estimate on a larger circle. -/
theorem thirteen_L_deriv_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  sorry

set_option maxHeartbeats 8000000 in
private theorem grid_bound_13_k7q2 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (ρ₀ : ℂ) (hLρ : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hdρ : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (kk : ℤ) (hkk : |kk| ≤ 16) :
    ‖DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * kk / 16))‖ ≤ 49 / 20 := by
  -- basic constants and rational pair operations
  let tQ : ℚ := 88396 / 100000
  let cQ : ℚ × ℚ := (1 / 2, tQ)
  let cC : ℂ := ⟨(1 / 2 : ℝ), (88396 / 100000 : ℝ)⟩
  let Rrad : ℝ := 101 / 100
  let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
  let gadd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 + w.1, z.2 + w.2)
  let gsub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1 - w.1, z.2 - w.2)
  let gscale : ℚ → ℚ × ℚ → ℚ × ℚ := fun r z => (r * z.1, r * z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z m => Nat.rec (1, 0) (fun _ acc => gmul z acc) m
  let ginv : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
  let DQ : ℚ := 16777216
  let roundD : ℚ × ℚ → ℚ × ℚ := fun z => ((⌊DQ * z.1⌋ : ℚ) / DQ, (⌊DQ * z.2⌋ : ℚ) / DQ)
  let ltab : ℕ → ℚ := fun n => match n with
      | 1 => ((0 : ℚ) / 131072)
      | 2 => ((90852 : ℚ) / 131072)
      | 3 => ((143997 : ℚ) / 131072)
      | 4 => ((181704 : ℚ) / 131072)
      | 5 => ((210952 : ℚ) / 131072)
      | 6 => ((234849 : ℚ) / 131072)
      | 7 => ((255054 : ℚ) / 131072)
      | 8 => ((272557 : ℚ) / 131072)
      | 9 => ((287995 : ℚ) / 131072)
      | 10 => ((301804 : ℚ) / 131072)
      | 11 => ((314297 : ℚ) / 131072)
      | 12 => ((325702 : ℚ) / 131072)
      | 13 => ((336193 : ℚ) / 131072)
      | 14 => ((345907 : ℚ) / 131072)
      | 15 => ((354950 : ℚ) / 131072)
      | 16 => ((363409 : ℚ) / 131072)
      | 17 => ((371355 : ℚ) / 131072)
      | 18 => ((378847 : ℚ) / 131072)
      | 19 => ((385934 : ℚ) / 131072)
      | 20 => ((392657 : ℚ) / 131072)
      | 21 => ((399052 : ℚ) / 131072)
      | 22 => ((405149 : ℚ) / 131072)
      | 23 => ((410975 : ℚ) / 131072)
      | 24 => ((416554 : ℚ) / 131072)
      | 25 => ((421904 : ℚ) / 131072)
      | 26 => ((427045 : ℚ) / 131072)
      | 27 => ((431992 : ℚ) / 131072)
      | 28 => ((436759 : ℚ) / 131072)
      | 29 => ((441358 : ℚ) / 131072)
      | 30 => ((445802 : ℚ) / 131072)
      | 31 => ((450100 : ℚ) / 131072)
      | 32 => ((454261 : ℚ) / 131072)
      | 33 => ((458294 : ℚ) / 131072)
      | 34 => ((462207 : ℚ) / 131072)
      | 35 => ((466007 : ℚ) / 131072)
      | 36 => ((469699 : ℚ) / 131072)
      | 37 => ((473290 : ℚ) / 131072)
      | 38 => ((476786 : ℚ) / 131072)
      | 39 => ((480190 : ℚ) / 131072)
      | 40 => ((483509 : ℚ) / 131072)
      | 41 => ((486745 : ℚ) / 131072)
      | 42 => ((489904 : ℚ) / 131072)
      | 43 => ((492988 : ℚ) / 131072)
      | 44 => ((496001 : ℚ) / 131072)
      | 45 => ((498947 : ℚ) / 131072)
      | 46 => ((501828 : ℚ) / 131072)
      | 47 => ((504647 : ℚ) / 131072)
      | 48 => ((507406 : ℚ) / 131072)
      | 49 => ((510109 : ℚ) / 131072)
      | 50 => ((512757 : ℚ) / 131072)
      | 51 => ((515352 : ℚ) / 131072)
      | _ => 0
  let TC : ℚ × ℚ → ℂ := fun z => ((z.1 : ℚ) : ℂ) + ((z.2 : ℚ) : ℂ) * Complex.I
  let cbox : ℚ × ℚ → ℕ → ℚ × ℚ := fun S n =>
    let wQ := gscale (-(1 / 16)) (gmul S (ltab n, 0))
    let P := (Finset.range 9).sum (fun j => gscale ((j.factorial : ℚ)⁻¹) (gpow wQ j))
    let r1 := roundD (gmul P P)
    let r2 := roundD (gmul r1 r1)
    let r3 := roundD (gmul r2 r2)
    roundD (gmul r3 r3)
  -- log bounds for ltab
  have hlogtab_gen : ∀ n : ℕ, 2 ≤ n → n ≤ 51 →
      |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n hn2 hn51
    have hg := logC_bound_tight_z4q7 n hn2 (by omega)
    let glog : ℚ := ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0)) n
    have hg' : |Real.log n - (glog : ℝ)| ≤ 1 / 10000000 := by simpa only [glog] using hg
    have hclose_q : |glog - ltab n| ≤ (9 / 1000000 : ℚ) := by
      dsimp only [glog, ltab]
      interval_cases n <;> decide +kernel
    have hclose : |(glog : ℝ) - (ltab n : ℝ)| ≤ 9 / 1000000 := by
      have hR : ((|glog - ltab n| : ℚ) : ℝ) ≤ (((9 / 1000000 : ℚ)) : ℝ) := by exact_mod_cast hclose_q
      rw [Rat.cast_abs] at hR
      norm_num at hR
      exact hR
    have hsum := abs_sub_le (Real.log n) (glog : ℝ) (ltab n : ℝ)
    have hstep : |Real.log n - (glog : ℝ)| + |(glog : ℝ) - (ltab n : ℝ)| ≤ 1 / 100000 :=
      (add_le_add hg' hclose).trans (by norm_num)
    exact hsum.trans hstep
  have hlogtab1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hlabs_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |ltab n| ≤ (4 : ℚ) := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlabs : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |(ltab n : ℝ)| ≤ 4 := by
    intro n h1 h51
    have hq := hlabs_q n h1 h51
    have hR : ((|ltab n| : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by exact_mod_cast hq
    rw [Rat.cast_abs] at hR
    simpa using hR
  have hlpos_q : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → (0 : ℚ) ≤ ltab n := by
    intro n h1 h51
    interval_cases n <;> decide +kernel
  have hlpos : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → 0 ≤ (ltab n : ℝ) := by
    intro n h1 h51
    have hq := hlpos_q n h1 h51
    have hR : ((0 : ℚ) : ℝ) ≤ (ltab n : ℝ) := by exact_mod_cast hq
    simpa using hR
  have hlogtab : ∀ n : ℕ, 1 ≤ n → n ≤ 51 → |Real.log n - (ltab n : ℝ)| ≤ 1 / 100000 := by
    intro n h1 h51
    rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, Real.log_one]; norm_num [ltab]
    · exact hlogtab_gen n (by omega) h51
  -- cbox approximation
  have hcbox_err : ∀ (S : ℚ × ℚ) (n : ℕ), 1 ≤ n → n ≤ 51 →
      0 ≤ S.1 → S.1 ≤ 1 → -2 ≤ S.2 → S.2 ≤ 2 → S.1 ^ 2 + S.2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-(((S.1 : ℚ) : ℂ) + ((S.2 : ℚ) : ℂ) * Complex.I)) - TC (cbox S n)‖ ≤ 1 / 10000 := by
    intro S n hn1 hn51 hσ0 hσ1 ht0 ht1 hSnorm
    have hl0 : (0 : ℚ) ≤ ltab n := hlpos_q n hn1 hn51
    have hl4 : ltab n ≤ (4 : ℚ) := (abs_le.mp (hlabs_q n hn1 hn51)).2
    have h := cpow_box_error_k7q2 n hn1 S (ltab n) hσ0 hσ1 ht0 ht1
      (hlogtab n hn1 hn51) hl0 hl4 hSnorm
    simpa only [cbox, TC, gmul, gscale, gpow, DQ, roundD] using h
  -- root of unity box and chi boxes
  let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
  let rootBox32 : ℚ × ℚ := (4113712 / 4194304, 818268 / 4194304)
  let nu : ℕ → ℕ := fun a => match a with
    | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
    | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | 12 => 6 | _ => 0
  let chiBox : ℕ → ℕ → ℚ × ℚ := fun m a => gpow rootBox ((m * nu a) % 12)
  have hroot_norm : ‖TC rootBox‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := rootBox) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox])
    have h' : ‖TC rootBox‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hroot_err : ‖Complex.exp (2 * Real.pi * Complex.I / 12) - TC rootBox‖ ≤
      1 / 10000000 := by
    have hroot := root12_error_k7q2
    have hr_eq : TC rootBox =
        ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) + (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [TC, rootBox] <;> norm_num
    rw [hr_eq]
    exact hroot
  have hchi_err : ∀ m a, 1 ≤ m → m ≤ 11 → 1 ≤ a → a ≤ 12 →
      ‖Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((m * nu a) % 12) -
        TC (chiBox m a)‖ ≤ 1 / 500000 := by
    intro m a hm1 hm11 ha1 ha12
    have hz : ‖Complex.exp (2 * Real.pi * Complex.I / 12)‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I / 12 = (((2 * Real.pi / 12 : ℝ)) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpow := chi_pow_box_error_k7q2 (z := Complex.exp (2 * Real.pi * Complex.I / 12))
      (w := TC rootBox) (n := (m * nu a) % 12) (by omega) hz hroot_norm hroot_err
    have hbox : TC (chiBox m a) = (TC rootBox) ^ ((m * nu a) % 12) := by
      dsimp only [chiBox]
      have h := pair_pow_toC_z4q7 rootBox ((m * nu a) % 12)
      simpa only [TC, gmul, gpow] using h
    simpa only [hbox] using hpow

  let ζ32 : ℂ := Complex.exp ((((Real.pi / 16 : ℝ) : ℂ)) * Complex.I)
  have hrootBox32_norm : ‖TC rootBox32‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_k7q2 (z := rootBox32) (U := (100001 / 100000 : ℚ))
      (by norm_num) (by norm_num [rootBox32])
    have h' : ‖TC rootBox32‖ ≤ (((100001 / 100000 : ℚ) : ℝ)) := by simpa only [TC] using h
    have heq : (((100001 / 100000 : ℚ) : ℝ)) = (1 + 1 / 100000 : ℝ) := by norm_num
    rwa [heq] at h'
  have hrootBox32 : ‖ζ32 - TC rootBox32‖ ≤ 1 / 5000000 := by
    simpa only [ζ32, TC, rootBox32] using rootBox32_error_k7q2
  let Spos : ℕ → ℚ × ℚ := fun m => match m with
      | 0 => (((197919 : ℚ) / 131072), ((115862 : ℚ) / 131072))
      | 1 => (((195375 : ℚ) / 131072), ((141689 : ℚ) / 131072))
      | 2 => (((187842 : ℚ) / 131072), ((166523 : ℚ) / 131072))
      | 3 => (((175608 : ℚ) / 131072), ((189410 : ℚ) / 131072))
      | 4 => (((159145 : ℚ) / 131072), ((209471 : ℚ) / 131072))
      | 5 => (((139084 : ℚ) / 131072), ((225935 : ℚ) / 131072))
      | 6 => (((116197 : ℚ) / 131072), ((238168 : ℚ) / 131072))
      | 7 => (((91363 : ℚ) / 131072), ((245701 : ℚ) / 131072))
      | 8 => (((65536 : ℚ) / 131072), ((248245 : ℚ) / 131072))
      | 9 => (((39709 : ℚ) / 131072), ((245701 : ℚ) / 131072))
      | 10 => (((14875 : ℚ) / 131072), ((238168 : ℚ) / 131072))
      | 11 => (((-8012 : ℚ) / 131072), ((225935 : ℚ) / 131072))
      | 12 => (((-28073 : ℚ) / 131072), ((209471 : ℚ) / 131072))
      | 13 => (((-44536 : ℚ) / 131072), ((189410 : ℚ) / 131072))
      | 14 => (((-56770 : ℚ) / 131072), ((166523 : ℚ) / 131072))
      | 15 => (((-64303 : ℚ) / 131072), ((141689 : ℚ) / 131072))
      | 16 => (((-66847 : ℚ) / 131072), ((115862 : ℚ) / 131072))
      | _ => (0, 0)
  have hSpos_close : ∀ m : ℕ, m ≤ 16 →
      ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖ ≤ 1 / 50000 := by
    intro m hm
    have hcirc : circleMap cC Rrad (π * (m : ℝ) / 16) =
        cC + ((Rrad : ℝ) : ℂ) * (ζ32 ^ m) := by
      simp only [circleMap, ζ32]
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hz_norm : ‖ζ32‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hpow : ‖ζ32 ^ m - TC (gpow rootBox32 m)‖ ≤ 1 / 200000 := by
      have hbox : TC (gpow rootBox32 m) = (TC rootBox32) ^ m := by
        simpa only [TC, gmul, gpow] using pair_pow_toC_z4q7 rootBox32 m
      rw [hbox]
      have h := norm_pow_sub_pow_le_bound_k7q2 ζ32 (TC rootBox32) m
        (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        (by rw [hz_norm]; norm_num)
        hrootBox32_norm
      have hmR : (m : ℝ) ≤ 16 := by exact_mod_cast hm
      have hpowle : (1 + 1 / 100000 : ℝ) ^ m ≤ (1 + 1 / 100000) ^ 16 :=
        pow_le_pow_right₀ (by norm_num) hm
      have h1 : (m : ℝ) * (1 + 1 / 100000) ^ m ≤
          (16 : ℝ) * (1 + 1 / 100000) ^ 16 :=
        mul_le_mul hmR hpowle (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hrootBox32 (norm_nonneg _) (by positivity)
      refine h.trans ?_
      refine h2.trans ?_
      norm_num
    let dbox : ℚ × ℚ := (1 / 2 + (101 / 100) * (gpow rootBox32 m).1 - (Spos m).1,
      88396 / 100000 + (101 / 100) * (gpow rootBox32 m).2 - (Spos m).2)
    have hdiff_pair : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := by
      dsimp only [TC, dbox, cC, Rrad]
      apply Complex.ext <;> (simp; try push_cast; try ring)
    have hdiff_norm : ‖TC dbox‖ ≤ 1 / 100000 := by
      have h := TC_norm_le_gabs1_z4q7 (z := dbox)
      refine h.trans ?_
      have hrat : |dbox.1| + |dbox.2| ≤ (1 / 100000 : ℚ) := by
        dsimp only [dbox, Spos, gpow, gmul]
        interval_cases m <;> decide +kernel
      have hcast : (((|dbox.1| + |dbox.2| : ℚ) : ℝ)) ≤ 1 / 100000 := by
        have hq : ((|dbox.1| + |dbox.2| : ℚ) : ℝ) ≤ ((1 / 100000 : ℚ) : ℝ) := by
          exact_mod_cast hrat
        simpa using hq
      exact hcast
    have hnorm_pow : ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ ≤
        (101 / 100) * (1 / 200000) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hR : |Rrad| = 101 / 100 := by dsimp [Rrad]; norm_num
      rw [hR]
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hstep : circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m) =
        (((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))) + TC dbox := by
      rw [hcirc]
      have h' : TC dbox = (cC + ((Rrad : ℝ) : ℂ) * TC (gpow rootBox32 m)) - TC (Spos m) := hdiff_pair
      rw [h']
      ring
    calc ‖circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)‖
        ≤ ‖((Rrad : ℝ) : ℂ) * (ζ32 ^ m - TC (gpow rootBox32 m))‖ + ‖TC dbox‖ := by
          rw [hstep]; exact norm_add_le _ _
      _ ≤ (101 / 100) * (1 / 200000) + 1 / 100000 := add_le_add hnorm_pow hdiff_norm
      _ ≤ 1 / 50000 := by norm_num
  let Sbox : ℤ → ℚ × ℚ := fun kk =>
    if 0 ≤ kk then Spos kk.toNat
    else let m := (-kk).toNat; ((Spos m).1, 2 * tQ - (Spos m).2)
  have hSbox_close : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := by
    intro kk hkk
    have hkL : -16 ≤ kk := (abs_le.mp hkk).1
    have hkU : kk ≤ 16 := (abs_le.mp hkk).2
    rcases lt_or_ge kk 0 with hneg | hnonneg
    · let m : ℕ := (-kk).toNat
      have hm_eq : (m : ℤ) = -kk := Int.toNat_of_nonneg (by omega)
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_eq : kk = -(m : ℤ) := by omega
      have hkm_real : (kk : ℝ) = -(m : ℝ) := by exact_mod_cast hk_eq
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (-(π * (m : ℝ) / 16)) := by
        congr 1; rw [hkm_real]; ring
      have hrel := circleMap_neg_conj_k7q2 cC Rrad (π * (m : ℝ) / 16)
      have hSboxk : TC (Sbox kk) = (starRingEnd ℂ) (TC (Spos m)) +
          ((2 * cC.im : ℝ) : ℂ) * Complex.I := by
        have hle0 : ¬ (0 ≤ kk) := by omega
        dsimp only [TC, Sbox]
        rw [if_neg hle0]
        have hm' : (-kk).toNat = m := rfl
        rw [hm']
        apply Complex.ext <;> (simp [cC, tQ, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]; try push_cast; try ring)
      have hsubeq :
          ((starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16)) +
              ((2 * cC.im : ℝ) : ℂ) * Complex.I) -
            ((starRingEnd ℂ) (TC (Spos m)) + ((2 * cC.im : ℝ) : ℂ) * Complex.I) =
          (starRingEnd ℂ) (circleMap cC Rrad (π * (m : ℝ) / 16) - TC (Spos m)) := by
        simp only [map_sub]; ring
      rw [hcirc, hrel, hSboxk, hsubeq, Complex.norm_conj]
      exact hpos
    · let m : ℕ := kk.toNat
      have hm_eq : (m : ℤ) = kk := Int.toNat_of_nonneg hnonneg
      have hm16 : m ≤ 16 := by omega
      have hpos := hSpos_close m hm16
      have hk_real : (kk : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
      have hcirc : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          circleMap cC Rrad (π * (m : ℝ) / 16) := by
        congr 1; rw [hk_real]
      have hSboxk : Sbox kk = Spos m := by
        dsimp only [Sbox]
        rw [if_pos hnonneg]
      rw [hcirc, hSboxk]
      exact hpos
  let shiftI : ℤ → ℤ := fun kk => if kk ≤ 5 ∧ -5 ≤ kk then 1 else if kk ≤ 10 ∧ -10 ≤ kk then 0 else -1
  have hshift_val : ∀ kk : ℤ, shiftI kk = -1 ∨ shiftI kk = 0 ∨ shiftI kk = 1 := by
    intro kk
    dsimp only [shiftI]
    split_ifs <;> simp
  have hceq : cC = (⟨1 / 2, 88396 / 100000⟩ : ℂ) := by
    apply Complex.ext <;> (simp [cC, tQ]; try norm_num)
  have hTCcQ : TC cQ = cC := by
    apply Complex.ext <;> (simp [TC, cQ, cC, tQ]; try norm_num)
  let dQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((87 : ℚ) / 50)
      | -15 => ((41 : ℚ) / 25)
      | -14 => ((151 : ℚ) / 100)
      | -13 => ((137 : ℚ) / 100)
      | -12 => ((61 : ℚ) / 50)
      | -11 => ((53 : ℚ) / 50)
      | -10 => ((22 : ℚ) / 25)
      | -9 => ((7 : ℚ) / 10)
      | -8 => ((51 : ℚ) / 100)
      | -7 => ((8 : ℚ) / 25)
      | -6 => ((3 : ℚ) / 25)
      | -5 => ((7 : ℚ) / 100)
      | -4 => ((27 : ℚ) / 100)
      | -3 => ((23 : ℚ) / 50)
      | -2 => ((13 : ℚ) / 20)
      | -1 => ((21 : ℚ) / 25)
      | 0 => ((51 : ℚ) / 50)
      | 1 => ((59 : ℚ) / 50)
      | 2 => ((67 : ℚ) / 50)
      | 3 => ((37 : ℚ) / 25)
      | 4 => ((161 : ℚ) / 100)
      | 5 => ((43 : ℚ) / 25)
      | 6 => ((91 : ℚ) / 50)
      | 7 => ((189 : ℚ) / 100)
      | 8 => ((39 : ℚ) / 20)
      | 9 => ((199 : ℚ) / 100)
      | 10 => ((101 : ℚ) / 50)
      | 11 => ((101 : ℚ) / 50)
      | 12 => ((2 : ℚ))
      | 13 => ((197 : ℚ) / 100)
      | 14 => ((191 : ℚ) / 100)
      | 15 => ((46 : ℚ) / 25)
      | 16 => ((87 : ℚ) / 50)
      | _ => (0 : ℚ)
  let ZQtab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((103 : ℚ) / 100)
      | -15 => ((17 : ℚ) / 20)
      | -14 => ((33 : ℚ) / 50)
      | -13 => ((47 : ℚ) / 100)
      | -12 => ((7 : ℚ) / 25)
      | -11 => ((2 : ℚ) / 25)
      | -10 => ((13 : ℚ) / 100)
      | -9 => ((33 : ℚ) / 100)
      | -8 => ((13 : ℚ) / 25)
      | -7 => ((71 : ℚ) / 100)
      | -6 => ((89 : ℚ) / 100)
      | -5 => ((107 : ℚ) / 100)
      | -4 => ((123 : ℚ) / 100)
      | -3 => ((69 : ℚ) / 50)
      | -2 => ((38 : ℚ) / 25)
      | -1 => ((33 : ℚ) / 20)
      | 0 => ((7 : ℚ) / 4)
      | 1 => ((37 : ℚ) / 20)
      | 2 => ((48 : ℚ) / 25)
      | 3 => ((99 : ℚ) / 50)
      | 4 => ((201 : ℚ) / 100)
      | 5 => ((203 : ℚ) / 100)
      | 6 => ((203 : ℚ) / 100)
      | 7 => ((2 : ℚ))
      | 8 => ((49 : ℚ) / 25)
      | 9 => ((19 : ℚ) / 10)
      | 10 => ((183 : ℚ) / 100)
      | 11 => ((173 : ℚ) / 100)
      | 12 => ((81 : ℚ) / 50)
      | 13 => ((149 : ℚ) / 100)
      | 14 => ((27 : ℚ) / 20)
      | 15 => ((119 : ℚ) / 100)
      | 16 => ((103 : ℚ) / 100)
      | _ => (0 : ℚ)
  let sigTab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((-13 : ℚ) / 25)
      | -15 => ((-1 : ℚ) / 2)
      | -14 => ((-11 : ℚ) / 25)
      | -13 => ((-17 : ℚ) / 50)
      | -12 => ((-11 : ℚ) / 50)
      | -11 => ((-7 : ℚ) / 100)
      | -10 => ((11 : ℚ) / 100)
      | -9 => ((3 : ℚ) / 10)
      | -8 => ((49 : ℚ) / 100)
      | -7 => ((69 : ℚ) / 100)
      | -6 => ((22 : ℚ) / 25)
      | -5 => ((53 : ℚ) / 50)
      | -4 => ((121 : ℚ) / 100)
      | -3 => ((133 : ℚ) / 100)
      | -2 => ((143 : ℚ) / 100)
      | -1 => ((149 : ℚ) / 100)
      | 0 => ((3 : ℚ) / 2)
      | 1 => ((149 : ℚ) / 100)
      | 2 => ((143 : ℚ) / 100)
      | 3 => ((133 : ℚ) / 100)
      | 4 => ((121 : ℚ) / 100)
      | 5 => ((53 : ℚ) / 50)
      | 6 => ((22 : ℚ) / 25)
      | 7 => ((69 : ℚ) / 100)
      | 8 => ((49 : ℚ) / 100)
      | 9 => ((3 : ℚ) / 10)
      | 10 => ((11 : ℚ) / 100)
      | 11 => ((-7 : ℚ) / 100)
      | 12 => ((-11 : ℚ) / 50)
      | 13 => ((-17 : ℚ) / 50)
      | 14 => ((-11 : ℚ) / 25)
      | 15 => ((-1 : ℚ) / 2)
      | 16 => ((-13 : ℚ) / 25)
      | _ => (0 : ℚ)
  let Ut : ℤ → ℚ × ℚ × ℚ × ℚ := fun kk => match kk with
      | -16 => (((103 : ℚ) / 100), ((51 : ℚ) / 50), ((87 : ℚ) / 50), ((53 : ℚ) / 20))
      | -15 => (((17 : ℚ) / 20), ((43 : ℚ) / 50), ((83 : ℚ) / 50), ((261 : ℚ) / 100))
      | -14 => (((33 : ℚ) / 50), ((19 : ℚ) / 25), ((33 : ℚ) / 20), ((131 : ℚ) / 50))
      | -13 => (((47 : ℚ) / 100), ((37 : ℚ) / 50), ((17 : ℚ) / 10), ((67 : ℚ) / 25))
      | -12 => (((7 : ℚ) / 25), ((81 : ℚ) / 100), ((9 : ℚ) / 5), ((14 : ℚ) / 5))
      | -11 => (((2 : ℚ) / 25), ((19 : ℚ) / 20), ((97 : ℚ) / 50), ((147 : ℚ) / 50))
      | -10 => (((13 : ℚ) / 100), ((28 : ℚ) / 25), ((53 : ℚ) / 25), ((78 : ℚ) / 25))
      | -9 => (((33 : ℚ) / 100), ((131 : ℚ) / 100), ((231 : ℚ) / 100), ((331 : ℚ) / 100))
      | -8 => (((13 : ℚ) / 25), ((151 : ℚ) / 100), ((251 : ℚ) / 100), ((351 : ℚ) / 100))
      | -7 => (((71 : ℚ) / 100), ((171 : ℚ) / 100), ((27 : ℚ) / 10), ((37 : ℚ) / 10))
      | -6 => (((89 : ℚ) / 100), ((189 : ℚ) / 100), ((289 : ℚ) / 100), ((389 : ℚ) / 100))
      | -5 => (((107 : ℚ) / 100), ((207 : ℚ) / 100), ((307 : ℚ) / 100), ((407 : ℚ) / 100))
      | -4 => (((123 : ℚ) / 100), ((223 : ℚ) / 100), ((161 : ℚ) / 50), ((211 : ℚ) / 50))
      | -3 => (((69 : ℚ) / 50), ((237 : ℚ) / 100), ((84 : ℚ) / 25), ((109 : ℚ) / 25))
      | -2 => (((38 : ℚ) / 25), ((249 : ℚ) / 100), ((347 : ℚ) / 100), ((447 : ℚ) / 100))
      | -1 => (((33 : ℚ) / 20), ((259 : ℚ) / 100), ((89 : ℚ) / 25), ((91 : ℚ) / 20))
      | 0 => (((7 : ℚ) / 4), ((267 : ℚ) / 100), ((181 : ℚ) / 50), ((23 : ℚ) / 5))
      | 1 => (((37 : ℚ) / 20), ((68 : ℚ) / 25), ((183 : ℚ) / 50), ((231 : ℚ) / 50))
      | 2 => (((48 : ℚ) / 25), ((11 : ℚ) / 4), ((367 : ℚ) / 100), ((231 : ℚ) / 50))
      | 3 => (((99 : ℚ) / 50), ((69 : ℚ) / 25), ((91 : ℚ) / 25), ((229 : ℚ) / 50))
      | 4 => (((201 : ℚ) / 100), ((137 : ℚ) / 50), ((359 : ℚ) / 100), ((451 : ℚ) / 100))
      | 5 => (((203 : ℚ) / 100), ((269 : ℚ) / 100), ((88 : ℚ) / 25), ((221 : ℚ) / 50))
      | 6 => (((203 : ℚ) / 100), ((131 : ℚ) / 50), ((171 : ℚ) / 50), ((43 : ℚ) / 10))
      | 7 => (((201 : ℚ) / 100), ((253 : ℚ) / 100), ((329 : ℚ) / 100), ((83 : ℚ) / 20))
      | 8 => (((49 : ℚ) / 25), ((121 : ℚ) / 50), ((157 : ℚ) / 50), ((199 : ℚ) / 50))
      | 9 => (((19 : ℚ) / 10), ((229 : ℚ) / 100), ((297 : ℚ) / 100), ((19 : ℚ) / 5))
      | 10 => (((183 : ℚ) / 100), ((107 : ℚ) / 50), ((279 : ℚ) / 100), ((361 : ℚ) / 100))
      | 11 => (((173 : ℚ) / 100), ((197 : ℚ) / 100), ((13 : ℚ) / 5), ((341 : ℚ) / 100))
      | 12 => (((81 : ℚ) / 50), ((179 : ℚ) / 100), ((12 : ℚ) / 5), ((161 : ℚ) / 50))
      | 13 => (((149 : ℚ) / 100), ((159 : ℚ) / 100), ((221 : ℚ) / 100), ((303 : ℚ) / 100))
      | 14 => (((27 : ℚ) / 20), ((7 : ℚ) / 5), ((101 : ℚ) / 50), ((287 : ℚ) / 100))
      | 15 => (((119 : ℚ) / 100), ((6 : ℚ) / 5), ((93 : ℚ) / 50), ((137 : ℚ) / 50))
      | 16 => (((103 : ℚ) / 100), ((51 : ℚ) / 50), ((87 : ℚ) / 50), ((53 : ℚ) / 20))
      | _ => ((0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ))
  let UpTab : ℤ → ℚ := fun kk => match kk with
      | -16 => ((129 : ℚ) / 100)
      | -15 => ((103 : ℚ) / 100)
      | -14 => ((21 : ℚ) / 25)
      | -13 => ((73 : ℚ) / 100)
      | -12 => ((69 : ℚ) / 100)
      | -11 => ((69 : ℚ) / 100)
      | -10 => ((69 : ℚ) / 100)
      | -9 => ((17 : ℚ) / 25)
      | -8 => ((33 : ℚ) / 50)
      | -7 => ((63 : ℚ) / 100)
      | -6 => ((61 : ℚ) / 100)
      | -5 => ((3 : ℚ) / 5)
      | -4 => ((59 : ℚ) / 100)
      | -3 => ((29 : ℚ) / 50)
      | -2 => ((29 : ℚ) / 50)
      | -1 => ((59 : ℚ) / 100)
      | 0 => ((61 : ℚ) / 100)
      | 1 => ((16 : ℚ) / 25)
      | 2 => ((17 : ℚ) / 25)
      | 3 => ((73 : ℚ) / 100)
      | 4 => ((79 : ℚ) / 100)
      | 5 => ((22 : ℚ) / 25)
      | 6 => ((99 : ℚ) / 100)
      | 7 => ((28 : ℚ) / 25)
      | 8 => ((32 : ℚ) / 25)
      | 9 => ((73 : ℚ) / 50)
      | 10 => ((33 : ℚ) / 20)
      | 11 => ((9 : ℚ) / 5)
      | 12 => ((189 : ℚ) / 100)
      | 13 => ((47 : ℚ) / 25)
      | 14 => ((44 : ℚ) / 25)
      | 15 => ((31 : ℚ) / 20)
      | 16 => ((129 : ℚ) / 100)
      | _ => (0 : ℚ)
  let wtMTab : ℕ → ℚ := fun a => match a with
      | 1 => ((67 : ℚ) / 250)
      | 2 => ((259 : ℚ) / 1000)
      | 3 => ((1 : ℚ) / 4)
      | 4 => ((243 : ℚ) / 1000)
      | 5 => ((59 : ℚ) / 250)
      | 6 => ((23 : ℚ) / 100)
      | 7 => ((28 : ℚ) / 125)
      | 8 => ((219 : ℚ) / 1000)
      | 9 => ((107 : ℚ) / 500)
      | 10 => ((209 : ℚ) / 1000)
      | 11 => ((41 : ℚ) / 200)
      | 12 => ((1 : ℚ) / 5)
      | _ => (0 : ℚ)
  let lATab : ℕ → ℚ := fun a => match a with
      | 1 => (0 : ℚ)
      | 2 => ((7 : ℚ) / 10)
      | 3 => ((11 : ℚ) / 10)
      | 4 => ((139 : ℚ) / 100)
      | 5 => ((161 : ℚ) / 100)
      | 6 => ((9 : ℚ) / 5)
      | 7 => ((39 : ℚ) / 20)
      | 8 => ((52 : ℚ) / 25)
      | 9 => ((11 : ℚ) / 5)
      | 10 => ((231 : ℚ) / 100)
      | 11 => ((12 : ℚ) / 5)
      | 12 => ((249 : ℚ) / 100)
      | _ => (0 : ℚ)
  let lMTab : ℕ → ℚ := fun a => match a with
      | 1 => ((66 : ℚ) / 25)
      | 2 => ((271 : ℚ) / 100)
      | 3 => ((139 : ℚ) / 50)
      | 4 => ((71 : ℚ) / 25)
      | 5 => ((29 : ℚ) / 10)
      | 6 => ((59 : ℚ) / 20)
      | 7 => ((3 : ℚ))
      | 8 => ((61 : ℚ) / 20)
      | 9 => ((31 : ℚ) / 10)
      | 10 => ((157 : ℚ) / 50)
      | 11 => ((159 : ℚ) / 50)
      | 12 => ((161 : ℚ) / 50)
      | _ => (0 : ℚ)
  let RmaxQ : ℚ → ℚ → ℚ := fun d Z =>
    ((25 : ℚ) / 13) / d + 1 / 2 + (1 / 12) * Z + Z * (Z + 1) * (Z + 2) / 800
  let RdiffQ : ℚ → ℚ → ℚ := fun d Z =>
    ((25 : ℚ) / 13) / (d ^ 2) + 1 / 12 +
      (((Z + 1 / 100) ^ 2 + (Z + 1 / 100) * Z + Z ^ 2 +
        3 * ((Z + 1 / 100) + Z) + 2) / 800)
  let sFac : ℤ → ℕ → ℚ := fun sh n => if sh = 1 then 1 / (n : ℚ) else if sh = -1 then (n : ℚ) else 1
  let boxAny : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh n =>
    gscale (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
  let RboxS : ℚ × ℚ → ℕ → ℚ × ℚ := fun S a =>
    let A : ℚ := ((13 + a : ℕ) : ℚ) / 13
    let Bc : ℚ := 13 / (12 * ((13 + a : ℕ) : ℚ))
    let inv := ginv (gsub S (1, 0))
    let poly := gmul (gmul S (gadd S (1, 0))) (gadd S (2, 0))
    gsub (gadd (gadd (gscale A inv) ((1 / 2, 0))) (gscale Bc S))
      (gscale (2197 / (720 * (((13 + a : ℕ) : ℚ) ^ 3))) poly)
  let TboxS : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh a =>
    gadd (boxAny S sh a) (gmul (boxAny S sh (13 + a)) (RboxS S a))
  let Pbox : ℚ × ℚ → ℤ → ℕ → ℚ × ℚ := fun S sh m =>
    (Finset.Icc 1 12).sum (fun a => gmul (chiBox m a) (TboxS S sh a))
  let ErrBoxFun : ℚ × ℚ → ℤ → ℕ → ℚ := fun S sh m =>
    (Finset.Icc 1 12).sum (fun a =>
      (sFac sh a) * (1 / 10000) +
        (sFac sh (13 + a)) * (1 / 10000) *
          (|(RboxS S a).1| + |(RboxS S a).2|) +
        (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|))
  let Tfun : ℕ → ℂ → ℂ := fun a s =>
    (a : ℂ) ^ (-s) + (((13 + a : ℕ) : ℂ)) ^ (-s) *
      (((((13 + a : ℕ) : ℂ) / 13) * (s - 1)⁻¹ + 1 / 2 +
        (13 : ℂ) * s / (12 * (((13 + a : ℕ) : ℂ))) -
        (2197 : ℂ) * s * (s + 1) * (s + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3)))
  let Gfun : ℂ → ℂ := fun s =>
    (Finset.Icc 1 12).sum (fun a => χ ((a : ℕ) : ZMod 13) * Tfun a s)
  let RemFun : ℂ → ℂ := fun s =>
    s * (s + 1) * (s + 2) * (s + 3) / 24 *
      ((13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
        ∫ u in Ioi (1 + (a : ℝ) / 13),
          ((((Int.fract (u - (a : ℝ) / 13)) ^ 4 - 2 * (Int.fract (u - (a : ℝ) / 13)) ^ 3 +
            (Int.fract (u - (a : ℝ) / 13)) ^ 2 - 1 / 30 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 4)))
  let GdiffQ : ℤ → ℚ := fun kk =>
    12 * (5 * ((1 / 50000 : ℚ) * (5 / 2) * (1 + (1 / 50000 : ℚ) * (5 / 2))) +
      7 * ((1 / 50000 : ℚ) * (13 / 4) * (1 + (1 / 50000 : ℚ) * (13 / 4))) *
        (RmaxQ (dQtab kk) (ZQtab kk) + (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk)) +
      7 * (1 / 50000 : ℚ) * RdiffQ (dQtab kk) (ZQtab kk))
  let remFac : ℤ → ℚ := fun kk =>
    if (49 / 100 : ℚ) ≤ sigTab kk then 1 / 3
    else if (3 / 10 : ℚ) ≤ sigTab kk then 1 / 2
    else if (0 : ℚ) ≤ sigTab kk then 1
    else if (-1 / 10 : ℚ) ≤ sigTab kk then 3 / 2
    else if (-1 / 4 : ℚ) ≤ sigTab kk then 19 / 10
    else 4
  let RemQ : ℤ → ℚ := fun kk =>
    ((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24) * remFac kk *
      (12 * ((1 / 30 : ℚ) / (sigTab kk + 3)))
  have hTCsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; simpa only [TC, gsub] using pair_sub_toC_z4q7 z w
  have hTCadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; simpa only [TC, gadd] using pair_add_toC_z4q7 z w
  have hTCmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; simpa only [TC, gmul] using pair_mul_toC_z4q7 z w
  have hTCscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by
    intro r z; simpa only [TC, gscale] using pair_scale_toC_z4q7 r z
  have hTCinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; simpa only [TC, ginv] using pair_inv_toC_z4q7 z hz
  have hTC1 : TC ((1 : ℚ), (0 : ℚ)) = 1 := by dsimp only [TC]; push_cast; ring
  have hTC2 : TC ((2 : ℚ), (0 : ℚ)) = 2 := by dsimp only [TC]; push_cast; ring
  have hTChalf : TC ((1 / 2 : ℚ), (0 : ℚ)) = 1 / 2 := by dsimp only [TC]; push_cast; ring
  have hRspec : ∀ (S : ℚ × ℚ) (a : ℕ), 1 ≤ a → a ≤ 12 →
      TC S - 1 ≠ 0 →
      TC (RboxS S a) =
        ((((13 + a : ℕ) : ℂ)) / 13) * (TC S - 1)⁻¹ + 1 / 2 +
          (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ))) -
          (2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) / (720 * (((13 + a : ℕ) : ℂ)) ^ 3) := by
    intro S a ha1 ha12 hS1
    have hSne : TC (gsub S (1, 0)) ≠ 0 := by rw [hTCsub, hTC1]; exact hS1
    have hstep1 : TC (gsub S (1, 0)) = TC S - 1 := by rw [hTCsub, hTC1]
    have hstep2 : TC (gadd S (1, 0)) = TC S + 1 := by rw [hTCadd, hTC1]
    have hstep3 : TC (gadd S (2, 0)) = TC S + 2 := by rw [hTCadd, hTC2]
    have hInvTerm : TC (ginv (gsub S (1, 0))) = (TC S - 1)⁻¹ := by
      rw [hTCinv _ hSne, hstep1]
    dsimp only [RboxS]
    simp only [hTCsub, hTCadd, hTCmul, hTCscale, hTC1, hTC2, hTChalf, hInvTerm,
      hstep1, hstep2, hstep3]
    have hM : (((13 + a : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show 13 + a ≠ 0 by omega)
    have h13 : (13 : ℂ) ≠ 0 := by norm_num
    push_cast
    field_simp [hS1, hM, h13] <;> ring
  have hboxAny_err : ∀ (S : ℚ × ℚ) (sh : ℤ) (n : ℕ),
      1 ≤ n → n ≤ 25 → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖(n : ℂ) ^ (-TC S) - TC (boxAny S sh n)‖ ≤ (sFac sh n : ℝ) * (1 / 10000) := by
    intro S sh n hn1 hn25 hsh hσ0 hσ1 ht0 ht1 hSn
    have hn0 : n ≠ 0 := by omega
    have hres : ‖(n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
        TC (cbox (gsub S ((sh : ℚ), 0)) n)‖ ≤ 1 / 10000 := by
      simpa only [TC] using hcbox_err (gsub S ((sh : ℚ), 0)) n hn1 (by omega) hσ0 hσ1 ht0 ht1 hSn
    have hfac_eq : (if sh = 1 then (n : ℂ)⁻¹ else if sh = -1 then (n : ℂ) else 1) =
        ((sFac sh n : ℚ) : ℂ) := by
      rcases hsh with h | h | h
      · subst h
        have hif : (if (-1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (-1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, if_false, show (-1 : ℤ) = -1 by norm_num, if_true]
        push_cast; rfl
      · subst h
        have hif : (if (0 : ℤ) = 1 then (n : ℂ)⁻¹ else if (0 : ℤ) = -1 then (n : ℂ) else 1) = (1 : ℂ) := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        push_cast; norm_num
      · subst h
        have hif : (if (1 : ℤ) = 1 then (n : ℂ)⁻¹ else if (1 : ℤ) = -1 then (n : ℂ) else 1) = (n : ℂ)⁻¹ := by norm_num
        rw [hif]
        dsimp only [sFac]
        simp only [show (1 : ℤ) = 1 by norm_num, if_true]
        push_cast
        rw [one_div]
    have hshift := cpow_shift_k7q2 n hn1 (TC S) sh hsh
    have hsubTC : TC (gsub S ((sh : ℚ), 0)) = TC S - ((sh : ℤ) : ℂ) := by
      rw [hTCsub]; dsimp only [TC]; push_cast; ring
    rw [hfac_eq, ← hsubTC] at hshift
    have hboxTC : TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) * TC (cbox (gsub S ((sh : ℚ), 0)) n) := by
      dsimp only [boxAny]
      exact pair_scale_toC_z4q7 (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
    have hdiff_eq : (n : ℂ) ^ (-TC S) - TC (boxAny S sh n) =
        ((sFac sh n : ℚ) : ℂ) *
          ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
            TC (cbox (gsub S ((sh : ℚ), 0)) n)) := by
      rw [hshift, hboxTC]; ring
    rw [hdiff_eq]
    have hsc : ((sFac sh n : ℚ) : ℂ) = ((sFac sh n : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsfac_nonneg : 0 ≤ (sFac sh n : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp
    rw [abs_of_nonneg hsfac_nonneg]
    exact mul_le_mul_of_nonneg_left hres hsfac_nonneg
  have hTbox_approx : ∀ (S : ℚ × ℚ) (sh : ℤ) (a : ℕ),
      1 ≤ a → a ≤ 12 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      ‖Tfun a (TC S) - TC (TboxS S sh a)‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (13 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
    intro S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hR := hRspec S a ha1 ha12 hSne
    have hRnorm : ‖TC (RboxS S a)‖ ≤ (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := RboxS S a)
    have hbox1 := hboxAny_err S sh a ha1 (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hbox2 := hboxAny_err S sh (13 + a) (by omega) (by omega) hsh hσ0 hσ1 ht0 ht1 hSn
    have hTbox_eq : TC (TboxS S sh a) =
        TC (boxAny S sh a) + TC (boxAny S sh (13 + a)) * TC (RboxS S a) := by
      dsimp only [TboxS]
      rw [hTCadd, hTCmul]
    have hTdiff : Tfun a (TC S) - TC (TboxS S sh a) =
        ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a)) +
          ((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) *
            TC (RboxS S a) := by
      rw [hTbox_eq]
      dsimp only [Tfun]
      rw [← hR]
      ring
    rw [hTdiff]
    have htri := norm_add_le
      ((a : ℂ) ^ (-TC S) - TC (boxAny S sh a))
      (((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) * TC (RboxS S a))
    have hsfac13n : 0 ≤ (sFac sh (13 + a) : ℝ) := by
      rcases hsh with rfl | rfl | rfl
      · dsimp only [sFac]; simp only [if_true]; positivity
      · dsimp only [sFac]; simp
      · dsimp only [sFac]; simp; positivity
    have hmulnorm : ‖((((13 + a : ℕ) : ℂ)) ^ (-TC S) - TC (boxAny S sh (13 + a))) *
          TC (RboxS S a)‖ ≤
        ((sFac sh (13 + a) : ℝ) * (1 / 10000)) *
          (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul hbox2 hRnorm (norm_nonneg _) (by positivity)
    linarith [htri, hbox1, hmulnorm]
  have hG_box : ∀ (S : ℚ × ℚ) (sh : ℤ) (m : ℕ),
      1 ≤ m → m ≤ 11 → (sh = -1 ∨ sh = 0 ∨ sh = 1) → TC S - 1 ≠ 0 →
      0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
      -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
      (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
      (∀ a ∈ Finset.Icc 1 12,
        χ ((a : ℕ) : ZMod 13) = Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((m * nu a) % 12)) →
      ‖(∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * Tfun a (TC S)) - TC (Pbox S sh m)‖ ≤
        (ErrBoxFun S sh m : ℝ) := by
    intro S sh m hm1 hm11 hsh hSne hσ0 hσ1 ht0 ht1 hSn hval
    have hPboxTC : TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 12, TC (chiBox m a) * TC (TboxS S sh a) := by
      dsimp only [Pbox, TC]
      rw [pair_sum_toC_z4q7]
      refine Finset.sum_congr rfl ?_
      intro a ha
      dsimp only [gmul]
      exact pair_mul_toC_z4q7 (chiBox m a) (TboxS S sh a)
    have hsplit : (∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * Tfun a (TC S)) -
        TC (Pbox S sh m) =
        ∑ a ∈ Finset.Icc 1 12,
          (χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a)) +
           (χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a)) := by
      rw [hPboxTC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha; ring
    rw [hsplit]
    have hErr_cast : (ErrBoxFun S sh m : ℝ) =
        ∑ a ∈ Finset.Icc 1 12,
          (((sFac sh a) * (1 / 10000) +
            (sFac sh (13 + a)) * (1 / 10000) * (|(RboxS S a).1| + |(RboxS S a).2|) +
            (1 / 500000) * (|(TboxS S sh a).1| + |(TboxS S sh a).2|)) : ℝ) := by
      dsimp only [ErrBoxFun]
      push_cast
      rfl
    rw [hErr_cast]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha12 : a ≤ 12 := (Finset.mem_Icc.mp ha).2
    have h1 := hTbox_approx S sh a ha1 ha12 hsh hSne hσ0 hσ1 ht0 ht1 hSn
    have hchi := hchi_err m a hm1 hm11 ha1 ha12
    have hχeq := hval a ha
    have hχnorm : ‖χ ((a : ℕ) : ZMod 13)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have htri := norm_add_le
      (χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a)))
      ((χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a))
    have hnorm1 : ‖χ ((a : ℕ) : ZMod 13) * (Tfun a (TC S) - TC (TboxS S sh a))‖ ≤
        (sFac sh a : ℝ) * (1 / 10000) +
          (sFac sh (13 + a) : ℝ) * (1 / 10000) *
            (((|(RboxS S a).1| + |(RboxS S a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      have h := mul_le_mul hχnorm h1 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    have hTnorm : ‖TC (TboxS S sh a)‖ ≤ (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) :=
      TC_norm_le_gabs1_z4q7 (z := TboxS S sh a)
    have hnorm2 : ‖(χ ((a : ℕ) : ZMod 13) - TC (chiBox m a)) * TC (TboxS S sh a)‖ ≤
        (1 / 500000 : ℝ) * (((|(TboxS S sh a).1| + |(TboxS S sh a).2| : ℚ) : ℝ)) := by
      rw [norm_mul]
      refine mul_le_mul ?_ hTnorm (norm_nonneg _) (by norm_num)
      rw [hχeq]
      exact hchi
    have hb := htri.trans (add_le_add hnorm1 hnorm2)
    simp only [Rat.cast_add] at hb
    exact hb
  have hshift_props : ∀ kk : ℤ, |kk| ≤ 16 →
      0 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ≤ 2 ∧
      (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).1 ^ 2 +
        (gsub (Sbox kk) ((shiftI kk : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [gsub, Sbox, Spos, shiftI, tQ]
    interval_cases kk <;> decide +kernel
  have hUrat : ∀ kk : ℤ, |kk| ≤ 16 →
      let U := Ut kk
      0 ≤ U.1 - 1 / 50000 ∧ 0 ≤ U.2.1 - 1 / 50000 ∧
      0 ≤ U.2.2.1 - 1 / 50000 ∧ 0 ≤ U.2.2.2 - 1 / 50000 ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 1) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 2) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.1 - 1 / 50000) ^ 2 ∧
      ((Sbox kk).1 + 3) ^ 2 + (Sbox kk).2 ^ 2 ≤ (U.2.2.2 - 1 / 50000) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [Ut, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSigRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (-53 / 100 : ℚ) ≤ sigTab kk ∧ sigTab kk + 1 / 50000 ≤ (Sbox kk).1 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [sigTab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hDRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) < dQtab kk ∧
      (dQtab kk + 1 / 10000) ^ 2 ≤ ((Sbox kk).1 - 1) ^ 2 + (Sbox kk).2 ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [dQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hZRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ ZQtab kk ∧
      (Sbox kk).1 ^ 2 + (Sbox kk).2 ^ 2 ≤ (ZQtab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [ZQtab, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hUpRat : ∀ kk : ℤ, |kk| ≤ 16 →
      (0 : ℚ) ≤ UpTab kk ∧
      (Pbox (Sbox kk) (shiftI kk) 5).1 ^ 2 + (Pbox (Sbox kk) (shiftI kk) 5).2 ^ 2 ≤
        (UpTab kk) ^ 2 := by
    intro kk hkk
    have hklo : -16 ≤ kk := (abs_le.mp hkk).1
    have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
    dsimp only [UpTab, Pbox, Sbox, Spos, tQ]
    interval_cases kk <;> decide +kernel
  have hSbox_ne_one : ∀ kk : ℤ, |kk| ≤ 16 → TC (Sbox kk) - 1 ≠ 0 := by
    intro kk hkk hzero
    have hd := hDRat kk hkk
    have hpos : (0 : ℝ) < ((dQtab kk : ℚ) : ℝ) := by exact_mod_cast hd.1
    have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by
          have := hd.1; have := hd.2; nlinarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by
        dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hz : ‖TC (Sbox kk) - 1‖ = 0 := by rw [hzero]; simp
    have hpos' : (0 : ℝ) < ((dQtab kk + 1 / 10000 : ℚ) : ℝ) := by
      have := hd.1; exact_mod_cast (show (0:ℚ) < dQtab kk + 1/10000 by linarith)
    linarith
  have hU_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) ∧
      ‖circleMap cC Rrad (π * (kk : ℝ) / 16) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by
    intro kk hkk
    have hcl := hSbox_close kk hkk
    have hrat := hUrat kk hkk
    have h0 : ‖TC (Sbox kk)‖ ≤ (((Ut kk).1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := (Ut kk).1 - 1 / 50000) hrat.1 hrat.2.2.2.2.1
      push_cast at h
      simpa only [TC] using h
    have h1 : ‖TC (Sbox kk) + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 1, (Sbox kk).2))
        (U := (Ut kk).2.1 - 1 / 50000) hrat.2.1 hrat.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 1 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h2 : ‖TC (Sbox kk) + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 2, (Sbox kk).2))
        (U := (Ut kk).2.2.1 - 1 / 50000) hrat.2.2.1 hrat.2.2.2.2.2.2.1
      have heq : (((Sbox kk).1 + 2 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 2 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have h3 : ‖TC (Sbox kk) + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) - 1 / 50000 := by
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1 + 3, (Sbox kk).2))
        (U := (Ut kk).2.2.2 - 1 / 50000) hrat.2.2.2.1 hrat.2.2.2.2.2.2.2
      have heq : (((Sbox kk).1 + 3 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I =
          TC (Sbox kk) + 3 := by
        dsimp only [TC]; push_cast; ring
      rw [heq] at h; push_cast at h; exact h
    have hcl_le : ‖circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)‖ ≤ 1 / 50000 := hcl
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) =
          TC (Sbox kk) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h0, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 1 =
          (TC (Sbox kk) + 1) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h1, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 2 =
          (TC (Sbox kk) + 2) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h2, hcl_le])
    · have hsplit : circleMap cC Rrad (π * (kk : ℝ) / 16) + 3 =
          (TC (Sbox kk) + 3) + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [h3, hcl_le])
  have hRe_sig : ∀ kk : ℤ, |kk| ≤ 16 →
      (sigTab kk : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by
    intro kk hkk
    have hsig := hSigRat kk hkk
    have hcl := hSbox_close kk hkk
    have hw : (sigTab kk : ℝ) + 1 / 50000 ≤ (TC (Sbox kk)).re := by
      have hcast : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by
        exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      have hcast' : (sigTab kk : ℝ) + 1 / 50000 = ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by push_cast; ring
      linarith
    have hre_abs : |(circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re| ≤ 1 / 50000 :=
      (Complex.abs_re_le_norm _).trans hcl
    have hre_low : -(1 / 50000 : ℝ) ≤ (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re :=
      (abs_le.mp hre_abs).1
    have hre_eq : (circleMap cC Rrad (π * (kk : ℝ) / 16)).re =
        (TC (Sbox kk)).re + (circleMap cC Rrad (π * (kk : ℝ) / 16) - TC (Sbox kk)).re := by
      simp
    linarith
  have hUp_norm : ∀ kk : ℤ, |kk| ≤ 16 →
      ‖TC (Pbox (Sbox kk) (shiftI kk) 5)‖ ≤ (UpTab kk : ℝ) := by
    intro kk hkk
    have hr := hUpRat kk hkk
    have h := norm_le_of_rat_sq_k7q2 (z := Pbox (Sbox kk) (shiftI kk) 5)
      (U := UpTab kk) hr.1 hr.2
    simpa only [TC] using h
  have hchiq : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hL_decomp : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      DirichletCharacter.LFunction χ s = Gfun s - RemFun s := by
    intro s hs h1
    simpa only [Gfun, Tfun, RemFun] using LFunction_EM4_decomp_k7q2 χ hchiq hs h1
  have hRem_bound : ∀ s : ℂ, -3 < s.re → s ≠ 1 →
      ‖RemFun s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) *
        (12 * ((1 / 30) / (s.re + 3))) := by
    intro s hs h1
    simpa only [RemFun] using EM4_remainder_norm_le_k7q2 χ hchiq hs h1
  let EbdC : ℚ := (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24 * (1 / 3) *
    (12 * ((1 / 30 : ℚ) / (1 / 2 + 3)))
  let EbdR : ℚ := (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24 * (1 / 3) *
    (12 * ((1 / 30 : ℚ) / (49 / 100 + 3)))
  let GdiffCenterQ : ℚ :=
    (Finset.Icc 1 12).sum (fun a =>
      1 * ((1 / 100 : ℚ) * lATab a * (1 + (1 / 100 : ℚ) * lATab a)) +
        (wtMTab a) * ((1 / 100 : ℚ) * lMTab a * (1 + (1 / 100 : ℚ) * lMTab a)) *
          (RmaxQ 1 (103 / 100) + (1 / 100 : ℚ) * RdiffQ 1 (103 / 100)) +
        (wtMTab a) * (1 / 100 : ℚ) * RdiffQ 1 (103 / 100))
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  have hzord : zroot ^ 12 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (12 : ℂ)) 12]
    have harg : ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (12 : ℂ)) = 2 * Real.pi * Complex.I := by
      have h12 : ((12 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rcases thirteen_primitive_gen_exp_k7q2 χ hχ with ⟨k, hk1, hk11, hχgen⟩
  have hχgen' : χ (2 : ZMod 13) = zroot ^ k := by simpa only [zroot] using hχgen
  have hχval12 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      χ ((a : ℕ) : ZMod 13) = zroot ^ ((k * nu a) % 12) := by
    intro a ha
    obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
    have h := thirteen_chi_value_k7q2 χ zroot k hχgen' hzord a ha1 ha12
    interval_cases a <;> (dsimp only [nu] at h ⊢; exact h)
  have hltabA : ∀ a : ℕ, 2 ≤ a → a ≤ 12 → ltab a ≤ lATab a - 1 / 100000 := by
    intro a ha1 ha12
    interval_cases a <;> norm_num [ltab, lATab]
  have hltabM : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → ltab (13 + a) ≤ lMTab a - 1 / 100000 := by
    intro a ha1 ha12
    interval_cases a <;> norm_num [ltab, lMTab]
  have hlogA_bound : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log (a : ℝ) ≤ (lATab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    rcases eq_or_lt_of_le ha1 with h1 | h2
    · rw [← h1]; norm_num [lATab]
    · have h := hlogtab a ha1 (by omega)
      have hh := abs_le.mp h
      have hq := hltabA a (by omega) ha12
      have hqR : (ltab a : ℝ) ≤ (lATab a : ℝ) - 1 / 100000 := by
        have hcast : ((ltab a : ℚ) : ℝ) ≤ ((lATab a - 1 / 100000 : ℚ) : ℝ) := by exact_mod_cast hq
        push_cast at hcast
        linarith
      linarith [hh.2]
  have hlogM_bound : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      Real.log ((13 + a : ℕ) : ℝ) ≤ (lMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h := hlogtab (13 + a) (by omega) (by omega)
    have hh := abs_le.mp h
    have hq := hltabM a ha1 ha12
    have hqR : (ltab (13 + a) : ℝ) ≤ (lMTab a : ℝ) - 1 / 100000 := by
      have hcast : ((ltab (13 + a) : ℚ) : ℝ) ≤ ((lMTab a - 1 / 100000 : ℚ) : ℝ) := by
        exact_mod_cast hq
      push_cast at hcast
      linarith
    have h13a : ((13 + a : ℕ) : ℝ) = (13 : ℝ) + a := by push_cast; ring
    rw [h13a] at hh ⊢
    linarith [hh.2]
  have hlAprops : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      (0 : ℝ) ≤ (lATab a : ℝ) ∧ (lATab a : ℝ) ≤ 3 := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    constructor
    · interval_cases a <;> norm_num [lATab]
    · interval_cases a <;> norm_num [lATab]
  have hlMprops : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      (0 : ℝ) ≤ (lMTab a : ℝ) ∧ (lMTab a : ℝ) ≤ 4 := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    constructor
    · interval_cases a <;> norm_num [lMTab]
    · interval_cases a <;> norm_num [lMTab]
  have hwtM_rat : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ((wtMTab a)⁻¹) ^ 2 ≤ ((13 + a : ℕ) : ℚ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> decide +kernel
  have hwtM_pos : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → (0 : ℝ) < (wtMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hq : (0 : ℚ) < wtMTab a := by
      interval_cases a <;> norm_num [wtMTab]
    exact_mod_cast hq
  have hwtA_center : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → ‖(a : ℂ) ^ (-cC)‖ ≤ (1 : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hbaseC : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    rw [hbaseC, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
    have hre : (-cC).re = -(1 / 2 : ℝ) := by simp [cC]
    rw [hre]
    have hbase : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  have hwtM_center : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(((13 + a : ℕ) : ℂ)) ^ (-cC)‖ ≤ (wtMTab a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hbpos : (0 : ℝ) < ((13 + a : ℕ) : ℝ) := by
      have : (0 : ℝ) < (13 + a : ℕ) := by exact_mod_cast (show 0 < 13 + a by omega)
      exact this
    have hnormc : ‖((13 + a : ℕ) : ℂ) ^ (-cC)‖ =
        ((13 + a : ℕ) : ℝ) ^ (-cC).re := by
      have hbase : ((13 + a : ℕ) : ℂ) = (((13 + a : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    rw [hnormc]
    have hre : (-cC).re = -(1 / 2 : ℝ) := by simp [cC]
    rw [hre]
    have hrew : ((13 + a : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (((13 + a : ℕ) : ℝ)))⁻¹ := by
      rw [Real.rpow_neg hbpos.le, ← Real.sqrt_eq_rpow]
    rw [hrew]
    have hUpos := hwtM_pos a ha
    have hsqrtpos : 0 < Real.sqrt (((13 + a : ℕ) : ℝ)) := Real.sqrt_pos.mpr hbpos
    rw [inv_le_comm₀ hsqrtpos hUpos]
    rw [Real.le_sqrt (by positivity) hbpos.le]
    have hrat := hwtM_rat a ha
    have hratR : (((wtMTab a : ℝ)⁻¹) ^ 2) ≤ ((13 + a : ℕ) : ℝ) := by
      exact_mod_cast hrat
    simpa only [inv_pow] using hratR
  have hPboxCenterLow : ∀ m : ℕ, 1 ≤ m → m ≤ 11 → m ≠ 5 →
      (3 / 5 : ℚ) ^ 2 ≤ (Pbox cQ 0 m).1 ^ 2 + (Pbox cQ 0 m).2 ^ 2 := by
    intro m hm1 hm11 hm5
    interval_cases m <;> first | (exfalso; exact hm5 rfl) | decide +kernel
  have hErrCenter : ∀ m : ℕ, ErrBoxFun cQ 0 m ≤ (3 / 1000 : ℚ) := by
    intro m; decide +kernel
  have hc_ne1 : TC cQ - 1 ≠ 0 := by
    intro hz
    have hre : (TC cQ - 1).re = -(1 / 2 : ℝ) := by
      norm_num [TC, cQ, tQ, Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [hz] at hre
    simp at hre
  have hc1_low : (101 / 100 : ℝ) ≤ ‖cC - 1‖ := by
    have h := norm_ge_of_rat_sq_k7q2 (z := ((-1 / 2 : ℚ), tQ)) (L := 101 / 100)
      (by norm_num) (by norm_num [tQ])
    have heq : ((((-1 / 2 : ℚ) : ℂ) + ((tQ : ℚ) : ℂ) * Complex.I)) = cC - 1 := by
      apply Complex.ext <;> simp [cC, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm0 : ‖cC‖ ≤ 51 / 50 := by
    have h := norm_le_of_rat_sq_k7q2 (z := cQ) (U := 51 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    push_cast at h
    have h' : ‖TC cQ‖ ≤ (51 / 50 : ℝ) := by simpa only [TC] using h
    simpa only [hTCcQ] using h'
  have hcnorm1 : ‖cC + 1‖ ≤ 7 / 4 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 1, cQ.2)) (U := 7 / 4)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 1 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 1 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm2 : ‖cC + 2‖ ≤ 133 / 50 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 2, cQ.2)) (U := 133 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 2 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 2 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcnorm3 : ‖cC + 3‖ ≤ 181 / 50 := by
    have h := norm_le_of_rat_sq_k7q2 (z := (cQ.1 + 3, cQ.2)) (U := 181 / 50)
      (by norm_num) (by norm_num [cQ, tQ])
    have heq : (((((cQ.1 + 3 : ℚ) : ℂ)) + ((cQ.2 : ℚ) : ℂ) * Complex.I)) = cC + 3 := by
      apply Complex.ext <;> simp [cC, cQ, tQ] <;> norm_num
    rw [heq] at h
    push_cast at h
    exact h
  have hcprops0 : 0 ≤ (gsub cQ ((0 : ℚ), 0)).1 ∧ (gsub cQ ((0 : ℚ), 0)).1 ≤ 1 ∧
      -2 ≤ (gsub cQ ((0 : ℚ), 0)).2 ∧ (gsub cQ ((0 : ℚ), 0)).2 ≤ 2 ∧
      (gsub cQ ((0 : ℚ), 0)).1 ^ 2 + (gsub cQ ((0 : ℚ), 0)).2 ^ 2 ≤ 25 / 4 := by
    norm_num [gsub, cQ, tQ]
  have hc_ne19 : ∀ s : ℂ, s = cC → s ≠ 1 := by
    intro s hs h1
    subst hs
    have hre := congrArg Complex.re h1
    simp [cC] at hre
  have hRemC : ‖RemFun cC‖ ≤ (EbdC : ℝ) := by
    have hc_re : cC.re = 1 / 2 := by simp [cC]
    have h1 : cC ≠ 1 := hc_ne19 cC rfl
    have hraw := hRem_bound cC (by rw [hc_re]; norm_num) h1
    rw [hc_re] at hraw
    have hprodC : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 ≤
        (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24 := by
      have h12 : ‖cC‖ * ‖cC + 1‖ ≤ (51 / 50) * (7 / 4) :=
        mul_le_mul hcnorm0 hcnorm1 (norm_nonneg _) (by norm_num)
      have h123 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ ≤ (51 / 50) * (7 / 4) * (133 / 50) :=
        mul_le_mul h12 hcnorm2 (norm_nonneg _) (by norm_num)
      have h1234 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ ≤
          (51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) :=
        mul_le_mul h123 hcnorm3 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right h1234 (by norm_num)
    have hpow : (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 :=
      rpow_neg_le_third_13_k7q2 (by norm_num)
    have hF0 : 0 ≤ 12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3)) := by positivity
    have hstep1 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) :=
      mul_le_mul hprodC hpow (by positivity) (by norm_num)
    have hstep2 : ‖cC‖ * ‖cC + 1‖ * ‖cC + 2‖ * ‖cC + 3‖ / 24 *
          (13 : ℝ) ^ (-(1 / 2 : ℝ)) * (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) ≤
        ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) *
          (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) :=
      mul_le_mul_of_nonneg_right hstep1 hF0
    refine hraw.trans ?_
    refine hstep2.trans ?_
    have hE : (EbdC : ℝ) = ((51 / 50) * (7 / 4) * (133 / 50) * (181 / 50) / 24) * (1 / 3) *
        (12 * ((1 / 30 : ℝ) / ((1 / 2 : ℝ) + 3))) := by
      dsimp only [EbdC]; norm_num
    exact le_of_eq hE.symm
  have hGcenter_approx : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (ErrBoxFun cQ 0 k : ℝ) := by
    have h := hG_box cQ 0 k hk1 hk11 (by simp) hc_ne1 hcprops0.1 hcprops0.2.1 hcprops0.2.2.1
      hcprops0.2.2.2.1 hcprops0.2.2.2.2
      (by intro a ha; simpa only [zroot] using hχval12 a ha)
    simpa only [Gfun] using h
  have RmaxQ_eq : ∀ d Z : ℚ,
      ((25 : ℝ) / 13) / (d : ℝ) + 1 / 2 + (1 / 12) * (Z : ℝ) +
        (Z : ℝ) * ((Z : ℝ) + 1) * ((Z : ℝ) + 2) / 800 = (RmaxQ d Z : ℝ) := by
    intro d Z
    dsimp only [RmaxQ]
    push_cast
    try rfl
    try ring_nf
  have RdiffQ_eq : ∀ d Z : ℚ,
      ((25 : ℝ) / 13) / ((d : ℝ) ^ 2) + 1 / 12 +
        (((Z : ℝ) + 1 / 100) ^ 2 + ((Z : ℝ) + 1 / 100) * (Z : ℝ) + (Z : ℝ) ^ 2 +
          3 * (((Z : ℝ) + 1 / 100) + (Z : ℝ)) + 2) / 800 = (RdiffQ d Z : ℝ) := by
    intro d Z
    dsimp only [RdiffQ]
    push_cast
    try rfl
    try ring_nf
  have hk_eq5 : k = 5 := by
    by_contra hkne5
    have hPnorm_low : (3 / 5 : ℝ) ≤ ‖TC (Pbox cQ 0 k)‖ := by
      have h := norm_ge_of_rat_sq_k7q2 (z := Pbox cQ 0 k) (L := 3 / 5) (by norm_num)
        (hPboxCenterLow k hk1 hk11 hkne5)
      push_cast at h
      simpa only [TC] using h
    have hGnorm_low : (3 / 5 : ℝ) - 3 / 1000 ≤ ‖Gfun (TC cQ)‖ := by
      have hErrCk : ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ ≤ (3 / 1000 : ℝ) := by
        refine hGcenter_approx.trans ?_
        have hq : ((ErrBoxFun cQ 0 k : ℚ) : ℝ) ≤ ((3 / 1000 : ℚ) : ℝ) := by
          exact_mod_cast hErrCenter k
        push_cast at hq
        exact hq
      have htri : ‖TC (Pbox cQ 0 k)‖ ≤
          ‖Gfun (TC cQ)‖ + ‖Gfun (TC cQ) - TC (Pbox cQ 0 k)‖ := by
        have hs : TC (Pbox cQ 0 k) =
            Gfun (TC cQ) - (Gfun (TC cQ) - TC (Pbox cQ 0 k)) := by ring
        rw [congrArg norm hs]
        exact norm_sub_le _ _
      linarith
    have hc_re : cC.re = 1 / 2 := by simp [cC]
    have hc1_ne : cC ≠ 1 := hc_ne19 cC rfl
    have hLc_low : (567 / 1000 : ℝ) ≤ ‖DirichletCharacter.LFunction χ cC‖ := by
      have hde := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hGnorm_c : (3 / 5 : ℝ) - 3 / 1000 ≤ ‖Gfun cC‖ := by
        have h': TC cQ = cC := hTCcQ
        rw [h'] at hGnorm_low
        exact hGnorm_low
      have htri : ‖Gfun cC‖ ≤ ‖DirichletCharacter.LFunction χ cC‖ + ‖RemFun cC‖ := by
        have hs : Gfun cC = DirichletCharacter.LFunction χ cC + RemFun cC := by
          rw [hde]; ring
        rw [hs]
        exact norm_add_le _ _
      have hEbd_le : (EbdC : ℝ) ≤ 3 / 100 := by
        have hq : ((EbdC : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by
          have hq0 : EbdC ≤ (3 / 100 : ℚ) := by dsimp only [EbdC]; norm_num
          exact_mod_cast hq0
        push_cast at hq
        exact hq
      have hRem_le' : ‖RemFun cC‖ ≤ 3 / 100 := hRemC.trans hEbd_le
      linarith [hGnorm_c, htri, hRem_le']
    have hdρ' : ‖ρ₀ - cC‖ < 1 / 100 := by
      rw [hceq]; exact hdρ
    have hρc_le : ‖ρ₀ - cC‖ ≤ 1 / 100 := le_of_lt hdρ'
    have hρnorm0 : ‖ρ₀‖ ≤ 103 / 100 := by
      have hs : ρ₀ = cC + (ρ₀ - cC) := by ring
      calc ‖ρ₀‖ = ‖cC + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 51 / 50 + 1 / 100 := add_le_add hcnorm0 hρc_le
        _ = 103 / 100 := by norm_num
    have hρnorm1 : ‖ρ₀ + 1‖ ≤ 44 / 25 := by
      have hs : ρ₀ + 1 = (cC + 1) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 1‖ = ‖(cC + 1) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 1‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 7 / 4 + 1 / 100 := add_le_add hcnorm1 hρc_le
        _ = 44 / 25 := by norm_num
    have hρnorm2 : ‖ρ₀ + 2‖ ≤ 27 / 10 := by
      have hs : ρ₀ + 2 = (cC + 2) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 2‖ = ‖(cC + 2) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 2‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 133 / 50 + 1 / 100 := add_le_add hcnorm2 hρc_le
        _ ≤ 27 / 10 := by norm_num
    have hρnorm3 : ‖ρ₀ + 3‖ ≤ 37 / 10 := by
      have hs : ρ₀ + 3 = (cC + 3) + (ρ₀ - cC) := by ring
      calc ‖ρ₀ + 3‖ = ‖(cC + 3) + (ρ₀ - cC)‖ := congrArg norm hs
        _ ≤ ‖cC + 3‖ + ‖ρ₀ - cC‖ := norm_add_le _ _
        _ ≤ 181 / 50 + 1 / 100 := add_le_add hcnorm3 hρc_le
        _ ≤ 37 / 10 := by norm_num
    have hρ_re : (49 / 100 : ℝ) ≤ ρ₀.re := by
      have h := Complex.abs_re_le_norm (ρ₀ - cC)
      have h' : |(ρ₀ - cC).re| ≤ 1 / 100 := h.trans hρc_le
      have hlow := (abs_le.mp h').1
      have hcRe : cC.re = 1 / 2 := by simp [cC]
      have hred : (ρ₀ - cC).re = ρ₀.re - cC.re := by simp
      have hlow' : -(1 / 100 : ℝ) ≤ ρ₀.re - cC.re := by rw [← hred]; exact hlow
      rw [hcRe] at hlow'
      linarith
    have hρ_ne1 : ρ₀ ≠ 1 := by
      intro h1
      subst h1
      have hlt : ‖(1 : ℂ) - cC‖ < 1 / 100 := hdρ'
      have hrev : ‖(1 : ℂ) - cC‖ = ‖cC - 1‖ := norm_sub_rev _ _
      linarith [hc1_low, hlt, hrev]
    have hRemR : ‖RemFun ρ₀‖ ≤ (EbdR : ℝ) := by
      have hs : -3 < ρ₀.re := by linarith
      have hraw := hRem_bound ρ₀ hs hρ_ne1
      have hprodR : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 ≤
          (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24 := by
        have h12 : ‖ρ₀‖ * ‖ρ₀ + 1‖ ≤ (103 / 100) * (44 / 25) :=
          mul_le_mul hρnorm0 hρnorm1 (norm_nonneg _) (by norm_num)
        have h123 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ ≤ (103 / 100) * (44 / 25) * (27 / 10) :=
          mul_le_mul h12 hρnorm2 (norm_nonneg _) (by norm_num)
        have h1234 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ ≤
            (103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) :=
          mul_le_mul h123 hρnorm3 (norm_nonneg _) (by norm_num)
        exact div_le_div_of_nonneg_right h1234 (by norm_num)
      have hpow : (13 : ℝ) ^ (-ρ₀.re) ≤ 1 / 3 :=
        rpow_neg_le_third_13_k7q2 (by linarith)
      have hdenpos : (0 : ℝ) < 49 / 100 + 3 := by norm_num
      have hfrac : (1 / 30 : ℝ) / (ρ₀.re + 3) ≤ (1 / 30 : ℝ) / (49 / 100 + 3) := by
        refine div_le_div_of_nonneg_left (by norm_num) hdenpos ?_
        linarith
      have hFrac12 : 12 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) ≤
          12 * ((1 / 30 : ℝ) / (49 / 100 + 3)) :=
        mul_le_mul_of_nonneg_left hfrac (by norm_num)
      have hF0 : 0 ≤ 12 * ((1 / 30 : ℝ) / (49 / 100 + 3)) := by positivity
      have hprodP0 : 0 ≤ ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 := by positivity
      have hstep1 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (13 : ℝ) ^ (-ρ₀.re) ≤
          ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) :=
        mul_le_mul hprodR hpow (by positivity) (by norm_num)
      have hstep2 : ‖ρ₀‖ * ‖ρ₀ + 1‖ * ‖ρ₀ + 2‖ * ‖ρ₀ + 3‖ / 24 * (13 : ℝ) ^ (-ρ₀.re) *
            (12 * ((1 / 30 : ℝ) / (ρ₀.re + 3))) ≤
          ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) *
            (12 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        have hC0 : (0 : ℝ) ≤ 12 * ((1 / 30 : ℝ) / (ρ₀.re + 3)) := by
          have h3 : 0 < ρ₀.re + 3 := by linarith [hρ_re]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        exact mul_le_mul hstep1 hFrac12 hC0 (by norm_num)
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hE : (EbdR : ℝ) = ((103 / 100) * (44 / 25) * (27 / 10) * (37 / 10) / 24) * (1 / 3) *
          (12 * ((1 / 30 : ℝ) / (49 / 100 + 3))) := by
        dsimp only [EbdR]; norm_num
      exact le_of_eq hE.symm
    have hdz : (1 : ℝ) ≤ ‖ρ₀ - 1‖ := by
      have htri : ‖cC - 1‖ ≤ ‖ρ₀ - 1‖ + ‖cC - ρ₀‖ := by
        have hs : cC - 1 = (ρ₀ - 1) + (cC - ρ₀) := by ring
        rw [hs]
        exact norm_add_le _ _
      have hcρ : ‖cC - ρ₀‖ ≤ 1 / 100 := by rw [norm_sub_rev]; exact hρc_le
      linarith [hc1_low, htri, hcρ]
    have hdw : (1 : ℝ) ≤ ‖cC - 1‖ := by linarith [hc1_low]
    have hZc : ‖cC‖ ≤ (103 / 100 : ℝ) := hcnorm0.trans (by norm_num)
    have hRmax0 : (0 : ℝ) ≤ (RmaxQ 1 (103 / 100) : ℝ) := by
      have hq : (0 : ℚ) ≤ RmaxQ 1 (103 / 100) := by dsimp only [RmaxQ]; norm_num
      exact_mod_cast hq
    have hRdiff0 : (0 : ℝ) ≤ (RdiffQ 1 (103 / 100) : ℝ) := by
      have hq : (0 : ℚ) ≤ RdiffQ 1 (103 / 100) := by dsimp only [RdiffQ]; norm_num
      exact_mod_cast hq
    have hRmaxC : ((25 : ℝ) / 13) / 1 + 1 / 2 + (1 / 12) * (103 / 100) +
        (103 / 100) * ((103 / 100) + 1) * ((103 / 100) + 2) / 800 =
        (RmaxQ 1 (103 / 100) : ℝ) := by dsimp only [RmaxQ]; norm_num
    have hRdiffC : ((25 : ℝ) / 13) / ((1 : ℝ) ^ 2) + 1 / 12 +
        (((103 / 100 : ℝ) + 1 / 100) ^ 2 + ((103 / 100 : ℝ) + 1 / 100) * (103 / 100) +
          (103 / 100 : ℝ) ^ 2 + 3 * (((103 / 100 : ℝ) + 1 / 100) + (103 / 100)) + 2) / 800 =
        (RdiffQ 1 (103 / 100) : ℝ) := by dsimp only [RdiffQ]; norm_num
    have hdiff_raw := G_diff_sum_bound_k7q2 χ ρ₀ cC (1 / 100) 1 (103 / 100)
      ((RmaxQ 1 (103 / 100) : ℚ) : ℝ) ((RdiffQ 1 (103 / 100) : ℚ) : ℝ)
      (fun _ => (1 : ℝ)) (fun a => (wtMTab a : ℝ)) (fun a => (lATab a : ℝ)) (fun a => (lMTab a : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hρc_le hdz hdw hZc
      (by intro a ha; exact hwtA_center a ha)
      (fun a ha => hlogA_bound a ha)
      (fun a ha => (hlAprops a ha).1)
      (fun a ha => (hlAprops a ha).2.trans (by norm_num))
      (by intro a ha; exact hwtM_center a ha)
      (fun a ha => hlogM_bound a ha)
      (fun a ha => (hlMprops a ha).1)
      (fun a ha => (hlMprops a ha).2)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_k7q2 a ha1 ha12 ρ₀ cC (1 / 100) (1 : ℝ) (103 / 100)
          (by norm_num) (by norm_num) (by norm_num) hρc_le hdw hdz hZc (by norm_num)).1
        rw [hRmaxC] at h
        exact h)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_k7q2 a ha1 ha12 ρ₀ cC (1 / 100) (1 : ℝ) (103 / 100)
          (by norm_num) (by norm_num) (by norm_num) hρc_le hdw hdz hZc (by norm_num)).2
        rw [hRdiffC] at h
        exact h)
      hRmax0 hRdiff0
    have hdiffCenter_le : ‖Gfun ρ₀ - Gfun cC‖ ≤ (GdiffCenterQ : ℝ) := by
      have hGdiff_eq : Gfun ρ₀ - Gfun cC =
          ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) * (Tfun a ρ₀ - Tfun a cC) := by
        dsimp only [Gfun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a ha; ring
      rw [hGdiff_eq]
      refine hdiff_raw.trans ?_
      have hcast : ((GdiffCenterQ : ℚ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            ((1 : ℝ) * ((1 / 100 : ℝ) * (lATab a : ℝ) * (1 + (1 / 100 : ℝ) * (lATab a : ℝ))) +
              (wtMTab a : ℝ) * ((1 / 100 : ℝ) * (lMTab a : ℝ) * (1 + (1 / 100 : ℝ) * (lMTab a : ℝ))) *
                ((RmaxQ 1 (103 / 100) : ℝ) + (1 / 100 : ℝ) * (RdiffQ 1 (103 / 100) : ℝ)) +
              (wtMTab a : ℝ) * ((1 / 100 : ℝ) * (RdiffQ 1 (103 / 100) : ℝ))) := by
        dsimp only [GdiffCenterQ]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro a ha
        ring
      rw [hcast]
    have hdiff_bound : ‖DirichletCharacter.LFunction χ cC‖ < 567 / 1000 := by
      have hde_c := hL_decomp cC (by rw [hc_re]; norm_num) hc1_ne
      have hde_r := hL_decomp ρ₀ (by linarith) hρ_ne1
      have h0 : Gfun ρ₀ = RemFun ρ₀ := by
        have h := hde_r
        rw [hLρ] at h
        exact sub_eq_zero.mp h.symm
      have hdiff_eq : DirichletCharacter.LFunction χ cC =
          (Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC) := by
        rw [hde_c, h0]; ring
      have hLdiff_le : ‖DirichletCharacter.LFunction χ cC‖ ≤
          ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) := by
        calc ‖DirichletCharacter.LFunction χ cC‖ =
              ‖(Gfun cC - Gfun ρ₀) + (RemFun ρ₀ - RemFun cC)‖ := by rw [hdiff_eq]
          _ ≤ ‖Gfun cC - Gfun ρ₀‖ + ‖RemFun ρ₀ - RemFun cC‖ := norm_add_le _ _
          _ = ‖Gfun ρ₀ - Gfun cC‖ + ‖RemFun ρ₀ - RemFun cC‖ := by rw [norm_sub_rev]
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + (‖RemFun ρ₀‖ + ‖RemFun cC‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ ≤ ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) :=
              add_le_add le_rfl (add_le_add hRemR hRemC)
      have hGq : GdiffCenterQ ≤ (48 / 100 : ℚ) := by decide +kernel
      have hECq : EbdC ≤ (3 / 100 : ℚ) := by dsimp only [EbdC]; norm_num
      have hERq : EbdR ≤ (3 / 100 : ℚ) := by dsimp only [EbdR]; norm_num
      have hGr : ((GdiffCenterQ : ℚ) : ℝ) ≤ ((48 / 100 : ℚ) : ℝ) := by exact_mod_cast hGq
      push_cast at hGr
      have hECr : ((EbdC : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by exact_mod_cast hECq
      push_cast at hECr
      have hERr : ((EbdR : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by exact_mod_cast hERq
      push_cast at hERr
      have hG_le' : ‖Gfun ρ₀ - Gfun cC‖ ≤ (48 / 100 : ℝ) := hdiffCenter_le.trans hGr
      have h1 : (EbdR : ℝ) + (EbdC : ℝ) ≤ (6 / 100 : ℝ) := by
        have h2 := add_le_add hERr hECr
        have h3 : (3 / 100 : ℝ) + 3 / 100 = 6 / 100 := by norm_num
        rwa [h3] at h2
      have hsum : ‖Gfun ρ₀ - Gfun cC‖ + ((EbdR : ℝ) + (EbdC : ℝ)) ≤ (54 / 100 : ℝ) := by
        have h2 := add_le_add hG_le' h1
        have h3 : (48 / 100 : ℝ) + 6 / 100 = 54 / 100 := by norm_num
        rwa [h3] at h2
      have hlt54 : (54 / 100 : ℝ) < 567 / 1000 := by norm_num
      exact (hLdiff_le.trans hsum).trans_lt hlt54
    linarith [hLc_low, hdiff_bound]
  have hχval5 : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      χ ((a : ℕ) : ZMod 13) = Complex.exp (2 * Real.pi * Complex.I / 12) ^ ((5 * nu a) % 12) := by
    intro a ha
    have h := hχval12 a ha
    rw [hk_eq5] at h
    simpa only [zroot] using h
  -- uniform weight bounds on grid points
  have hwt_gridA : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(a : ℂ) ^ (-TC (Sbox kk))‖ ≤ (5 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hbaseC : (a : ℂ) = ((a : ℝ) : ℂ) := by push_cast; rfl
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hq : (-53 / 100 : ℚ) ≤ sigTab kk + 1 / 50000 := by linarith [hsig.1]
      have h3 : (-53 / 100 : ℝ) ≤ ((sigTab kk + 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hq
      have h4 : ((sigTab kk + 1 / 50000 : ℚ) : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hsig.2
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      rw [hre]
      linarith
    rw [hbaseC, Complex.norm_cpow_eq_rpow_re_of_pos hapos]
    have hbase : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hexp : (-(TC (Sbox kk))).re ≤ 3 / 5 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : (a : ℝ) ^ (-(TC (Sbox kk))).re ≤ (a : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have ha12R : (a : ℝ) ≤ 12 := by exact_mod_cast ha12
    have h2 : (a : ℝ) ^ (3 / 5 : ℝ) ≤ (12 : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ha12R (by norm_num)
    exact h1.trans (h2.trans rpow_12_three_fifths_le_five_k7q2)
  have hwt_gridM : ∀ (kk : ℤ), |kk| ≤ 16 → ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      ‖(((13 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ ≤ (7 : ℝ) := by
    intro kk hkk a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have hbpos : (0 : ℝ) < ((13 + a : ℕ) : ℝ) := by
      have : (0 : ℝ) < (13 + a : ℕ) := by exact_mod_cast (show 0 < 13 + a by omega)
      exact this
    have hsig := hSigRat kk hkk
    have hwre : (-53 / 100 : ℝ) ≤ (TC (Sbox kk)).re := by
      have hre : (TC (Sbox kk)).re = (((Sbox kk).1 : ℚ) : ℝ) := by simp [TC]
      have hq : (-53 / 100 : ℚ) ≤ (Sbox kk).1 := by linarith [hsig.1, hsig.2]
      have hqR : (-53 / 100 : ℝ) ≤ (((Sbox kk).1 : ℚ) : ℝ) := by exact_mod_cast hq
      rw [hre]; exact hqR
    have hnormc : ‖(((13 + a : ℕ) : ℂ)) ^ (-TC (Sbox kk))‖ =
        ((13 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re := by
      have hbase : ((13 + a : ℕ) : ℂ) = (((13 + a : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    rw [hnormc]
    have hbase : (1 : ℝ) ≤ ((13 + a : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 13 + a by omega)
    have hexp : (-(TC (Sbox kk))).re ≤ 3 / 5 := by
      have : (-(TC (Sbox kk))).re = -(TC (Sbox kk)).re := by simp
      rw [this]; linarith
    have h1 : ((13 + a : ℕ) : ℝ) ^ (-(TC (Sbox kk))).re ≤
        ((13 + a : ℕ) : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    have hb25 : ((13 + a : ℕ) : ℝ) ≤ 25 := by
      have : (13 + a : ℕ) ≤ 25 := by omega
      exact_mod_cast this
    have h2 : ((13 + a : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (25 : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hb25 (by norm_num)
    exact h1.trans (h2.trans rpow_25_three_fifths_le_seven_k7q2)
  have hlogA_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 12 → Real.log (a : ℝ) ≤ (5 / 2 : ℝ) := by
    intro a ha
    have h1 := hlogA_bound a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h2 : (lATab a : ℝ) ≤ (5 / 2 : ℝ) := by
      interval_cases a <;> norm_num [lATab]
    linarith
  have hlogM_le_const : ∀ a : ℕ, a ∈ Finset.Icc 1 12 →
      Real.log ((13 + a : ℕ) : ℝ) ≤ (13 / 4 : ℝ) := by
    intro a ha
    have h1 := hlogM_bound a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha12 := (Finset.mem_Icc.mp ha).2
    have h2 : (lMTab a : ℝ) ≤ (13 / 4 : ℝ) := by
      interval_cases a <;> norm_num [lMTab]
    linarith
  have hgrid_main : ‖DirichletCharacter.LFunction χ (circleMap cC Rrad (π * (kk : ℝ) / 16))‖ ≤ 49 / 20 := by
    set s : ℂ := circleMap cC Rrad (π * (kk : ℝ) / 16) with hsdef
    have hcl := hSbox_close kk hkk
    have hcl_s : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
    have hsig := hSigRat kk hkk
    have hdpos : 0 < (dQtab kk : ℝ) := by exact_mod_cast (hDRat kk hkk).1
    have hdQposQ : (0 : ℚ) < dQtab kk := (hDRat kk hkk).1
    have hUp_le := hUp_norm kk hkk
    have hB1 : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have hd := hDRat kk hkk
      have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
        (L := dQtab kk + 1 / 10000) (by linarith [hd.1]) hd.2
      have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
          TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
      rwa [heq] at h
    have hdw : (dQtab kk : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
      have := hB1
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith
    have hdz : (dQtab kk : ℝ) ≤ ‖s - 1‖ := by
      have htri : ‖TC (Sbox kk) - 1‖ ≤ ‖s - 1‖ + ‖s - TC (Sbox kk)‖ := by
        have hs : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [hs]
        exact norm_sub_le _ _
      have hcl' : ‖s - TC (Sbox kk)‖ ≤ 1 / 50000 := by simpa only [hsdef] using hcl
      have hpos : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by push_cast; ring
      linarith [hB1, htri, hcl']
    have hZ_le : ‖TC (Sbox kk)‖ ≤ (ZQtab kk : ℝ) := by
      have hZ := hZRat kk hkk
      have h := norm_le_of_rat_sq_k7q2 (z := ((Sbox kk).1, (Sbox kk).2))
        (U := ZQtab kk) hZ.1 hZ.2
      simpa only [TC] using h
    have hRmax0 : (0 : ℝ) ≤ (RmaxQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RmaxQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 := by linarith
        have hZ2 : (0 : ℚ) ≤ ZQtab kk + 2 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RmaxQ]
        positivity
      exact_mod_cast hq
    have hRdiff0 : (0 : ℝ) ≤ (RdiffQ (dQtab kk) (ZQtab kk) : ℝ) := by
      have hq : (0 : ℚ) ≤ RdiffQ (dQtab kk) (ZQtab kk) := by
        have hZ0 : (0 : ℚ) ≤ ZQtab kk := (hZRat kk hkk).1
        have hZ1 : (0 : ℚ) ≤ ZQtab kk + 1 / 100 := by linarith
        have hd0 : (0 : ℚ) ≤ dQtab kk := hdQposQ.le
        dsimp only [RdiffQ]
        positivity
      exact_mod_cast hq
    have hdiff_raw := G_diff_sum_bound_k7q2 χ s (TC (Sbox kk)) (1 / 50000)
      ((dQtab kk : ℚ) : ℝ) ((ZQtab kk : ℚ) : ℝ) ((RmaxQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ) ((RdiffQ (dQtab kk) (ZQtab kk) : ℚ) : ℝ)
      (fun _ => (5 : ℝ)) (fun _ => (7 : ℝ)) (fun _ => (5 / 2 : ℝ)) (fun _ => (13 / 4 : ℝ))
      (by norm_num) (by norm_num) hdpos hcl_s hdz hdw hZ_le
      (fun a ha => hwt_gridA kk hkk a ha)
      (fun a ha => hlogA_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => hwt_gridM kk hkk a ha)
      (fun a ha => hlogM_le_const a ha)
      (fun a ha => by norm_num)
      (fun a ha => by norm_num)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_k7q2 a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).1
        rw [RmaxQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      (fun a ha => by
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have h := (R_uniform_bounds_k7q2 a ha1 ha12 s (TC (Sbox kk)) (1 / 50000)
          (dQtab kk : ℝ) (ZQtab kk : ℝ) (by norm_num) (by norm_num) hdpos hcl_s hdw hdz hZ_le
          (by exact_mod_cast (hZRat kk hkk).1)).2
        rw [RdiffQ_eq (dQtab kk) (ZQtab kk)] at h
        exact h)
      hRmax0 hRdiff0
    have hGdiff_le : ‖Gfun s - Gfun (TC (Sbox kk))‖ ≤ (GdiffQ kk : ℝ) := by
      have hGdiff_eq : Gfun s - Gfun (TC (Sbox kk)) =
          ∑ a ∈ Finset.Icc 1 12, χ ((a : ℕ) : ZMod 13) *
            (Tfun a s - Tfun a (TC (Sbox kk))) := by
        dsimp only [Gfun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a ha; ring
      rw [hGdiff_eq]
      refine hdiff_raw.trans ?_
      have hcast : ((GdiffQ kk : ℚ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            ((fun _ : ℕ => (5 : ℝ) * ((1 / 50000 : ℝ) * (5 / 2 : ℝ) *
                (1 + (1 / 50000 : ℝ) * (5 / 2 : ℝ))) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * (13 / 4 : ℝ) *
                (1 + (1 / 50000 : ℝ) * (13 / 4 : ℝ))) *
                ((RmaxQ (dQtab kk) (ZQtab kk) : ℝ) +
                  (1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ)) +
              (7 : ℝ) * ((1 / 50000 : ℝ) * (RdiffQ (dQtab kk) (ZQtab kk) : ℝ))) a) := by
        dsimp only [GdiffQ]
        rw [Finset.sum_const, Nat.card_Icc]
        push_cast
        ring
      rw [hcast]
    have hGbox_k := hG_box (Sbox kk) (shiftI kk) 5 (by norm_num) (by norm_num)
      (hshift_val kk) (hSbox_ne_one kk hkk)
      (hshift_props kk hkk).1 (hshift_props kk hkk).2.1
      (hshift_props kk hkk).2.2.1 (hshift_props kk hkk).2.2.2.1
      (hshift_props kk hkk).2.2.2.2
      (by intro a ha; exact hχval5 a ha)
    have hGbox_k' : ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)‖ ≤
        (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) := by
      simpa only [Gfun] using hGbox_k
    have hG_le : ‖Gfun s‖ ≤ (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
        (GdiffQ kk : ℝ) := by
      have htri1 : ‖Gfun s‖ ≤ ‖Gfun (TC (Sbox kk))‖ + ‖Gfun s - Gfun (TC (Sbox kk))‖ := by
        have hs : Gfun s = Gfun (TC (Sbox kk)) + (Gfun s - Gfun (TC (Sbox kk))) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      have htri2 : ‖Gfun (TC (Sbox kk))‖ ≤
          ‖TC (Pbox (Sbox kk) (shiftI kk) 5)‖ +
            ‖Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)‖ := by
        have hs : Gfun (TC (Sbox kk)) = TC (Pbox (Sbox kk) (shiftI kk) 5) +
            (Gfun (TC (Sbox kk)) - TC (Pbox (Sbox kk) (shiftI kk) 5)) := by ring
        rw [congrArg norm hs]; exact norm_add_le _ _
      linarith
    -- remainder bound at grid point
    have hs_re_gt : (-3 : ℝ) < s.re := by
      have hre := hRe_sig kk hkk
      have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
      have : s.re = (circleMap cC Rrad (π * (kk : ℝ) / 16)).re := by simp [hsdef]
      linarith
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have hcl1 : ‖1 - TC (Sbox kk)‖ ≤ 1 / 50000 := by
        simpa only [← hsdef, h1] using hcl
      have hd : ‖TC (Sbox kk) - 1‖ ≤ 1 / 50000 := by
        have htri : TC (Sbox kk) - 1 = (s - 1) - (s - TC (Sbox kk)) := by ring
        rw [htri, h1]
        have hsub0 : (1 : ℂ) - 1 = 0 := by ring
        rw [hsub0, zero_sub, norm_neg]
        exact hcl1
      have hdQ := hDRat kk hkk
      have hge : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        have h := norm_ge_of_rat_sq_k7q2 (z := ((Sbox kk).1 - 1, (Sbox kk).2))
          (L := dQtab kk + 1 / 10000) (by linarith [hdQ.1]) hdQ.2
        have heq : (((((Sbox kk).1 - 1 : ℚ) : ℂ) + ((Sbox kk).2 : ℂ) * Complex.I)) =
            TC (Sbox kk) - 1 := by dsimp only [TC]; push_cast; ring
        rw [heq] at h
        exact h
      have hmin : (1 / 1000 : ℚ) ≤ dQtab kk := by
        have hklo : -16 ≤ kk := (abs_le.mp hkk).1
        have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
        interval_cases kk <;> (dsimp only [dQtab]; decide +kernel)
      have hminR : ((1 / 1000 : ℚ) : ℝ) ≤ (dQtab kk : ℝ) := by exact_mod_cast hmin
      push_cast at hminR
      have hplus : ((dQtab kk + 1 / 10000 : ℚ) : ℝ) = (dQtab kk : ℝ) + 1 / 10000 := by
        push_cast; ring
      linarith
    have hRem_le : ‖RemFun s‖ ≤ (RemQ kk : ℝ) := by
      have hraw := hRem_bound s hs_re_gt hs_ne1
      have hU := hU_norm kk hkk
      have hprodG : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 ≤
          (((Ut kk).1 : ℚ) * ((Ut kk).2.1 : ℚ) * ((Ut kk).2.2.1 : ℚ) *
            ((Ut kk).2.2.2 : ℚ) / 24 : ℚ) := by
        have h1 : ‖s‖ ≤ (((Ut kk).1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.1
        have h2 : ‖s + 1‖ ≤ (((Ut kk).2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.1
        have h3 : ‖s + 2‖ ≤ (((Ut kk).2.2.1 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.1
        have h4 : ‖s + 3‖ ≤ (((Ut kk).2.2.2 : ℚ) : ℝ) := by simpa only [hsdef] using hU.2.2.2
        have hrat := hUrat kk hkk
        have hU1n : (0 : ℝ) ≤ ((Ut kk).1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.1
          have heq : (((Ut kk).1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU2n : (0 : ℝ) ≤ ((Ut kk).2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.1
          have heq : (((Ut kk).2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU3n : (0 : ℝ) ≤ ((Ut kk).2.2.1 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.1
          have heq : (((Ut kk).2.2.1 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.1 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have hU4n : (0 : ℝ) ≤ ((Ut kk).2.2.2 : ℝ) := by
          have hR : (0 : ℝ) ≤ (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2.2.1
          have heq : (((Ut kk).2.2.2 - 1 / 50000 : ℚ) : ℝ) = ((Ut kk).2.2.2 : ℝ) - 1 / 50000 := by push_cast; ring
          linarith
        have h12 : ‖s‖ * ‖s + 1‖ ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
          have := mul_le_mul h1 h2 (norm_nonneg _) hU1n
          push_cast at this ⊢
          exact this
        have h123 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
          have hn3 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 : ℚ) : ℝ) := by
            have : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 := by
              have := hrat.1; have := hrat.2.1; nlinarith
            exact_mod_cast this
          have := mul_le_mul h12 h3 (norm_nonneg _) hn3
          push_cast at this ⊢
          exact this
        have h1234 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) := by
          have hn4 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 : ℚ) : ℝ) := by
            have hq1 : (0 : ℚ) ≤ (Ut kk).1 := by have := hrat.1; linarith
            have hq2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := hrat.2.1; linarith
            have hq3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := hrat.2.2.1; linarith
            have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 :=
              mul_nonneg (mul_nonneg hq1 hq2) hq3
            exact_mod_cast hq
          have := mul_le_mul h123 h4 (norm_nonneg _) hn4
          push_cast at this ⊢
          exact this
        have hEq : ((((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24) =
            (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
          push_cast; ring
        calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24
            ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 : ℚ) : ℝ) / 24 :=
              div_le_div_of_nonneg_right h1234 (by norm_num)
          _ = (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := hEq
      have hfac_le : (13 : ℝ) ^ (-s.re) ≤ (remFac kk : ℝ) := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        dsimp only [remFac]
        by_cases h1 : (49 / 100 : ℚ) ≤ sigTab kk
        · rw [if_pos h1]
          have h1R : ((49 / 100 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h1
          push_cast at h1R
          have := rpow_neg_le_third_13_k7q2 (by linarith : (49 / 100 : ℝ) ≤ s.re)
          simpa using this
        · by_cases h2 : (3 / 10 : ℚ) ≤ sigTab kk
          · rw [if_neg h1, if_pos h2]
            have h2R : ((3 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h2
            push_cast at h2R
            have := rpow_neg_le_half_13_k7q2 (by linarith : (3 / 10 : ℝ) ≤ s.re)
            simpa using this
          · by_cases h3 : (0 : ℚ) ≤ sigTab kk
            · rw [if_neg h1, if_neg h2, if_pos h3]
              have h3R : (0 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h3
              have := rpow_neg_le_one_13_k7q2 (by linarith : (0 : ℝ) ≤ s.re)
              simpa using this
            · by_cases h4 : (-1 / 10 : ℚ) ≤ sigTab kk
              · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
                have h4R : ((-1 / 10 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h4
                push_cast at h4R
                have := rpow_neg_le_three_halves_13_k7q2 (by linarith : (-1 / 10 : ℝ) ≤ s.re)
                simpa using this
              · by_cases h5 : (-1 / 4 : ℚ) ≤ sigTab kk
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                  have h5R : ((-1 / 4 : ℚ) : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast h5
                  push_cast at h5R
                  have := rpow_neg_le_nineteen_tenths_13_k7q2 (by linarith : (-1 / 4 : ℝ) ≤ s.re)
                  simpa using this
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                  have := rpow_neg_le_four_13_k7q2 (by linarith : (-53 / 100 : ℝ) ≤ s.re)
                  simpa using this
      have hdenpos : (0 : ℝ) < (sigTab kk : ℝ) + 3 := by
        have hlow : (-53 / 100 : ℝ) ≤ (sigTab kk : ℝ) := by exact_mod_cast hsig.1
        linarith
      have hden_le : (sigTab kk : ℝ) + 3 ≤ s.re + 3 := by
        have hσ : (sigTab kk : ℝ) ≤ s.re := by simpa only [hsdef] using hRe_sig kk hkk
        linarith
      have hfrac_le : (1 / 30 : ℝ) / (s.re + 3) ≤ (1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by norm_num) hdenpos hden_le
      have hfac12_le : 12 * ((1 / 30 : ℝ) / (s.re + 3)) ≤
          12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
      have hfac0 : 0 ≤ (remFac kk : ℝ) := by
        have : (0 : ℚ) ≤ remFac kk := by
          dsimp only [remFac]
          split_ifs <;> norm_num
        exact_mod_cast this
      have hprod0 : 0 ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) := by
        have hq : (0 : ℚ) ≤ (Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 := by
          have h1 : (0 : ℚ) ≤ (Ut kk).1 := by have := (hUrat kk hkk).1; linarith
          have h2 : (0 : ℚ) ≤ (Ut kk).2.1 := by have := (hUrat kk hkk).2.1; linarith
          have h3 : (0 : ℚ) ≤ (Ut kk).2.2.1 := by have := (hUrat kk hkk).2.2.1; linarith
          have h4 : (0 : ℚ) ≤ (Ut kk).2.2.2 := by have := (hUrat kk hkk).2.2.2.1; linarith
          have h12 := mul_nonneg h1 h2
          have h123 := mul_nonneg h12 h3
          have h1234 := mul_nonneg h123 h4
          exact div_nonneg h1234 (by norm_num)
        exact_mod_cast hq
      have hstep1 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) :=
        mul_le_mul hprodG hfac_le (by positivity) hprod0
      have hstep2 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * (13 : ℝ) ^ (-s.re) *
            (12 * ((1 / 30 : ℝ) / (s.re + 3))) ≤
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        have hC0 : (0 : ℝ) ≤ 12 * ((1 / 30 : ℝ) / (s.re + 3)) := by
          have h3 : 0 < s.re + 3 := by linarith [hs_re_gt]
          exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) h3.le)
        have hB0 : (0 : ℝ) ≤ (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) := mul_nonneg hprod0 hfac0
        exact mul_le_mul hstep1 hfac12_le hC0 hB0
      refine hraw.trans ?_
      refine hstep2.trans ?_
      have hEq : (RemQ kk : ℝ) =
          (((Ut kk).1 * (Ut kk).2.1 * (Ut kk).2.2.1 * (Ut kk).2.2.2 / 24 : ℚ) : ℝ) *
            (remFac kk : ℝ) * (12 * ((1 / 30 : ℝ) / ((sigTab kk : ℝ) + 3))) := by
        dsimp only [RemQ]
        push_cast
        try rfl
        try ring_nf
      exact le_of_eq hEq.symm
    have hL_le : ‖DirichletCharacter.LFunction χ s‖ ≤
        (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
          (GdiffQ kk : ℝ) + (RemQ kk : ℝ) := by
      have hde := hL_decomp s hs_re_gt hs_ne1
      have htri : ‖DirichletCharacter.LFunction χ s‖ ≤ ‖Gfun s‖ + ‖RemFun s‖ := by
        rw [hde]
        exact norm_sub_le _ _
      linarith [hG_le, hRem_le]
    have hsFac_nonnegR : ∀ (sh : ℤ) (n : ℕ), 1 ≤ n → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
        0 ≤ (sFac sh n : ℝ) := by
      intro sh n hn hsh
      rcases hsh with h | h | h
      · subst h
        dsimp only [sFac]
        simp only [show (-1 : ℤ) ≠ 1 by norm_num, if_false,
          show (-1 : ℤ) = -1 by norm_num, if_true]
        positivity
      · subst h
        dsimp only [sFac]
        simp only [show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        norm_num
      · subst h
        dsimp only [sFac]
        simp only [if_true]
        have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
        exact_mod_cast (by positivity : (0 : ℚ) ≤ 1 / (n : ℚ))
    have hcoord_le_norm : ∀ z : ℚ × ℚ,
        |(z.1 : ℝ)| ≤ ‖TC z‖ ∧ |(z.2 : ℝ)| ≤ ‖TC z‖ := by
      intro z
      constructor
      · have h := Complex.abs_re_le_norm (TC z)
        have hre : (TC z).re = (z.1 : ℝ) := by simp [TC]
        simpa [hre] using h
      · have h := Complex.abs_im_le_norm (TC z)
        have him : (TC z).im = (z.2 : ℝ) := by simp [TC]
        simpa [him] using h
    have hboxAny_norm : ∀ (S : ℚ × ℚ) (sh : ℤ) (n : ℕ),
        1 ≤ n → n ≤ 25 → (sh = -1 ∨ sh = 0 ∨ sh = 1) →
        0 ≤ (gsub S ((sh : ℚ), 0)).1 → (gsub S ((sh : ℚ), 0)).1 ≤ 1 →
        -2 ≤ (gsub S ((sh : ℚ), 0)).2 → (gsub S ((sh : ℚ), 0)).2 ≤ 2 →
        (gsub S ((sh : ℚ), 0)).1 ^ 2 + (gsub S ((sh : ℚ), 0)).2 ^ 2 ≤ 25 / 4 →
        ‖TC (boxAny S sh n)‖ ≤ (sFac sh n : ℝ) * (1 + 1 / 10000) := by
      intro S sh n hn1 hn25 hsh hσ0 hσ1 ht0 ht1 hSn
      have hcberr := hcbox_err (gsub S ((sh : ℚ), 0)) n hn1 (by omega) hσ0 hσ1 ht0 ht1 hSn
      have hpow : ‖(n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0)))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
        have hre : (-TC (gsub S ((sh : ℚ), 0))).re =
            -((gsub S ((sh : ℚ), 0)).1 : ℝ) := by simp [TC]
        rw [hre]
        have hσ0R : (0 : ℝ) ≤ ((gsub S ((sh : ℚ), 0)).1 : ℝ) := by exact_mod_cast hσ0
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith [hσ0R])
      have hcb_norm : ‖TC (cbox (gsub S ((sh : ℚ), 0)) n)‖ ≤ 1 + 1 / 10000 := by
        have htri := norm_sub_le ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))))
          (((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0)))) -
            TC (cbox (gsub S ((sh : ℚ), 0)) n))
        have heq : TC (cbox (gsub S ((sh : ℚ), 0)) n) =
            (n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
              ((n : ℂ) ^ (-TC (gsub S ((sh : ℚ), 0))) -
                TC (cbox (gsub S ((sh : ℚ), 0)) n)) := by ring
        rw [heq]
        exact htri.trans (add_le_add hpow hcberr)
      have hboxTC : TC (boxAny S sh n) =
          ((sFac sh n : ℚ) : ℂ) * TC (cbox (gsub S ((sh : ℚ), 0)) n) := by
        dsimp only [boxAny]
        exact pair_scale_toC_z4q7 (sFac sh n) (cbox (gsub S ((sh : ℚ), 0)) n)
      rw [hboxTC, norm_mul]
      have hsc : ((sFac sh n : ℚ) : ℂ) = ((sFac sh n : ℝ) : ℂ) := by push_cast; rfl
      rw [hsc, Complex.norm_real, Real.norm_eq_abs]
      have hfac := hsFac_nonnegR sh n hn1 hsh
      rw [abs_of_nonneg hfac]
      exact mul_le_mul_of_nonneg_left hcb_norm hfac
    have hRbox_norm : ∀ (S : ℚ × ℚ) (a : ℕ), 1 ≤ a → a ≤ 12 → TC S - 1 ≠ 0 →
        ‖TC S‖ ≤ 21 / 10 → (1 / 20 : ℝ) ≤ ‖TC S - 1‖ →
        ‖TC (RboxS S a)‖ ≤ 41 ∧
          ((1 : ℝ) ≤ ‖TC S - 1‖ → ‖TC (RboxS S a)‖ ≤ 11 / 4) := by
      intro S a ha1 ha12 hSne hZ hd20
      have hreq := hRspec S a ha1 ha12 hSne
      have h13a14 : (14 : ℝ) ≤ (((13 + a : ℕ) : ℝ)) := by
        exact_mod_cast (show 14 ≤ 13 + a by omega)
      have h13a25 : (((13 + a : ℕ) : ℝ)) ≤ 25 := by
        exact_mod_cast (show 13 + a ≤ 25 by omega)
      have hAterm : ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ ≤
          2 * ‖TC S - 1‖⁻¹ := by
        rw [norm_mul, norm_div, Complex.norm_natCast, norm_inv]
        have h13norm : ‖(13 : ℂ)‖ = 13 := by norm_num
        rw [h13norm]
        have hcoef : (((13 + a : ℕ) : ℝ)) / 13 ≤ 2 := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 13)]
          linarith [h13a25]
        exact mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr (norm_nonneg _))
      have hBterm : ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ ≤ 21 / 100 := by
        rw [norm_div, norm_mul]
        have h13norm : ‖(13 : ℂ)‖ = 13 := by norm_num
        have hden : ‖(12 : ℂ) * (((13 + a : ℕ) : ℂ))‖ = 12 * (((13 + a : ℕ) : ℝ)) := by
          rw [norm_mul, Complex.norm_natCast]
          have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
          rw [h12]
        rw [h13norm, hden]
        have hdenpos : (0 : ℝ) < 12 * (((13 + a : ℕ) : ℝ)) := by linarith
        rw [div_le_iff₀ hdenpos]
        nlinarith [hZ, h13a14]
      have hCterm : ‖(2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
          (720 * (((13 + a : ℕ) : ℂ)) ^ 3)‖ ≤ 1 / 25 := by
        rw [norm_div, norm_mul, norm_mul, norm_mul]
        have h2197 : ‖(2197 : ℂ)‖ = 2197 := by norm_num
        rw [h2197]
        have hden : ‖(720 : ℂ) * (((13 + a : ℕ) : ℂ)) ^ 3‖ =
            720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
          rw [h720]
        rw [hden]
        have hS1 : ‖TC S + 1‖ ≤ ‖TC S‖ + 1 := by
          have := norm_add_le (TC S) (1 : ℂ)
          simpa using this
        have hS2 : ‖TC S + 2‖ ≤ ‖TC S‖ + 2 := by
          have := norm_add_le (TC S) (2 : ℂ)
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          simpa [h2] using this
        have hS1' : ‖TC S + 1‖ ≤ 31 / 10 := by linarith [hS1, hZ]
        have hS2' : ‖TC S + 2‖ ≤ 41 / 10 := by linarith [hS2, hZ]
        have hm1 : ‖TC S‖ * ‖TC S + 1‖ ≤ (21 / 10) * (31 / 10) :=
          mul_le_mul hZ hS1' (norm_nonneg _) (by norm_num)
        have hm2 : ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ ≤
            (21 / 10) * (31 / 10) * (41 / 10) :=
          mul_le_mul hm1 hS2' (norm_nonneg _) (by norm_num)
        have hnum_le : 2197 * ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ ≤
            2197 * ((21 / 10) * (31 / 10) * (41 / 10)) := by
          have heq : 2197 * ‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖ =
              2197 * (‖TC S‖ * ‖TC S + 1‖ * ‖TC S + 2‖) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
        have hdenpos : (0 : ℝ) < 720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          have h14pos : (0 : ℝ) < (((13 + a : ℕ) : ℝ)) := by linarith
          positivity
        rw [div_le_iff₀ hdenpos]
        have hden_ge : 720 * (14 : ℝ) ^ 3 ≤ 720 * (((13 + a : ℕ) : ℝ)) ^ 3 := by
          have hpow : (14 : ℝ) ^ 3 ≤ (((13 + a : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h13a14 3
          nlinarith
        have hconst : 2197 * ((21 / 10) * (31 / 10) * (41 / 10)) ≤
            (1 / 25 : ℝ) * (720 * (14 : ℝ) ^ 3) := by norm_num
        nlinarith [hnum_le, hden_ge, hconst]
      have hsplit : ‖TC (RboxS S a)‖ ≤
          ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 +
            ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ +
            ‖(2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
              (720 * (((13 + a : ℕ) : ℂ)) ^ 3)‖ := by
        rw [hreq]
        have h1 := norm_sub_le
          (((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2 +
              (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))))
          ((2197 : ℂ) * TC S * (TC S + 1) * (TC S + 2) /
              (720 * (((13 + a : ℕ) : ℂ)) ^ 3))
        have h2 := norm_add_le
          ((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2)
          ((13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ))))
        have h3 := norm_add_le
          ((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)) (1 / 2 : ℂ)
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h3' : ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2‖ ≤
            ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 := by
          simpa [hhalf] using h3
        have h2' : ‖((((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹) + 1 / 2) +
              (13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ ≤
            ‖(((13 + a : ℕ) : ℂ) / 13 * (TC S - 1)⁻¹)‖ + 1 / 2 +
              ‖(13 : ℂ) * TC S / (12 * (((13 + a : ℕ) : ℂ)))‖ := by
          linarith [h2, h3']
        linarith [h1, h2']
      have hR_le : ‖TC (RboxS S a)‖ ≤ 2 * ‖TC S - 1‖⁻¹ + 1 / 2 + 21 / 100 + 1 / 25 := by
        linarith [hsplit, hAterm, hBterm, hCterm]
      constructor
      · have hpos : (0 : ℝ) < ‖TC S - 1‖ := by linarith
        have hinv20 : ‖TC S - 1‖⁻¹ ≤ 20 := by
          have h := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 20)).2 hd20
          have h20 : ((1 / 20 : ℝ))⁻¹ = 20 := by norm_num
          rwa [h20] at h
        linarith [hR_le, hinv20]
      · intro hd1
        have hpos : (0 : ℝ) < ‖TC S - 1‖ := by linarith
        have hinv1 : ‖TC S - 1‖⁻¹ ≤ 1 := by
          have h := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1)).2 hd1
          simpa using h
        linarith [hR_le, hinv1]
    have hErr_le : ErrBoxFun (Sbox kk) (shiftI kk) 5 ≤ (3 / 20 : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      have hSne := hSbox_ne_one kk hkk
      have hZbound : ‖TC (Sbox kk)‖ ≤ (21 / 10 : ℝ) := by
        have hZrat := hZRat kk hkk
        have h := norm_le_of_rat_sq_k7q2 (z := Sbox kk) (U := ZQtab kk) hZrat.1 hZrat.2
        have h' : ‖TC (Sbox kk)‖ ≤ ((ZQtab kk : ℚ) : ℝ) := by
          push_cast at h
          simpa only [TC] using h
        have hZqR : ((ZQtab kk : ℚ) : ℝ) ≤ (21 / 10 : ℝ) := by
          interval_cases kk <;> (dsimp only [ZQtab]; norm_num)
        exact h'.trans hZqR
      have hdlow : (1 / 20 : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        have hqR : (1 / 20 : ℝ) ≤ (dQtab kk : ℝ) := by
          interval_cases kk <;> (dsimp only [dQtab]; norm_num)
        exact hqR.trans hdw
      have hshift_iff : shiftI kk = -1 ↔ (kk < -10 ∨ 10 < kk) := by
        dsimp only [shiftI]
        by_cases h1 : kk ≤ 5 ∧ -5 ≤ kk
        · rw [if_pos h1]
          constructor <;> intro h <;> omega
        · rw [if_neg h1]
          by_cases h2 : kk ≤ 10 ∧ -10 ≤ kk
          · rw [if_pos h2]
            constructor <;> intro h <;> omega
          · rw [if_neg h2]
            constructor <;> intro h <;> omega
      have hd1fun : shiftI kk = -1 → (1 : ℝ) ≤ ‖TC (Sbox kk) - 1‖ := by
        intro hshm
        have hr : kk < -10 ∨ 10 < kk := hshift_iff.mp hshm
        have hqR : (1 : ℝ) ≤ (dQtab kk : ℝ) := by
          interval_cases kk <;> (first | omega | (dsimp only [dQtab]; norm_num))
        exact hqR.trans hdw
      let RN : ℝ := if shiftI kk = -1 then 11 / 4 else 41
      have hRbd : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → ‖TC (RboxS (Sbox kk) a)‖ ≤ RN := by
        intro a ha1 ha12
        have hb := hRbox_norm (Sbox kk) a ha1 ha12 hSne hZbound hdlow
        by_cases hsm : shiftI kk = -1
        · have hr := hb.2 (hd1fun hsm)
          dsimp only [RN]
          rw [if_pos hsm]
          exact hr
        · have hr := hb.1
          dsimp only [RN]
          rw [if_neg hsm]
          exact hr
      have hErr_cast : (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) =
          ∑ a ∈ Finset.Icc 1 12,
            (((sFac (shiftI kk) a) * (1 / 10000) +
              (sFac (shiftI kk) (13 + a)) * (1 / 10000) *
                (|(RboxS (Sbox kk) a).1| + |(RboxS (Sbox kk) a).2|) +
              (1 / 500000) * (|(TboxS (Sbox kk) (shiftI kk) a).1| +
                |(TboxS (Sbox kk) (shiftI kk) a).2|)) : ℝ) := by
        dsimp only [ErrBoxFun]
        push_cast
        rfl
      have hshval := hshift_val kk
      obtain ⟨hs0, hs1, ht0, ht1, hSn⟩ := hshift_props kk hkk
      have hpoint : ∀ a ∈ Finset.Icc 1 12,
          (((sFac (shiftI kk) a) * (1 / 10000) +
            (sFac (shiftI kk) (13 + a)) * (1 / 10000) *
              (|(RboxS (Sbox kk) a).1| + |(RboxS (Sbox kk) a).2|) +
            (1 / 500000) * (|(TboxS (Sbox kk) (shiftI kk) a).1| +
              |(TboxS (Sbox kk) (shiftI kk) a).2|)) : ℝ) ≤
          ((sFac (shiftI kk) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * RN) +
            (1 / 500000) * (2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN)) := by
        intro a ha
        obtain ⟨ha1, ha12⟩ := Finset.mem_Icc.mp ha
        have hRand := hRbd a ha1 ha12
        have hbox1 := hboxAny_norm (Sbox kk) (shiftI kk) a ha1 (by omega) hshval hs0 hs1 ht0 ht1 hSn
        have hbox2 := hboxAny_norm (Sbox kk) (shiftI kk) (13 + a) (by omega) (by omega)
          hshval hs0 hs1 ht0 ht1 hSn
        have hTTC : TC (TboxS (Sbox kk) (shiftI kk) a) =
            TC (boxAny (Sbox kk) (shiftI kk) a) +
              TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) * TC (RboxS (Sbox kk) a) := by
          dsimp only [TboxS]
          rw [hTCadd, hTCmul]
        have hTbd : ‖TC (TboxS (Sbox kk) (shiftI kk) a)‖ ≤
            ((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN := by
          rw [hTTC]
          have htri := norm_add_le (TC (boxAny (Sbox kk) (shiftI kk) a))
            (TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) * TC (RboxS (Sbox kk) a))
          have hmulnorm : ‖TC (boxAny (Sbox kk) (shiftI kk) (13 + a)) *
                TC (RboxS (Sbox kk) a)‖ ≤
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN := by
            rw [norm_mul]
            have hnn := hsFac_nonnegR (shiftI kk) (13 + a) (by omega) hshval
            exact mul_le_mul hbox2 hRand (norm_nonneg _) (mul_nonneg hnn (by norm_num))
          linarith [htri, hbox1, hmulnorm]
        have hRsum : |(((RboxS (Sbox kk) a).1 : ℚ) : ℝ)| +
            |(((RboxS (Sbox kk) a).2 : ℚ) : ℝ)| ≤ 2 * RN := by
          have h1 := (hcoord_le_norm (RboxS (Sbox kk) a)).1
          have h2 := (hcoord_le_norm (RboxS (Sbox kk) a)).2
          linarith
        have hTsum : |(((TboxS (Sbox kk) (shiftI kk) a).1 : ℚ) : ℝ)| +
            |(((TboxS (Sbox kk) (shiftI kk) a).2 : ℚ) : ℝ)| ≤
            2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN) := by
          have h1 := (hcoord_le_norm (TboxS (Sbox kk) (shiftI kk) a)).1
          have h2 := (hcoord_le_norm (TboxS (Sbox kk) (shiftI kk) a)).2
          linarith
        push_cast
        have hcoefR : 0 ≤ ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) := by
          have hnn := hsFac_nonnegR (shiftI kk) (13 + a) (by omega) hshval
          exact mul_nonneg hnn (by norm_num)
        have hstepR : ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) *
            (|(((RboxS (Sbox kk) a).1 : ℚ) : ℝ)| + |(((RboxS (Sbox kk) a).2 : ℚ) : ℝ)|) ≤
            ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * RN) :=
          mul_le_mul_of_nonneg_left hRsum hcoefR
        have hstepT : (1 / 500000 : ℝ) *
            (|(((TboxS (Sbox kk) (shiftI kk) a).1 : ℚ) : ℝ)| +
              |(((TboxS (Sbox kk) (shiftI kk) a).2 : ℚ) : ℝ)|) ≤
            (1 / 500000 : ℝ) * (2 * (((sFac (shiftI kk) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (shiftI kk) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * RN)) :=
          mul_le_mul_of_nonneg_left hTsum (by norm_num)
        linarith [hstepR, hstepT]
      have hscm1 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (-1) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (-1) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * (11 / 4)) +
            (1 / 500000) * (2 * (((sFac (-1) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (-1) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * (11 / 4))))) ≤ 3 / 20 := by
        simp only [sFac, show (-1 : ℤ) ≠ 1 by norm_num, if_false,
          show (-1 : ℤ) = -1 by norm_num, if_true]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hsc0 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (0 : ℤ) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (0 : ℤ) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * 41) +
            (1 / 500000) * (2 * (((sFac (0 : ℤ) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (0 : ℤ) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * 41)))) ≤ 3 / 20 := by
        simp only [sFac, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hsc1 : (∑ a ∈ Finset.Icc 1 12,
          (((sFac (1 : ℤ) a : ℚ) : ℝ) * (1 / 10000) +
            ((sFac (1 : ℤ) (13 + a) : ℚ) : ℝ) * (1 / 10000) * (2 * 41) +
            (1 / 500000) * (2 * (((sFac (1 : ℤ) a : ℚ) : ℝ) * (1 + 1 / 10000) +
              ((sFac (1 : ℤ) (13 + a) : ℚ) : ℝ) * (1 + 1 / 10000) * 41)))) ≤ 3 / 20 := by
        simp only [sFac, if_true]
        push_cast
        simp [Finset.sum_Icc_succ_top]
        norm_num
      have hErrR : ((ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℚ) : ℝ) ≤ (3 / 20 : ℝ) := by
        rw [hErr_cast]
        have hsum_bound := Finset.sum_le_sum hpoint
        rcases hshval with hshm1 | hsh0 | hshp1
        · dsimp only [RN] at hsum_bound
          rw [if_pos hshm1, hshm1] at hsum_bound
          rw [hshm1]
          exact hsum_bound.trans hscm1
        · dsimp only [RN] at hsum_bound
          have hne0 : shiftI kk ≠ -1 := by rw [hsh0]; norm_num
          rw [if_neg hne0, hsh0] at hsum_bound
          rw [hsh0]
          exact hsum_bound.trans hsc0
        · dsimp only [RN] at hsum_bound
          have hne1 : shiftI kk ≠ -1 := by rw [hshp1]; norm_num
          rw [if_neg hne1, hshp1] at hsum_bound
          rw [hshp1]
          exact hsum_bound.trans hsc1
      have hErrR' : ((ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℚ) : ℝ) ≤ ((3 / 20 : ℚ) : ℝ) := by
        refine hErrR.trans ?_
        norm_num
      exact_mod_cast hErrR'
    have htotalQ : UpTab kk + ErrBoxFun (Sbox kk) (shiftI kk) 5 + GdiffQ kk + RemQ kk ≤
        (49 / 20 : ℚ) := by
      have hklo : -16 ≤ kk := (abs_le.mp hkk).1
      have hkhi : kk ≤ 16 := (abs_le.mp hkk).2
      have hbase : UpTab kk + GdiffQ kk + RemQ kk ≤ (23 / 10 : ℚ) := by
        interval_cases kk <;>
          (dsimp only [UpTab, GdiffQ, RemQ, remFac, sigTab, Ut, dQtab, ZQtab, RmaxQ, RdiffQ];
           norm_num)
      have herr := hErr_le
      linarith [hbase, herr]
    have htotalR : (UpTab kk : ℝ) + (ErrBoxFun (Sbox kk) (shiftI kk) 5 : ℝ) +
        (GdiffQ kk : ℝ) + (RemQ kk : ℝ) ≤ 49 / 20 := by
      have hcast : ((UpTab kk + ErrBoxFun (Sbox kk) (shiftI kk) 5 + GdiffQ kk + RemQ kk : ℚ) : ℝ) ≤
          ((49 / 20 : ℚ) : ℝ) := by exact_mod_cast htotalQ
      push_cast at hcast
      norm_num at hcast
      exact hcast
    exact hL_le.trans htotalR
  have htarget_eq : circleMap cC Rrad (π * (kk : ℝ) / 16) =
      circleMap (⟨1 / 2, 88396 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16) := by
    simp only [circleMap, Rrad, hceq]
  have hmain' : ‖DirichletCharacter.LFunction χ
      (circleMap (⟨1 / 2, 88396 / 100000⟩ : ℂ) (101 / 100) (π * kk / 16))‖ ≤ 49 / 20 := by
    rw [← htarget_eq]
    exact hgrid_main
  exact hmain'

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, values of `L` at `33` grid points of a circle: for `χ`
primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.88396 i`,
`|L(c + (101/100) e^{iπk/16}, χ)| ≤ 7/2` for every integer `k` with `|k| ≤ 16`. Numerically,
mpmath at 15 digits, for the character with `χ(2) = exp(5πi/6)` the maximum over the grid is
`≈ 1.8801`. Class EASY: `33` certified evaluations of `L`. -/
theorem thirteen_L_grid_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  subst hq
  have h := grid_bound_13_k7q2 χ hχ ρ₀ hL hd k hk
  linarith

/-- Circle bound at conductor `13`: `|L(w, χ)| ≤ 5` for every `w` with `|w - c| = 101/100`.
Proved from the LEAFs `thirteen_L_deriv_circle_le` and `thirteen_L_grid_le` by
`norm_le_on_sphere_of_grid` with `N = 16`. Numerically the maximum of `|L|` on the circle is
`≈ 1.8895` on 400 points. -/
theorem thirteen_L_norm_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  have h := norm_le_on_sphere_of_grid (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 88396 / 100000⟩ (R := 101 / 100) (D := 10) (B := 7 / 2) 16 (by norm_num) (by norm_num)
    (fun z hz => thirteen_L_deriv_circle_le χ hχ hq ρ₀ hL hd z hz)
    (fun k hk => by
      have := thirteen_L_grid_le χ hχ hq ρ₀ hL hd k (by exact_mod_cast hk)
      simpa using this) w hw
  have hpi := Real.pi_le_four
  have : (101 / 100 : ℝ) * 10 * (π / (2 * ((16 : ℕ) : ℝ))) ≤ 3 / 2 := by
    push_cast
    nlinarith [Real.pi_pos]
  linarith

/-- Twin of `B1129S3_derivBounds.thirteen_L_norm_le`, exactly its statement, from the LEAFs
`thirteen_L_deriv_circle_le` and `thirteen_L_grid_le` and the maximum modulus principle. -/
theorem thirteen_L_norm_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 :=
  norm_le_of_forall_sphere _ (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _
    (by norm_num) (fun z hz => thirteen_L_norm_circle_le χ hχ hq ρ₀ hL hd z hz) w hw

example : type_of% @thirteen_L_norm_le_of_leaves =
    type_of% @B1129S3_derivBounds.thirteen_L_norm_le := rfl

/-! ## Conductor `17`, centre `c = 1/2 + 0.39131 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, derivative of `L` on a circle, the Lipschitz input of a grid
bound: for `χ` primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.39131 i`, `|L'(z, χ)| ≤ 10` for every `z` with `|z - c| = 101/100`. Numerically, mpmath at
15 digits, for the character with `χ(3) = exp(-5πi/8)`, the one with a zero in the small disk, the
maximum of `|L'|` on that circle is `≈ 2.6398` on 200 points. Class MEDIUM: a certified bound
for `L'` on a circle, for instance by a Cauchy estimate on a larger circle. -/
theorem seventeen_L_deriv_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 39131 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, values of `L` at `33` grid points of a circle: for `χ`
primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.39131 i`,
`|L(c + (101/100) e^{iπk/16}, χ)| ≤ 7/2` for every integer `k` with `|k| ≤ 16`. Numerically,
mpmath at 15 digits, for the character with `χ(3) = exp(-5πi/8)` the maximum over the grid is
`≈ 1.4101`. Class EASY: `33` certified evaluations of `L`. -/
theorem seventeen_L_grid_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  subst hq
  have h := grid_bound_17_w4n9c χ hχ ρ₀ hL hd k hk
  linarith

/-- Circle bound at conductor `17`: `|L(w, χ)| ≤ 5` for every `w` with `|w - c| = 101/100`.
Proved from the LEAFs `seventeen_L_deriv_circle_le` and `seventeen_L_grid_le` by
`norm_le_on_sphere_of_grid` with `N = 16`. Numerically the maximum of `|L|` on the circle is
`≈ 1.4116` on 400 points. -/
theorem seventeen_L_norm_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ = 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  have h := norm_le_on_sphere_of_grid (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 39131 / 100000⟩ (R := 101 / 100) (D := 10) (B := 7 / 2) 16 (by norm_num) (by norm_num)
    (fun z hz => seventeen_L_deriv_circle_le χ hχ hq ρ₀ hL hd z hz)
    (fun k hk => by
      have := seventeen_L_grid_le χ hχ hq ρ₀ hL hd k (by exact_mod_cast hk)
      simpa using this) w hw
  have hpi := Real.pi_le_four
  have : (101 / 100 : ℝ) * 10 * (π / (2 * ((16 : ℕ) : ℝ))) ≤ 3 / 2 := by
    push_cast
    nlinarith [Real.pi_pos]
  linarith

/-- Twin of `B1129S3_derivBounds.seventeen_L_norm_le`, exactly its statement, from the LEAFs
`seventeen_L_deriv_circle_le` and `seventeen_L_grid_le` and the maximum modulus principle. -/
theorem seventeen_L_norm_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 :=
  norm_le_of_forall_sphere _ (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _
    (by norm_num) (fun z hz => seventeen_L_norm_circle_le χ hχ hq ρ₀ hL hd z hz) w hw

example : type_of% @seventeen_L_norm_le_of_leaves =
    type_of% @B1129S3_derivBounds.seventeen_L_norm_le := rfl

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
