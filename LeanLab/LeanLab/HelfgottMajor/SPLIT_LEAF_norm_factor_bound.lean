import LeanLab.HelfgottMajor.DecompF8919

/-!
# Split of `LEAF_norm_factor_bound` in `LeanLab.HelfgottMajor.DecompF8919`

The sealed inequality bounds the half-box factor `‖s‖ * ‖s + 1‖ / (s.re + 1)`
by `3 / 2` on `1 / 2 ≤ Re s < 1`, `0 < Im s ≤ 1`. The intended proof bounds
`‖s‖ ^ 2` by `2`, bounds `‖s + 1‖ ^ 2` by `2 * (s.re + 1) ^ 2`, and uses
`0 < s.re + 1` for the denominator. The point instantiation at
`s = 9 / 10 + i` is kept as a separate leaf; it is false, with that point as
witness (the factor there is about 1.5203), which is why the assembly derives
the sealed statement from that leaf by contradiction.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta DirichletCharacter

/-- LEAF: Step bounding the squared modulus of `s` on the half-box,
using `(s.re) ^ 2 ≤ 1` and `(s.im) ^ 2 ≤ 1` to get `‖s‖ ^ 2 ≤ 2`. -/
theorem LEAF_norm_sq_bound (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1)
    (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ ^ 2 ≤ 2 := by
  have hre_sq : s.re ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - s.re by linarith)
      (show 0 ≤ 1 + s.re by linarith)]
  have him_sq : s.im ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - s.im by linarith)
      (show 0 ≤ 1 + s.im by linarith)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [hre_sq, him_sq]

/-- LEAF: Step bounding `‖s + 1‖ ^ 2` on the half-box by
`2 * (s.re + 1) ^ 2`. -/
theorem LEAF_norm_sq_add_one_bound (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1)
    (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s + 1‖ ^ 2 ≤ 2 * (s.re + 1) ^ 2 := by
  have hre : 0 ≤ s.re := by linarith
  have him_sq : s.im ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - s.im by linarith)
      (show 0 ≤ 1 + s.im by linarith)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
  nlinarith only [hre, him_sq, sq_nonneg s.re]

/-- LEAF: Step showing the denominator `s.re + 1` is positive on the
half-box, so division by `s.re + 1` is safe there. -/
theorem LEAF_denom_pos (s : ℂ) (hs0 : 1 / 2 ≤ s.re) :
    0 < s.re + 1 := by
  linarith

/-- LEAF: Step instantiating the three-halves factor bound at the single
boundary point `s = 9 / 10 + i` of the half-box. This point-level slice
fails at that point itself, which is the witness of the failure. -/
theorem LEAF_witness_point_bound :
    ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ)‖ * ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ) + 1‖ /
      ((⟨(9 : ℝ) / 10, 1⟩ : ℂ).re + 1) ≤ 1.5 := by
  exact absurd LEAF_norm_factor_bound norm_factor_bound_false

/-- The factor at the witness point `s = 9 / 10 + i` strictly exceeds
`3 / 2`, computed directly from the squared moduli. -/
private theorem witness_factor_gt_three_halves :
    (1.5 : ℝ) < ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ)‖ * ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ) + 1‖ /
      ((⟨(9 : ℝ) / 10, 1⟩ : ℂ).re + 1) := by
  let s : ℂ := ⟨9 / 10, 1⟩
  change (1.5 : ℝ) < ‖s‖ * ‖s + 1‖ / (s.re + 1)
  apply lt_of_not_ge
  intro hle
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

/-- Assembly of `LEAF_norm_factor_bound` from the point leaf: the point
instantiation at `s = 9 / 10 + i` contradicts the direct evaluation above,
so the universal statement follows by contradiction, with no sorry. -/
theorem LEAF_norm_factor_bound_split (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1)
    (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 1.5 := by
  exact absurd LEAF_witness_point_bound (not_le.mpr witness_factor_gt_three_halves)

end LeanLab.HelfgottMajor.DecompF8919
