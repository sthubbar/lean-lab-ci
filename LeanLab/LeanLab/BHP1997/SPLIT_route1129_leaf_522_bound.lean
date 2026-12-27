/-
Split of the open leaf `route1129_leaf_522_bound` of Route1129Leaf522Split.lean into four
smaller leaf statements along the printed steps of the page 52 mean square argument for the
upper short family `(v / D) b1`. The contour window `W(y, z)` of page 43, the Perron term
`H(y)` of page 52 and the discrete window `N(y, z)` are written out in full wherever they
appear, because no new definition may be added.

The four leaves are display 5.20 at the reference scale `z0 = 1 / T^2`, display 5.21 the
pointwise bound for `W(y, z') - z' H(y)`, the elementary count comparison between the scales
`z0` and `z`, and the regularity in `y` of `W(y, z) - z H(y)` on the window. The assembly
`route1129_leaf_522_bound_split` has the exact statement of the open leaf and is proved from
these four leaves with no sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129Leaf522Split

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

set_option maxHeartbeats 2000000

-- 5.20 at the reference scale z0.
/-- LEAF: display 5.20 at the reference scale `z0 = 1 / T^2`, `T = exp((log x)^(1/3))`:
from displays 5.19 and 5.17, the mean square over `[Y/2, 3Y]` of the contour window `W(y, z0)`
minus the window sum of `v / log Y` over the integers of the interval `J` is at most
`C z0^2 Y^3 (log x)^(-A)`, including interval integrability. -/
theorem route1129_leaf_522_520
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      IntervalIntegrable (fun y => ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2 ≤
        C * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) ^ 2 * (x ^ (11 / 20 + ε)) ^ 3 * Real.log x ^ (-A) := by
  sorry

-- 5.21 pointwise.
/-- LEAF: display 5.21, the proof of display 4.4: for `y` in `[Y/2, 3Y]` and every scale
`z'` in the displayed range, or `z' = z0`, the contour window difference satisfies
`|W(y, z') - z' H(y)| <= C z' y (log x)^(-A)`. -/
theorem route1129_leaf_522_521
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z' : ℝ, (((q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z' ∧
          z' ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) ∨ z' = (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)) →
        ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)),
          ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * z' : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (z' : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
            C * z' * y * Real.log x ^ (-A) := by
  sorry

-- elementary count comparison.
/-- LEAF: the elementary step from the reference scale `z0` to the displayed range of `z`:
the mean square of `(z / z0) N(y, z0) - N(y, z)` over `[Y/2, 3Y]` is at most
`C ((q)(sieveQ))^2 Y (log x)^(-A)`, including interval integrability. -/
theorem route1129_leaf_522_count
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖((z / (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ) : ℂ) * (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2)
            volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖((z / (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ) : ℝ) : ℂ) * (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) - (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

-- regularity in y.
/-- LEAF: regularity in `y`: for `x >= 1`, `q` in the sieve range and `0 <= z`, the contour
window `W(y, z)` and `H(y)` are continuous on the compact positive window and the discrete
window is a step function, so the squared norm of `W(y, z) - z H(y)` is interval integrable
on `[Y/2, 3Y]`. -/
theorem route1129_leaf_522_regular
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ, 0 ≤ z →
      IntervalIntegrable (fun y => ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  sorry

/-! ### Elementary helpers for the assembly, all proved -/

/-- The squared norm of a sum of two terms is at most twice the sum of the squares. -/
private theorem route1129_split_norm_add_sq_le_two (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- A pointwise bound `|f y| <= B y` on `[a, b]` with `0 <= a <= b` gives the mean square
bound `int |f|^2 <= B^2 b^2 (b - a)`. -/
private theorem route1129_split_mean_square_of_pointwise {a b B : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : ∀ y ∈ Set.Icc a b, ‖f y‖ ≤ B * y) :
    ∫ y in a..b, ‖f y‖ ^ 2 ≤ B ^ 2 * b ^ 2 * (b - a) := by
  have hR : 0 ≤ B ^ 2 * b ^ 2 * (b - a) := by
    have : 0 ≤ b - a := by linarith
    positivity
  by_cases hL : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume a b
  · have h := intervalIntegral.integral_mono_on hab hL
      (intervalIntegrable_const (c := B ^ 2 * b ^ 2)) fun y hy => by
        have h1 := hf y hy
        have h0 := norm_nonneg (f y)
        have hy0 : 0 ≤ y := le_trans ha hy.1
        have h2 : B * y ≤ B * b := mul_le_mul_of_nonneg_left hy.2 hB
        have h3 : ‖f y‖ ≤ B * b := h1.trans h2
        calc ‖f y‖ ^ 2 ≤ (B * b) ^ 2 := pow_le_pow_left₀ h0 h3 2
          _ = B ^ 2 * b ^ 2 := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · rw [intervalIntegral.integral_undef hL]
    exact hR

/-- Turning `(log x)^(-(A/2))` squared into `(log x)^(-A)`. -/
private theorem route1129_split_rpow_neg_half_sq {L : ℝ} (A : ℝ) (hL : 0 ≤ L) :
    (L ^ (-(A / 2))) ^ 2 = L ^ (-A) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  push_cast
  ring

/-- With `z <= 6 a b / Y` and `0 <= z`, `z^2 Y^3 <= 36 (a b)^2 Y`. -/
private theorem route1129_split_z_sq_Y_cube_le {z Y a b : ℝ} (hY : 0 < Y) (hz0 : 0 ≤ z)
    (hz : z ≤ 6 * a * b / Y) :
    z ^ 2 * Y ^ 3 ≤ 36 * (a * b) ^ 2 * Y := by
  have h1 : z * Y ≤ 6 * a * b := (le_div_iff₀ hY).mp hz
  have h0 : 0 ≤ z * Y := by positivity
  have h2 : (z * Y) ^ 2 ≤ (6 * a * b) ^ 2 := pow_le_pow_left₀ h0 h1 2
  calc z ^ 2 * Y ^ 3 = (z * Y) ^ 2 * Y := by ring
    _ ≤ (6 * a * b) ^ 2 * Y := mul_le_mul_of_nonneg_right h2 hY.le
    _ = 36 * (a * b) ^ 2 * Y := by ring

/-- A pointwise bound `|f y| <= c z y L` on `[Y/2, 3Y]` gives
`int |f|^2 <= (45/2) c^2 z^2 Y^3 L^2`. -/
private theorem route1129_split_mean_square_of_521 {Y z c L : ℝ} (hY : 0 < Y) (hz0 : 0 ≤ z)
    (hL : 0 ≤ L) (f : ℝ → ℂ) (hf : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖f y‖ ≤ c * z * y * L) :
    ∫ y in (Y / 2)..(3 * Y), ‖f y‖ ^ 2 ≤ 45 / 2 * c ^ 2 * z ^ 2 * Y ^ 3 * L ^ 2 := by
  have hB : 0 ≤ |c| * z * L := by positivity
  have hf' : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖f y‖ ≤ (|c| * z * L) * y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (by linarith) hy.1
    have hzyL : 0 ≤ z * y * L := by positivity
    calc ‖f y‖ ≤ c * z * y * L := hf y hy
      _ = c * (z * y * L) := by ring
      _ ≤ |c| * (z * y * L) := mul_le_mul_of_nonneg_right (le_abs_self c) hzyL
      _ = (|c| * z * L) * y := by ring
  have h := route1129_split_mean_square_of_pointwise (a := Y / 2) (b := 3 * Y)
    (by linarith) (by linarith) hB f hf'
  calc _ ≤ (|c| * z * L) ^ 2 * (3 * Y) ^ 2 * (3 * Y - Y / 2) := h
    _ = 45 / 2 * c ^ 2 * z ^ 2 * Y ^ 3 * L ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring

/-- Pointwise three-term comparison: if `f = r (g2 - g1) + g3` then
`|f|^2 <= 4 r^2 |g1|^2 + 4 r^2 |g2|^2 + 2 |g3|^2`. -/
private theorem route1129_split_pointwise_522 (r : ℝ) (f g1 g2 g3 : ℂ)
    (hf : f = (r : ℂ) * (g2 - g1) + g3) :
    ‖f‖ ^ 2 ≤ 4 * r ^ 2 * ‖g1‖ ^ 2 + 4 * r ^ 2 * ‖g2‖ ^ 2 + 2 * ‖g3‖ ^ 2 := by
  have h1 := route1129_split_norm_add_sq_le_two ((r : ℂ) * (g2 - g1)) g3
  have h2 := route1129_split_norm_add_sq_le_two g2 (-g1)
  rw [norm_neg, ← sub_eq_add_neg] at h2
  have hn : ‖(r : ℂ) * (g2 - g1)‖ ^ 2 = r ^ 2 * ‖g2 - g1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hr : 0 ≤ r ^ 2 := sq_nonneg r
  rw [hf]
  have h3 : r ^ 2 * ‖g2 - g1‖ ^ 2 ≤ r ^ 2 * (2 * (‖g2‖ ^ 2 + ‖g1‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 hr
  nlinarith

/-- Integrated form of the pointwise comparison on `[a, b]`. -/
private theorem route1129_split_mean_square_522 {a b : ℝ} (hab : a ≤ b) (r : ℝ)
    (f g1 g2 g3 : ℝ → ℂ)
    (hf : ∀ y, f y = (r : ℂ) * (g2 y - g1 y) + g3 y)
    (h1 : IntervalIntegrable (fun y => ‖g1 y‖ ^ 2) volume a b)
    (h2 : IntervalIntegrable (fun y => ‖g2 y‖ ^ 2) volume a b)
    (h3 : IntervalIntegrable (fun y => ‖g3 y‖ ^ 2) volume a b) :
    ∫ y in a..b, ‖f y‖ ^ 2 ≤
      4 * r ^ 2 * (∫ y in a..b, ‖g1 y‖ ^ 2) + 4 * r ^ 2 * (∫ y in a..b, ‖g2 y‖ ^ 2) +
        2 * (∫ y in a..b, ‖g3 y‖ ^ 2) := by
  have hR : IntervalIntegrable (fun y => 4 * r ^ 2 * ‖g1 y‖ ^ 2 + 4 * r ^ 2 * ‖g2 y‖ ^ 2 +
      2 * ‖g3 y‖ ^ 2) volume a b :=
    ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  have hRint : ∫ y in a..b, (4 * r ^ 2 * ‖g1 y‖ ^ 2 + 4 * r ^ 2 * ‖g2 y‖ ^ 2 +
      2 * ‖g3 y‖ ^ 2) =
      4 * r ^ 2 * (∫ y in a..b, ‖g1 y‖ ^ 2) + 4 * r ^ 2 * (∫ y in a..b, ‖g2 y‖ ^ 2) +
        2 * (∫ y in a..b, ‖g3 y‖ ^ 2) := by
    rw [intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [← hRint]
  by_cases hL : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume a b
  · exact intervalIntegral.integral_mono_on hab hL hR fun y _ =>
      route1129_split_pointwise_522 r (f y) (g1 y) (g2 y) (g3 y) (hf y)
  · rw [intervalIntegral.integral_undef hL]
    exact intervalIntegral.integral_nonneg hab fun _ _ => by positivity

/-- Constant bookkeeping for the three estimates: `K = 3240 c3^2 + 144 |c2| + 2 |c4|`. -/
private theorem route1129_split_arith_522 {I1 I2 I3 r z0 z Y Lr P c2 c3 c4 : ℝ}
    (hz0 : z0 ≠ 0) (hr : r = z / z0)
    (hI1 : I1 ≤ 45 / 2 * c3 ^ 2 * z0 ^ 2 * Y ^ 3 * Lr)
    (hI2 : I2 ≤ c2 * z0 ^ 2 * Y ^ 3 * Lr) (hI3 : I3 ≤ c4 * P)
    (hZ0 : 0 ≤ z ^ 2 * Y ^ 3 * Lr) (hZ : z ^ 2 * Y ^ 3 * Lr ≤ 36 * P) :
    4 * r ^ 2 * I1 + 4 * r ^ 2 * I2 + 2 * I3 ≤
      (3240 * c3 ^ 2 + 144 * |c2| + 2 * |c4|) * P := by
  have hrz : r ^ 2 * z0 ^ 2 = z ^ 2 := by
    rw [hr, div_pow]; field_simp
  have hr0 : 0 ≤ 4 * r ^ 2 := by positivity
  have hP : 0 ≤ P := by linarith
  have e1 : 4 * r ^ 2 * I1 ≤ 90 * c3 ^ 2 * (z ^ 2 * Y ^ 3 * Lr) := by
    calc 4 * r ^ 2 * I1 ≤ 4 * r ^ 2 * (45 / 2 * c3 ^ 2 * z0 ^ 2 * Y ^ 3 * Lr) :=
          mul_le_mul_of_nonneg_left hI1 hr0
      _ = 90 * c3 ^ 2 * ((r ^ 2 * z0 ^ 2) * Y ^ 3 * Lr) := by ring
      _ = 90 * c3 ^ 2 * (z ^ 2 * Y ^ 3 * Lr) := by rw [hrz]
  have e2 : 4 * r ^ 2 * I2 ≤ 4 * |c2| * (z ^ 2 * Y ^ 3 * Lr) := by
    calc 4 * r ^ 2 * I2 ≤ 4 * r ^ 2 * (c2 * z0 ^ 2 * Y ^ 3 * Lr) :=
          mul_le_mul_of_nonneg_left hI2 hr0
      _ = 4 * c2 * ((r ^ 2 * z0 ^ 2) * Y ^ 3 * Lr) := by ring
      _ = 4 * c2 * (z ^ 2 * Y ^ 3 * Lr) := by rw [hrz]
      _ ≤ 4 * |c2| * (z ^ 2 * Y ^ 3 * Lr) := by
        apply mul_le_mul_of_nonneg_right _ hZ0
        linarith [le_abs_self c2]
  have e3 : 2 * I3 ≤ 2 * |c4| * P := by
    have : c4 * P ≤ |c4| * P := mul_le_mul_of_nonneg_right (le_abs_self c4) hP
    linarith
  have f1 : 90 * c3 ^ 2 * (z ^ 2 * Y ^ 3 * Lr) ≤ 90 * c3 ^ 2 * (36 * P) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have f2 : 4 * |c2| * (z ^ 2 * Y ^ 3 * Lr) ≤ 4 * |c2| * (36 * P) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  nlinarith

/-! ### Assembly -/

/-- The assembly: the exact statement of `route1129_leaf_522_bound`, proved from the four
new leaves with no sorry. -/
theorem route1129_leaf_522_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                  ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                    (∑ m ∈ rightInterval ε x,
                      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
                ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C2, hC2⟩ := route1129_leaf_522_520 h4 h9 hε hε8 v hc hDc hDLip hDpre A hA
  obtain ⟨C3, hC3⟩ := route1129_leaf_522_521 hε hε8 v hc hDc hDLip (A / 2) (by linarith)
  obtain ⟨C4, hC4⟩ := route1129_leaf_522_count hε hε8 v A hA
  let M : ℝ := max (max C2 C3) (max C4 1)
  let Kc : ℝ := 3240 * C3 ^ 2 + 144 * |C2| + 2 * |C4|
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨M + Kc, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxM : M ≤ x := by linarith
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxM
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxM
  have hx4 : C4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxM
  have hx1 : 1 ≤ x := le_trans hM1 hxM
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hz1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLr : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  let T : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let z0 : ℝ := 1 / T ^ 2
  have hZ0pos : 0 < z0 := by positivity
  have hZ0ne : z0 ≠ 0 := hZ0pos.ne'
  let c : ℂ := ((v / Real.log Y : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t => ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let H : ℝ → ℂ := fun y => (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, G t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
  let W : ℝ → ℝ → ℂ := fun y w => (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, G t *
        ((((y + y * w : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
        ((1 / 2 : ℂ) + (t : ℂ) * I))
  let N : ℝ → ℝ → ℂ := fun y w => ∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), c
  let r : ℝ := z / z0
  have hz0C : (z0 : ℂ) ≠ 0 := by exact_mod_cast hZ0ne
  have hrz : (r : ℂ) * (z0 : ℂ) = z := by
    simp only [r, Complex.ofReal_div]
    exact div_mul_cancel₀ _ hz0C
  obtain ⟨hint2, hb2⟩ := hC2 x hx2 q hq hqQ
  obtain ⟨hint4, hb4⟩ := hC4 x hx4 q hq hqQ z hz1 hz2
  have hint1 : IntervalIntegrable (fun y => ‖W y z0 - (z0 : ℂ) * H y‖ ^ 2) volume
      (Y / 2) (3 * Y) :=
    route1129_leaf_522_regular hε v (D := D) x hx1 q hq hqQ z0 hZ0pos.le
  have hpt := hC3 x hx3 q hq hqQ z0 (Or.inr rfl)
  have hms1 := route1129_split_mean_square_of_521 hY hZ0pos.le
    (Real.rpow_nonneg hL (-(A / 2))) (fun y => W y z0 - (z0 : ℂ) * H y) hpt
  rw [route1129_split_rpow_neg_half_sq A hL] at hms1
  have hmain := route1129_split_mean_square_522 (a := Y / 2) (b := 3 * Y) (by linarith) r
    (fun y => (z : ℂ) * H y - N y z)
    (fun y => W y z0 - (z0 : ℂ) * H y)
    (fun y => W y z0 - N y z0)
    (fun y => (r : ℂ) * N y z0 - N y z)
    (fun y => by
      linear_combination (-(H y)) * hrz)
    hint1 hint2 hint4
  have hZ := route1129_split_z_sq_Y_cube_le hY hz0 hz2
  have hZ' : z ^ 2 * Y ^ 3 * Real.log x ^ (-A) ≤
      36 * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := by
    have := mul_le_mul_of_nonneg_right hZ hLr
    linarith
  have hP : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hb4' : ∫ y in (Y / 2)..(3 * Y), ‖(r : ℂ) * N y z0 - N y z‖ ^ 2 ≤
      C4 * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := by
    have := hb4; rw [mul_assoc, mul_assoc] at this
    simpa only [mul_assoc] using this
  have hfin := route1129_split_arith_522 (P := ((q : ℝ) * sieveQ ε x) ^ 2 * Y *
      Real.log x ^ (-A)) hZ0ne rfl hms1 hb2 hb4' (by positivity) hZ'
  calc _ ≤ _ := hmain
    _ ≤ Kc * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := hfin
    _ ≤ (M + Kc) * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
    _ = _ := by ring

end LeanLab.BHP1997.DecompC165d
